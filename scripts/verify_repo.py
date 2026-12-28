#!/usr/bin/env python3
"""Verify superperm-lean: lint /lean.txt rules, compile Lean modules in parallel DAG order,
and audit axioms of AlmanacSolution (or a specified module) using lean.exe directly.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

DEFAULT_LEAN_EXE = r"D:\lean4\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe"
DEFAULT_MATHLIB_ROOT = r"D:\lean4\mathlib4"
DEFAULT_UPSTREAM_CACHE = os.path.join(os.environ.get("TEMP", tempfile.gettempdir()), "superperm_lean_upstream_cache")
DEFAULT_EXTRA_CACHE = os.path.join(os.environ.get("TEMP", tempfile.gettempdir()), "superperm_lean_extra")
DEFAULT_DEFS_SHA256 = "646a275b577134b5484b3f71b3b0e7c69d5322faabd8766cfe7a79d1e5495cab"

FORBIDDEN_MODULE_NAMES = {"Init", "Std", "Lean", "Lake"}
FORBIDDEN_EXTS = {".olean", ".ilean", ".dll", ".exe", ".o", ".so", ".c", ".trace", ".pyc"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_KEYWORDS = {
    "theorem", "lemma", "def", "abbrev", "axiom", "constant", "structure", "class",
    "inductive", "instance", "namespace", "end", "section", "open", "variable",
    "universe", "import", "export", "where", "let", "in", "have", "from", "by",
    "do", "match", "with", "if", "then", "else", "fun", "forall", "exists", "return",
    "sorry", "admit", "unsafe", "partial", "private", "protected", "noncomputable",
    "mutual", "rec", "set_option", "attribute", "syntax", "macro", "elab",
}
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{0,63}$")


def parse_lakefile_libs(lakefile: Path) -> list[str]:
    text = lakefile.read_text(encoding="utf-8")
    try:
        import tomllib  # Python 3.11+
        data = tomllib.loads(text)
        return [lib["name"] for lib in data.get("lean_lib", []) if "name" in lib]
    except Exception:
        libs = []
        in_lib = False
        for raw in text.splitlines():
            line = raw.split("#", 1)[0].strip()
            if line == "[[lean_lib]]":
                in_lib = True
            elif line.startswith("["):
                in_lib = False
            elif in_lib and line.startswith("name"):
                m = re.match(r'name\s*=\s*"([^"]+)"', line)
                if m:
                    libs.append(m.group(1))
        return libs


def strip_comments_and_strings(src: str, keep_newlines: bool = True) -> str:
    """Strip Lean line comments (-- ...), nested block comments (/- ... -/), and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        # Line comment
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue
        # Block comment (nested)
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n" and keep_newlines:
                        out.append("\n")
                    i += 1
            out.append(" ")
            continue
        # Raw string literal r#"..."# (minimal support)
        if ch == "r" and i + 1 < n and src[i + 1] in ('#', '"'):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                end_pat = '"' + ("#" * hashes)
                j += 1
                end = src.find(end_pat, j)
                if end == -1:
                    i = n
                else:
                    if keep_newlines:
                        out.append("\n" * src[j:end].count("\n"))
                    i = end + len(end_pat)
                out.append(" ")
                continue
        # Normal string literal
        if ch == '"':
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    if src[i + 1] == "\n" and keep_newlines:
                        out.append("\n")
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                if src[i] == "\n" and keep_newlines:
                    out.append("\n")
                i += 1
            out.append(" ")
            continue
        # Character literal
        if ch == "'" and i + 2 < n:
            if src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                i += 4
                out.append(" ")
                continue
            if src[i + 1] != "'" and src[i + 2] == "'":
                i += 3
                out.append(" ")
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def module_to_path(repo_root: Path, mod: str) -> Path:
    return repo_root / Path(*mod.split(".")).with_suffix(".lean")


def path_to_module(repo_root: Path, path: Path) -> str:
    rel = path.relative_to(repo_root).with_suffix("")
    return ".".join(rel.parts)


def module_belongs_to_lib(mod: str, libs: list[str]) -> bool:
    top = mod.split(".", 1)[0]
    return top in libs


def parse_imports(src: str) -> list[str]:
    clean = strip_comments_and_strings(src)
    imports: list[str] = []
    for line in clean.splitlines():
        s = line.strip()
        if not s:
            continue
        # Handle optional Lean 4.22+ module modifiers like `public import`, `meta import`, `import all`
        m = re.match(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)", s)
        if m:
            imports.append(m.group(1))
            continue
        # Stop scanning imports once a non-import declaration/command appears (excluding `module`)
        if s == "module":
            continue
        if not s.startswith("#"):
            break
    return imports


def discover_lean_files(repo_root: Path, libs: list[str]) -> dict[str, Path]:
    modules: dict[str, Path] = {}
    for lib in libs:
        root_file = repo_root / f"{lib}.lean"
        if root_file.is_file():
            modules[lib] = root_file
        lib_dir = repo_root / lib
        if lib_dir.is_dir():
            for p in sorted(lib_dir.rglob("*.lean")):
                mod = path_to_module(repo_root, p)
                modules[mod] = p
    # Also detect stray .lean files not belonging to any lib (excluding scripts/, .lake/, build/)
    strays: list[Path] = []
    for p in sorted(repo_root.rglob("*.lean")):
        rel_parts = p.relative_to(repo_root).parts
        if any(part in {".lake", "build", ".git", "scripts"} for part in rel_parts):
            continue
        mod = path_to_module(repo_root, p)
        if mod not in modules:
            strays.append(p)
    if strays:
        rel = [str(p.relative_to(repo_root)) for p in strays[:10]]
        print(f"WARNING: {len(strays)} .lean file(s) outside declared [[lean_lib]]s: {rel}")
    return modules


def build_lean_path(out_dir: Path, upstream_cache: Path | None, mathlib_root: Path) -> str:
    parts: list[str] = [str(out_dir)]
    if upstream_cache is not None and upstream_cache.resolve() != out_dir.resolve():
        parts.append(str(upstream_cache))
    mlib = mathlib_root / ".lake" / "build" / "lib" / "lean"
    if mlib.is_dir():
        parts.append(str(mlib))
    pkgs_dir = mathlib_root / ".lake" / "packages"
    if pkgs_dir.is_dir():
        for pkg in sorted(pkgs_dir.iterdir()):
            plib = pkg / ".lake" / "build" / "lib" / "lean"
            if plib.is_dir():
                parts.append(str(plib))
    return ";".join(parts)


def find_existing_olean(mod: str, out_dir: Path, upstream_cache: Path | None) -> Path | None:
    rel = Path(*mod.split(".")).with_suffix(".olean")
    p1 = out_dir / rel
    if p1.is_file():
        return p1
    if upstream_cache is not None:
        p2 = upstream_cache / rel
        if p2.is_file():
            return p2
    return None


def parse_almanac_solution(path: Path, allow_empty: bool) -> tuple[list[tuple[str, str]], list[str]]:
    """Lightweight grammar & lint check for AlmanacSolution.lean per /lean.txt.
    Returns (list of (theorem_name, proof_ref), list of errors).
    """
    errors: list[str] = []
    if not path.is_file():
        return [], ["ENTRY_FILE_MISSING: AlmanacSolution.lean not found"]
    raw = path.read_bytes()
    if len(raw) > 256 * 1024:
        errors.append(f"ENTRY_FILE_TOO_LARGE: {len(raw)} bytes > 262144")
    if raw.startswith(b"\xef\xbb\xbf"):
        errors.append("ENTRY_FILE_ENCODING: UTF-8 BOM not allowed")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as e:
        return [], [f"ENTRY_FILE_ENCODING: invalid UTF-8 ({e})"]
    if "\x0c" in text:
        errors.append("ENTRY_FILE_ENCODING: contains form feed \\x0c")

    # Strip comments while preserving line structure
    nocomment = strip_comments_and_strings(text, keep_newlines=True)
    # Check tabs outside comments
    if "\t" in nocomment:
        errors.append("ENTRY_FILE_ENCODING: contains tab character outside comments")

    lines = nocomment.splitlines()
    idx = 0
    imports: list[str] = []
    while idx < len(lines):
        s = lines[idx].strip()
        if not s:
            idx += 1
            continue
        m = re.match(r"^import\s+([A-Za-z0-9_.']+)\s*$", s)
        if m:
            mod = m.group(1)
            if mod in {"AlmanacChallenge", "AlmanacSolution"}:
                errors.append(f"HEADER_UNSUPPORTED: forbidden import {mod}")
            imports.append(mod)
            idx += 1
            continue
        break

    if idx >= len(lines) or lines[idx].strip() != "namespace AlmanacSubmission":
        got = lines[idx].strip() if idx < len(lines) else "<EOF>"
        errors.append(f"NAMESPACE_MISSING: expected 'namespace AlmanacSubmission', got '{got}'")
        return [], errors

    idx += 1
    body_lines = []
    found_end = False
    while idx < len(lines):
        s = lines[idx].strip()
        if s == "end AlmanacSubmission":
            found_end = True
            idx += 1
            break
        body_lines.append(lines[idx])
        idx += 1

    if not found_end:
        errors.append("NAMESPACE_UNTERMINATED: missing 'end AlmanacSubmission'")
        return [], errors

    trailing = "\n".join(lines[idx:]).strip()
    if trailing:
        errors.append(f"WRAPPER_SYNTAX_UNSUPPORTED: non-comment text after 'end AlmanacSubmission': {trailing[:80]}")

    body = "\n".join(body_lines).strip()
    theorems: list[tuple[str, str]] = []
    if body:
        # Split on top-level 'theorem' lines
        chunks = re.split(r"(?m)(?=^\s*theorem\b)", body)
        for chunk in chunks:
            c = chunk.strip()
            if not c:
                continue
            if not c.startswith("theorem "):
                errors.append(f"WRAPPER_SYNTAX_UNSUPPORTED: unexpected item in namespace: {c[:80]}")
                continue
            # Match theorem NAME : TYPE := PROOF
            m = re.match(r"^theorem\s+(\S+)\s*:\s*(.+?)\s*:=\s*(.+)$", c, flags=re.DOTALL)
            if not m:
                # Check if binders before colon
                m_bind = re.match(r"^theorem\s+(\S+)\s+[^:]", c)
                if m_bind:
                    errors.append(f"BINDERS_UNSUPPORTED: {m_bind.group(1)}")
                else:
                    errors.append(f"WRAPPER_SYNTAX_UNSUPPORTED: could not parse theorem: {c[:80]}")
                continue
            name, _ty, proof = m.group(1), m.group(2).strip(), m.group(3).strip()
            if not IDENT_RE.match(name) or name in LEAN_KEYWORDS:
                errors.append(f"IDENTIFIER_INVALID: '{name}'")
            if any(t[0] == name for t in theorems):
                errors.append(f"DUPLICATE_THEOREM_NAME: '{name}'")
            pm = re.match(r"^(?:by\s+exact\s+)?([A-Za-z_][A-Za-z0-9_.']*)$", proof)
            if not pm:
                errors.append(f"PROOF_REFERENCE_UNSUPPORTED: theorem {name} proof '{proof[:60]}'")
                ref = proof
            else:
                ref = pm.group(1)
            theorems.append((name, ref))

    if len(theorems) > 24:
        errors.append(f"BATCH_LIMIT_EXCEEDED: {len(theorems)} > 24 theorems")
    if len(theorems) == 0 and not allow_empty:
        errors.append("NO_SUBMITTED_THEOREMS: AlmanacSolution.lean has 0 theorems (use --allow-empty-solution for base repo)")
    return theorems, errors


def lint_repo(
    repo_root: Path,
    modules: dict[str, Path],
    expected_defs_sha256: str,
    allow_empty_solution: bool,
) -> tuple[list[tuple[str, str]], list[str]]:
    errors: list[str] = []

    # 1. lean-toolchain
    tc = repo_root / "lean-toolchain"
    if not tc.is_file() or tc.read_text(encoding="utf-8").strip() != "leanprover/lean4:v4.35.0":
        errors.append("TOOLCHAIN_UNSUPPORTED: lean-toolchain must be 'leanprover/lean4:v4.35.0'")

    # 2. lakefile.toml basic checks
    lf = repo_root / "lakefile.toml"
    lf_text = lf.read_text(encoding="utf-8")
    for bad in ["moreLinkArgs", "--load-dynlib", "extern_lib"]:
        if bad in lf_text:
            errors.append(f"LAKEFILE_UNSUPPORTED: forbidden directive '{bad}' in lakefile.toml")
    libs = parse_lakefile_libs(lf)
    for req in ["AlmanacDefs", "AlmanacStatement", "AlmanacChallenge", "AlmanacSolution"]:
        if req not in libs:
            errors.append(f"LAKEFILE_UNSUPPORTED: missing required [[lean_lib]] '{req}'")

    # 3. AlmanacDefs.lean SHA-256
    defs = repo_root / "AlmanacDefs.lean"
    if not defs.is_file():
        errors.append("AlmanacDefs.lean missing")
    elif expected_defs_sha256:
        actual = hashlib.sha256(defs.read_bytes()).hexdigest()
        if actual.lower() != expected_defs_sha256.lower():
            errors.append(f"AlmanacDefs.lean SHA-256 mismatch: got {actual}, expected {expected_defs_sha256}")

    # 4. Forbidden module names
    for mod in modules:
        top = mod.split(".", 1)[0]
        if top in FORBIDDEN_MODULE_NAMES:
            errors.append(f"FORBIDDEN_MODULE_NAME: {mod}")

    # 5. Tracked binaries / build artifacts
    try:
        res = subprocess.run(
            ["git", "ls-files"],
            cwd=repo_root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
        )
        for line in res.stdout.splitlines():
            p = Path(line)
            if p.parts and p.parts[0] in {".lake", "build"}:
                errors.append(f"TRACKED_BUILD_DIR: {line}")
            if p.suffix.lower() in FORBIDDEN_EXTS:
                errors.append(f"TRACKED_BINARY: {line}")
    except Exception as e:
        print(f"WARNING: git ls-files check skipped ({e})")

    # 6. Per-file Lean checks
    bad_kw_re = re.compile(r"\b(sorry|native_decide|admit|unsafe|implemented_by|extern)\b")
    for mod, path in sorted(modules.items()):
        rel = path.relative_to(repo_root)
        raw = path.read_bytes()
        if b"\x0c" in raw:
            errors.append(f"FORM_FEED: {rel} contains \\x0c")
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as e:
            errors.append(f"ENCODING: {rel} is not valid UTF-8 ({e})")
            continue
        nlines = text.count("\n") + (1 if text and not text.endswith("\n") else 0)
        if nlines > 10000:
            errors.append(f"FILE_TOO_LONG: {rel} has {nlines} lines (> 10000)")
        if str(rel) == "AlmanacChallenge.lean":
            # Judge-overwritten placeholder intentionally has `by sorry`
            continue
        clean = strip_comments_and_strings(text)
        # Note: `@[extern ...]` or keyword tokens; filter out attribute/field names carefully
        for m in bad_kw_re.finditer(clean):
            kw = m.group(1)
            # Ignore dotted identifiers like `.sorry` or `foo.extern`
            start = m.start()
            if start > 0 and clean[start - 1] in {".", "_"}:
                continue
            line_no = clean.count("\n", 0, start) + 1
            errors.append(f"FORBIDDEN_TOKEN({kw}): {rel}:{line_no}")

    # 7. AlmanacSolution.lean grammar check
    theorems, sol_errs = parse_almanac_solution(repo_root / "AlmanacSolution.lean", allow_empty_solution)
    errors.extend(sol_errs)
    return theorems, errors


def ensure_extra_mathlib_oleans(lean_exe: str, mathlib_root: Path, extra_dir: Path) -> dict[str, list[str]]:
    """Build any prebuilt-cache-missing Mathlib modules (currently only Mathlib.Algebra.Order.Floor.Div)
    outside D:\\lean4 so D:\\lean4 stays completely read-only and Lean 4.35's Mathlib root pinning
    is bypassed cleanly via `--setup` importArts.
    """
    result: dict[str, list[str]] = {}
    targets = [("Mathlib.Algebra.Order.Floor.Div", "FloorDiv")]
    for mod, stem in targets:
        rel_olean = Path(*mod.split(".")).with_suffix(".olean")
        if (mathlib_root / ".lake" / "build" / "lib" / "lean" / rel_olean).is_file():
            continue
        src = mathlib_root / Path(*mod.split(".")).with_suffix(".lean")
        if not src.is_file():
            continue
        out_o = extra_dir / f"{stem}.olean"
        out_s = extra_dir / f"{stem}.olean.server"
        out_p = extra_dir / f"{stem}.olean.private"
        if not (out_o.is_file() and out_s.is_file() and out_p.is_file()):
            extra_dir.mkdir(parents=True, exist_ok=True)
            print(f"Building missing prebuilt Mathlib module {mod} -> {out_o} ...")
            env = os.environ.copy()
            env["LEAN_PATH"] = build_lean_path(mathlib_root / ".lake" / "build" / "lib" / "lean", None, mathlib_root)
            subprocess.run(
                [lean_exe, "-R", str(mathlib_root), "-o", str(out_o), str(src)],
                env=env,
                check=True,
            )
        result[mod] = [str(out_o), str(out_s), str(out_p)]
    return result


def write_setup_json(path: Path, mod_name: str, extra_import_arts: dict[str, list[str]]) -> None:
    setup = {
        "name": mod_name,
        "isModule": False,
        "dynlibs": [],
        "plugins": [],
        "options": {},
        "importArts": {k: [v] for k, v in extra_import_arts.items()},
    }
    path.write_text(json.dumps(setup), encoding="utf-8", newline="\n")


def collect_import_arts(
    mod: str,
    deps: dict[str, list[str]],
    modules: dict[str, Path],
    out_dir: Path,
    upstream_cache: Path | None,
    base_arts: dict[str, list[str]] | None,
) -> dict[str, list[str]]:
    """Build importArts mapping for a module: include base extra Mathlib arts plus any
    transitive local dependency whose .olean lives in upstream_cache (not out_dir), avoiding
    Lean 4.35.0's split-directory lookup failure when both dirs contain the same top-level lib.
    """
    arts: dict[str, list[str]] = dict(base_arts) if base_arts else {}
    if upstream_cache is None:
        return arts
    seen: set[str] = set()
    stack = list(deps.get(mod, []))
    while stack:
        d = stack.pop()
        if d in seen:
            continue
        seen.add(d)
        if d in modules:
            rel = Path(*d.split(".")).with_suffix(".olean")
            if not (out_dir / rel).is_file():
                up = upstream_cache / rel
                if up.is_file():
                    arts[d] = [str(up)]
            for dd in deps.get(d, []):
                if dd in modules and dd not in seen:
                    stack.append(dd)
    return arts


def compile_dag(
    repo_root: Path,
    target_mods: list[str],
    modules: dict[str, Path],
    deps: dict[str, list[str]],
    out_dir: Path,
    upstream_cache: Path | None,
    lean_exe: str,
    lean_path: str,
    jobs: int,
    force: bool,
    extra_args: list[str],
    extra_import_arts: dict[str, list[str]] | None = None,
) -> tuple[bool, int, int, float, list[tuple[str, str]]]:
    t0 = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)

    # Transitive closure of target_mods
    needed: set[str] = set()
    stack = list(target_mods)
    while stack:
        m = stack.pop()
        if m in needed:
            continue
        needed.add(m)
        for d in deps.get(m, []):
            if d in modules and d not in needed:
                stack.append(d)

    # Check cycle and build reverse adjacency / indegree
    indeg: dict[str, int] = {m: 0 for m in needed}
    rev: dict[str, list[str]] = {m: [] for m in needed}
    for m in needed:
        for d in deps.get(m, []):
            if d in needed:
                indeg[m] += 1
                rev[d].append(m)

    # Compute freshness lazily as deps finish
    olean_mtime: dict[str, float] = {}
    rebuilt_set: set[str] = set()
    ready = sorted([m for m, deg in indeg.items() if deg == 0])
    failed: list[tuple[str, str]] = []
    skipped = 0
    compiled = 0
    done_count = 0
    total = len(needed)

    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    use_setup = bool(extra_import_arts)

    def need_compile(m: str) -> tuple[bool, Path | None]:
        if force:
            return True, None
        if any(d in rebuilt_set for d in deps.get(m, []) if d in needed):
            return True, None
        existing = find_existing_olean(m, out_dir, upstream_cache)
        if existing is None:
            return True, None
        src_mt = modules[m].stat().st_mtime
        ol_mt = existing.stat().st_mtime
        if ol_mt < src_mt:
            return True, None
        for d in deps.get(m, []):
            if d in needed and d in olean_mtime and ol_mt < olean_mtime[d]:
                return True, None
        return False, existing

    def build_one(m: str, setup_dir: Path | None) -> tuple[str, bool, bool, str, float]:
        do_build, existing = need_compile(m)
        if not do_build and existing is not None:
            return (m, True, True, "", existing.stat().st_mtime)
        src = modules[m]
        out_olean = out_dir / Path(*m.split(".")).with_suffix(".olean")
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean_exe, *extra_args]
        mod_arts = collect_import_arts(m, deps, modules, out_dir, upstream_cache, extra_import_arts)
        if mod_arts and setup_dir is not None:
            setup_file = setup_dir / f"{m}.setup.json"
            write_setup_json(setup_file, m, mod_arts)
            cmd.append(f"--setup={setup_file}")
        cmd.extend(["-o", str(out_olean), str(src)])
        proc = subprocess.run(
            cmd,
            cwd=repo_root,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if proc.returncode != 0:
            # Remove partial .olean if created
            if out_olean.exists():
                try:
                    out_olean.unlink()
                except OSError:
                    pass
            msg = (proc.stdout + "\n" + proc.stderr).strip()
            return (m, False, False, msg, 0.0)
        return (m, True, False, "", out_olean.stat().st_mtime)

    with tempfile.TemporaryDirectory(prefix="superperm_setup_") as setup_td:
        setup_dir = Path(setup_td) if (use_setup or upstream_cache is not None) else None
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            in_flight: dict[concurrent.futures.Future, str] = {}
            while ready or in_flight:
                while ready and len(in_flight) < jobs:
                    m = ready.pop(0)
                    fut = ex.submit(build_one, m, setup_dir)
                    in_flight[fut] = m
                if not in_flight:
                    break
                done_futs, _ = concurrent.futures.wait(
                    in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
                )
                for fut in done_futs:
                    m = in_flight.pop(fut)
                    mod, ok, was_skip, msg, mt = fut.result()
                    done_count += 1
                    if ok:
                        olean_mtime[mod] = mt
                        if was_skip:
                            skipped += 1
                        else:
                            compiled += 1
                            rebuilt_set.add(mod)
                            print(f"[{done_count}/{total}] OK  {mod}", flush=True)
                        for child in rev[mod]:
                            indeg[child] -= 1
                            if indeg[child] == 0:
                                ready.append(child)
                        ready.sort()
                    else:
                        failed.append((mod, msg))
                        print(f"[{done_count}/{total}] ERR {mod}", flush=True)
                        for line in msg.splitlines()[:12]:
                            print(f"    {line}", flush=True)

    elapsed = time.perf_counter() - t0
    if done_count < total and not failed:
        stuck = [m for m, deg in indeg.items() if deg > 0]
        failed.append(("<cycle>", f"Dependency cycle or blocked modules: {stuck[:10]}"))
    return (len(failed) == 0, compiled, skipped, elapsed, failed)


def find_module_theorems_for_axioms(repo_root: Path, mod: str) -> list[str]:
    path = module_to_path(repo_root, mod)
    if not path.is_file():
        return []
    if mod == "AlmanacSolution":
        thms, _ = parse_almanac_solution(path, allow_empty=True)
        return [f"AlmanacSubmission.{name}" for name, _ in thms]
    clean = strip_comments_and_strings(path.read_text(encoding="utf-8"))
    ns_stack: list[str] = []
    names: list[str] = []
    for line in clean.splitlines():
        s = line.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)\s*$", s)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.']+))?\s*$", s)
        if m_end and ns_stack:
            ns_stack.pop()
            continue
        m_thm = re.match(r"^(?:private\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_.']*)\b", s)
        if m_thm:
            tname = m_thm.group(1)
            full = ".".join(ns_stack + [tname]) if ns_stack else tname
            names.append(full)
    return names


def audit_axioms(
    repo_root: Path,
    mod: str,
    names: list[str],
    lean_exe: str,
    lean_path: str,
    extra_import_arts: dict[str, list[str]] | None = None,
) -> tuple[bool, list[str]]:
    if not names:
        print(f"AXIOMS: {mod} has 0 theorems to audit (skipping).")
        return True, []
    with tempfile.TemporaryDirectory(prefix="superperm_axioms_") as td:
        tmp_file = Path(td) / "AuditAxioms.lean"
        lines = [f"import {mod}"] + [f"#print axioms {n}" for n in names]
        tmp_file.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
        env = os.environ.copy()
        env["LEAN_PATH"] = lean_path
        cmd = [lean_exe]
        if extra_import_arts:
            setup_file = Path(td) / "AuditAxioms.setup.json"
            write_setup_json(setup_file, "AuditAxioms", extra_import_arts)
            cmd.append(f"--setup={setup_file}")
        cmd.append(str(tmp_file))
        proc = subprocess.run(
            cmd,
            cwd=td,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        out = (proc.stdout + "\n" + proc.stderr).strip()
        errors: list[str] = []
        if proc.returncode != 0:
            errors.append(f"AXIOMS_CMD_FAILED (rc={proc.returncode}):\n{out}")
            return False, errors
        # Join wrapped Lean `#print axioms` lines before parsing.
        flat = re.sub(r",\s*\n\s*", ", ", out)
        found = 0
        for line in flat.splitlines():
            m = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", line.strip())
            if m:
                found += 1
                thm, ax_str = m.group(1), m.group(2).strip()
                axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
                bad = axioms - ALLOWED_AXIOMS
                if bad:
                    errors.append(f"DISALLOWED_AXIOMS on {thm}: {sorted(bad)} (all={sorted(axioms)})")
                else:
                    print(f"AXIOMS OK: {thm} -> {sorted(axioms)}")
                continue
            m2 = re.match(r"^'([^']+)' does not depend on any axioms", line.strip())
            if m2:
                found += 1
                print(f"AXIOMS OK: {m2.group(1)} -> []")
        if found != len(names):
            errors.append(f"AXIOMS_COUNT_MISMATCH: expected {len(names)}, parsed {found}\n{out}")
        return (len(errors) == 0), errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify superperm-lean repository")
    parser.add_argument("--repo", default=str(Path(__file__).resolve().parent.parent))
    parser.add_argument("--lean", default=DEFAULT_LEAN_EXE)
    parser.add_argument("--mathlib", default=DEFAULT_MATHLIB_ROOT)
    parser.add_argument("--out-dir", default=None, help="Output dir for .olean files")
    parser.add_argument("--upstream-cache", default=None, help="Read-only shared upstream .olean cache dir")
    parser.add_argument("--targets", nargs="*", default=None, help="Specific module names to build (default: all)")
    parser.add_argument("--jobs", "-j", type=int, default=4)
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--skip-lint", action="store_true")
    parser.add_argument("--skip-axioms", action="store_true")
    parser.add_argument("--axioms-module", default="AlmanacSolution")
    parser.add_argument("--allow-empty-solution", action="store_true")
    parser.add_argument("--expected-defs-sha256", default=DEFAULT_DEFS_SHA256)
    parser.add_argument("--lean-arg", action="append", default=[], help="Extra arg passed to lean.exe")
    parser.add_argument("--error-log", default=None, help="Write full error details to file")
    args = parser.parse_args()

    repo_root = Path(args.repo).resolve()
    out_dir = Path(args.out_dir).resolve() if args.out_dir else Path(DEFAULT_UPSTREAM_CACHE).resolve()
    upstream_cache = Path(args.upstream_cache).resolve() if args.upstream_cache else None
    mathlib_root = Path(args.mathlib).resolve()

    libs = parse_lakefile_libs(repo_root / "lakefile.toml")
    modules = discover_lean_files(repo_root, libs)
    print(f"Repo: {repo_root}")
    print(f"Libraries ({len(libs)}): {libs}")
    print(f"Discovered {len(modules)} Lean modules.")

    # Parse imports and verify local imports belong to declared libs
    deps: dict[str, list[str]] = {}
    import_errs: list[str] = []
    for mod, path in sorted(modules.items()):
        imps = parse_imports(path.read_text(encoding="utf-8", errors="replace"))
        deps[mod] = imps
        for imp in imps:
            if imp in modules:
                if not module_belongs_to_lib(imp, libs):
                    import_errs.append(f"UNDECLARED_LIB_IMPORT: {mod} imports {imp}")
            else:
                # Check if a local file exists outside declared libs
                cand = module_to_path(repo_root, imp)
                if cand.is_file():
                    import_errs.append(f"MISSING_LIB_DECL: {mod} imports local file {imp} not in lakefile.toml")

    all_errors: list[str] = list(import_errs)
    if not args.skip_lint:
        _theorems, lint_errs = lint_repo(
            repo_root, modules, args.expected_defs_sha256, args.allow_empty_solution
        )
        all_errors.extend(lint_errs)

    if all_errors:
        print(f"\nLINT/IMPORT ERRORS ({len(all_errors)}):")
        for e in all_errors[:50]:
            print("  -", e)
        if len(all_errors) > 50:
            print(f"  ... ({len(all_errors) - 50} more)")
        if args.error_log:
            Path(args.error_log).write_text("\n".join(all_errors) + "\n", encoding="utf-8")
        return 1
    else:
        print("LINT OK: all checks passed.")

    target_mods = args.targets if args.targets else sorted(modules.keys())
    for t in target_mods:
        if t not in modules:
            print(f"ERROR: unknown target module '{t}'")
            return 1

    extra_import_arts = ensure_extra_mathlib_oleans(args.lean, mathlib_root, Path(DEFAULT_EXTRA_CACHE))
    lean_path = build_lean_path(out_dir, upstream_cache, mathlib_root)
    print(f"Compiling {len(target_mods)} target root(s) into {out_dir} with -j {args.jobs}...")
    ok, compiled, skipped, elapsed, failed = compile_dag(
        repo_root=repo_root,
        target_mods=target_mods,
        modules=modules,
        deps=deps,
        out_dir=out_dir,
        upstream_cache=upstream_cache,
        lean_exe=args.lean,
        lean_path=lean_path,
        jobs=args.jobs,
        force=args.force,
        extra_args=args.lean_arg,
        extra_import_arts=extra_import_arts,
    )
    print(f"\nBUILD SUMMARY: compiled={compiled}, cached/skipped={skipped}, failed={len(failed)}, time={elapsed:.1f}s")
    if not ok:
        if args.error_log:
            blocks = [f"=== {m} ===\n{msg}\n" for m, msg in failed]
            Path(args.error_log).write_text("\n".join(blocks), encoding="utf-8")
            print(f"Full errors written to {args.error_log}")
        return 1

    if not args.skip_axioms:
        ax_mod = args.axioms_module
        ax_names = find_module_theorems_for_axioms(repo_root, ax_mod)
        audit_deps = dict(deps)
        audit_deps["AuditAxioms"] = [ax_mod]
        audit_arts = collect_import_arts(
            "AuditAxioms", audit_deps, modules, out_dir, upstream_cache, extra_import_arts
        )
        ax_ok, ax_errs = audit_axioms(repo_root, ax_mod, ax_names, args.lean, lean_path, audit_arts)
        if not ax_ok:
            print("AXIOM AUDIT FAILED:")
            for e in ax_errs:
                print("  -", e)
            return 1

    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
