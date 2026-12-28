#!/usr/bin/env python3
"""Create or reset a clean submission branch submit/<slug> from main with a minimal AlmanacSolution.lean.

Usage:
  python scripts/make_submit_branch.py --slug lower-n6 --imports AlmanacDefs LowerLinks \
      --theorem lower_6 "Almanac.LowerBoundAt 6 872" "LowerLinks.lower_6"
"""
from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path


def run_git(repo: Path, *args: str) -> str:
    res = subprocess.run(
        ["git", *args],
        cwd=repo,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    return res.stdout.strip()


def main() -> int:
    parser = argparse.ArgumentParser(description="Cut/reset a submit/<slug> branch from main")
    parser.add_argument("--repo", default=str(Path(__file__).resolve().parent.parent))
    parser.add_argument("--slug", required=True, help="Branch suffix; creates/resets submit/<slug>")
    parser.add_argument("--base", default="main", help="Base ref to branch from (default: main)")
    parser.add_argument("--imports", nargs="+", required=True, help="Modules to import in AlmanacSolution.lean")
    parser.add_argument(
        "--theorem",
        dest="theorems",
        nargs=3,
        action="append",
        metavar=("NAME", "TYPE", "REF"),
        required=True,
        help="Add a theorem wrapper: NAME TYPE REF (repeatable, max 24)",
    )
    parser.add_argument("--commit", action="store_true", help="Commit AlmanacSolution.lean on the new branch")
    args = parser.parse_args()

    if len(args.theorems) > 24:
        print(f"ERROR: Almanac batches allow at most 24 theorems (got {len(args.theorems)})", file=sys.stderr)
        return 1

    repo = Path(args.repo).resolve()
    branch = f"submit/{args.slug}"

    status = run_git(repo, "status", "--porcelain")
    if status:
        print("ERROR: working tree is not clean. Commit or stash changes first:\n" + status, file=sys.stderr)
        return 1

    run_git(repo, "checkout", "-B", branch, args.base)

    lines: list[str] = []
    for imp in args.imports:
        if imp in {"AlmanacChallenge", "AlmanacSolution"}:
            print(f"ERROR: AlmanacSolution.lean may not import {imp}", file=sys.stderr)
            return 1
        lines.append(f"import {imp}")
    lines.append("")
    lines.append("namespace AlmanacSubmission")
    lines.append("")
    for name, ty, ref in args.theorems:
        lines.append(f"theorem {name} : {ty} := {ref}")
        lines.append("")
    lines.append("end AlmanacSubmission")
    lines.append("")

    sol_path = repo / "AlmanacSolution.lean"
    sol_path.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"Prepared branch '{branch}' from '{args.base}' with {len(args.theorems)} theorem(s).")

    if args.commit:
        run_git(repo, "add", "AlmanacSolution.lean")
        run_git(repo, "commit", "-m", f"submission: {args.slug}")
        print(f"Committed AlmanacSolution.lean on '{branch}'.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
