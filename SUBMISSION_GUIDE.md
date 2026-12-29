# Superpermutation Almanac Submission Guide

Step-by-step workflow for submitting a clean Lean 4.35.0 batch from `superperm-lean` to <https://superpermutations.com/lean/submit>.

> **Prerequisites**: A **public** GitHub repository under your **personal** account (not a fork, not an organization repo), Lean `v4.35.0`, Mathlib pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`, and clean `scripts/verify_repo.py` output (`LINT OK`, `0` compile errors, axioms strictly ⊆ `{propext, Classical.choice, Quot.sound}`).

## 1. Cut or Verify a Submission Branch

Keep `main` for development and full theorem catalogs. Cut a dedicated `submit/<slug>` branch with only the wrappers intended for the batch:

```powershell
# Example: S(5) >= 153 (#10) and Houston 4chan + 1 (#4)
python scripts/make_submit_branch.py `
  --slug kernel-upgrades-n5-houston `
  --imports AlmanacDefs LowerLinks `
  --theorem lower_five "Almanac.LowerBoundAt 5 153" "LowerLinks.lower_five" `
  --theorem houston_plus_one "Almanac.LowerBoundFrom 5 (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 2))" "LowerLinks.houston_plus_one" `
  --commit
```

Verify the branch locally before pushing:

```powershell
python scripts/verify_repo.py `
  --repo . `
  --upstream-cache "$env:TEMP\superperm_lean_upstream_cache" `
  --out-dir "$env:TEMP\superperm_lean_batch1_out" `
  --targets AlmanacSolution `
  --jobs 4
```

Or with standard Lake:

```powershell
lake build AlmanacSolution
printf 'import AlmanacSolution\n#print axioms AlmanacSubmission.lower_five\n' | lake env lean --stdin
```

Confirm:
- `LINT OK: all checks passed.`
- `BUILD SUMMARY: ... failed=0`
- Every `AXIOMS OK:` line lists only a subset of `['Classical.choice', 'Quot.sound', 'propext']`.
- No `.olean`, `.ilean`, `.dll`, `.exe`, `.o`, `.so`, or `.lake/` files are tracked by git (`git status` clean).

## 2. Configure GitHub Remote & Push

Create a **new empty public repository** (not a fork) under your own GitHub account, then add the remote and push `main` and the submission branch:

```powershell
git remote add origin https://github.com/<YOUR_USERNAME>/superperm-lean.git
git push -u origin main
git push -u origin submit/kernel-upgrades-n5-houston
```

(Active verified submission branches: `submit/n9-408470-kernel` for Almanac `#45` `S(9) ≥ 408,470` `native → kernel`, backup `submit/n9-408470-rooth-kernel`, and `submit/unconditional-beyond-65` for the 3 unconditional beyond-`#9/#65` custom theorems — `uncond_S16_ge_22318554341080` as an explicit `∀ w : Almanac.Word 16, ...` statement since `Almanac.LowerBoundAt` templates cover `3 ≤ n ≤ 14` only, plus `unconditional_branch1_c6_13` and `unconditional_mod21_r4_thm4LB`. Older template branches: `submit/kernel-upgrades-n5-houston`, `submit/kernel-upgrades-all3`, `submit/asymptotic-halfar-c4-and-r16`.)

> **Do not force-push or edit a submitted commit** after starting a submission. If you need a change, push a new commit or new branch and preview again.

## 3. Preview on <https://superpermutations.com/lean/submit>

1. Sign in with your GitHub account on <https://superpermutations.com/lean/submit>.
2. Enter your repository URL (`https://github.com/<YOUR_USERNAME>/superperm-lean`) and ref (`submit/kernel-upgrades-n5-houston`).
3. Run **Preview** and inspect every line:
   - Confirm each wrapper is classified as **Recognized template** (not Custom statement).
   - Confirm zero blocking codes (`TEMPLATE_PARAMETER_NONCANONICAL`, `TEMPLATE_PARAMETER_INVALID`, `PROOF_REFERENCE_UNSUPPORTED`, `NO_IMPROVEMENT`, `CLAIM_INCONSISTENT`).
   - Note: `NO_IMPROVEMENT` blocks submission if the live site determines that every target value of a claim is already covered by a stronger or equal accepted public result (for example, `#7` Kisic's bound already holds `check_level = kernel` for `n ≥ 5`, and `#6`/`#55` hold `check_level = reviewed` for `n = 3, 4`). If the preview reports `NO_IMPROVEMENT` on a wrapper, remove it on a new submission branch before submitting.
   - Check the **Authors** list (one per line: `@github_username` or name).

## 4. Submit & Wait for **Archived**

1. Verify the previewed commit SHA matches your pushed commit.
2. Check the **Source retention** permission box allowing the Almanac to permanently host the commit's files.
3. Click **Submit**. (An account may have 1 active submission at a time and up to 5 submissions per 24 hours; a batch of up to 24 wrappers counts as 1 submission.)
4. Keep the branch on GitHub until **My submissions** (`/me/lean`) shows status **Archived** (the site then holds its own single-commit git pack copy).

## 5. Clean Up the Temporary Branch

Once `/me/lean` shows **Archived** (and optionally after judging completes):

```powershell
git checkout main
git push origin --delete submit/kernel-upgrades-n5-houston
git branch -d submit/kernel-upgrades-n5-houston
```
