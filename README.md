# superperm-lean

Lean 4.35.0 formalizations of superpermutation lower bounds, exact small-`n` certificates, saddle-plane structural theorems, and parametric `n ≡ 10, 13 (mod 21)` tropical-dual lower bounds, packaged for the [Superpermutation Almanac](https://superpermutations.com/lean.txt).

> **中文简介**：`superperm-lean` 是基于 Lean 4.35.0 的超排列下界形式化仓库，整合了零 `sorry`、零 `native_decide`、零自定义公理（仅 `{propext, Classical.choice, Quot.sound}`）的原创纯内核证明（4chan 下界、Houston `4chan + 1`、`S(5) ≥ 153`、`(f, g₃, w ≤ 4)` 鞍面闭环、模 21 参数化热带对偶下界）以及兼容许可证的上游基础库。仓库遵循 `main` 开发 + `submit/<slug>` 隔离提交分支工作流。

## Toolchain & Pins

| Component | Exact Pin |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.35.0` |
| Mathlib | `https://github.com/leanprover-community/mathlib4` @ `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `AlmanacDefs.lean` SHA-256 | `646a275b577134b5484b3f71b3b0e7c69d5322faabd8766cfe7a79d1e5495cab` |
| Allowed axioms | `{propext, Classical.choice, Quot.sound}` |
| Build system | Declarative `lakefile.toml` (no external code, no binaries) |

## Repository Structure

```text
AlmanacDefs.lean         Almanac definitions (judge-overwritten)
AlmanacStatement.lean    Almanac placeholder (judge-overwritten)
AlmanacChallenge.lean    Almanac placeholder (judge-overwritten)
AlmanacSolution.lean     Plain-grammar entry file for AlmanacSubmission
LowerLinks.lean          Top-level linking lemmas re-exporting Almanac-typed theorems

Superperm/
  Common/                Original pure-kernel superpermutation core, 4chan bound,
                         kernel-verified witnesses S(1)..S(5), deletion & escape identities
  SmallN/
    HoustonPlus1.lean    Original pure-kernel Houston 4chan + 1 (n ≥ 5) & exact S(5) = 153
    AlmanacLinks.lean    Bridge from Almanac.IsSuperpermutation / Almanac.fact to Superperm.*
    N9WSearch*.lean      Independent pure-kernel S(9) ≥ 408,470 (#45) via S.WStatement 9 1 55 9
                         (16 shards, ~15.4m 1-core / 3.24m @ -j 4, zero Tr BSTs)
    N9DualCert.lean      n = 9 quotient DFA dual cert specification (ρ = 9/203, d ∈ {0..17})
    N9MacroSound.lean    n = 9 generators, row templates & bokStep9 automaton soundness
    N9Hom*.lean          Pure-kernel 759,697-node ROOT-H witness-tree homomorphism cert (8 shards)
    N9ModelBridge.lean   Symbolic IsModelChain 9 → SandwichedCapacity macro-walk bridge
    N9Uncond408470.lean  Second independent pure-kernel S(9) ≥ 408,470 (#45) via ROOT-H (~21.3m 1-core)
  Saddle/
    SaddlePlane.lean     Original (f, g₃, w ≤ 4) zero-gap saddle theorem & Channel (i) closure
    ThreeColorSaddle.lean  3-color saddle structure theorem
    S6ConceptualClosure.lean  Conceptual closure for `S(6)`
  Parametric/
    TropicalDual.lean    Zero-Mathlib tropical-dual seam automaton machinery
    ParametricMod21.lean Zero-Mathlib parametric mod-21 lower bounds (n = 21q+10, 21q+13)
  Asymptotic/
    HalfarKernel.lean    Unconditional Halfar #9 (`n ≥ 7`) & `c₄ ≥ 2` in canonical `Almanac` form
    SandwichedCapacity.lean  Clean-room zero-slack-loss sandwiched `Theorem C` capacity bridge
    ClosedFormLower.lean Minimal `Almanac.Expr` ASTs (`53..69` nodes), universal `ConditionsC`,
                         sandwiched bridges, strict dominance & `c₆ = 13 > 10` gain over `#9`
    HighOrderDual.lean   Zero-Mathlib `R16-A / Dual Theorem G` (`Vm = 16, FVS = 1, Δspan = 0`),
                         `B_univ_r16` tightened spans, leading-term gains & `n = 15..24` table
    UnconditionalFiniteAndMod0Beyond65.lean
                         Unconditional pure-kernel S(16) ≥ 22,318,554,341,080 (+13,908 over #65)
    UnconditionalMod1Beyond65.lean
                         Unconditional pure-kernel Branch 1 (n = 3m+1, m ≥ 4, c₆ = 13 > 10)
    UnconditionalMod21Beyond65.lean
                         Unconditional pure-kernel mod-21 (n = 21q+13, q ≥ 1, beats #65)
  Tropical/
    W4BoundaryTheorem.lean  All-`n` Architecture A/B `W4` boundary theorem (zero Mathlib)
  BridgeCore.lean        Upstream Pantone ↔ Hunter-Raudvere bridge core (Apache-2.0)
  Bridge.lean            Upstream Pantone ↔ Hunter-Raudvere bridge (Apache-2.0)

Challenge.lean           Upstream Pantone upper-bound challenge defs (Apache-2.0)
Hunter/                  Upstream Hunter-Raudvere formalization (75 files, Apache-2.0)
PreimageChain/           Upstream Xiaolong Liu preimage-chain library (75 files, CC BY 4.0)
LowerBounds/             Upstream Jakub Halfar lower-bound library (21 files, Apache-2.0)

scripts/
  verify_repo.py         Linter, parallel DAG compiler, and #print axioms auditor
  make_submit_branch.py  Creates minimal submit/<slug> branches from main
```

### `main` vs `submit/<slug>` Workflow

- **`main`** holds the full theorem catalog, documentation, and internal modules. Its `AlmanacSolution.lean` exports the five unconditional pure-kernel canonical template theorems (`lower_five`, `houston_plus_one`, `fourchan_bound`, `lower_bound_from_7_halfar_B`, `asymptotic_lower_c4_2`).
- **`submit/<slug>`** branches are cut cleanly from `main` via `scripts/make_submit_branch.py` so each submission to `https://superpermutations.com/lean/submit` contains only the exact batch of theorems intended for review (at most 24 wrappers, strict plain `/lean.txt` grammar).
  - **`submit/n9-408470-kernel`** (primary, fastest ~15.4m 1-core): `lower_nine` (`Almanac.LowerBoundAt 9 408470`, upgrading `#45` from `native` to `kernel` via `N9WSearchSound`)
  - **`submit/n9-408470-rooth-kernel`** (independent backup, ~21.3m 1-core, 1.08 GB/core): `lower_nine` (`Almanac.LowerBoundAt 9 408470` via `N9Uncond408470` + `ROOT-H`)
  - **`submit/unconditional-beyond-65`**: 3 unconditional pure-kernel custom theorems strictly beyond `#9/#65` (`uncond_S16_ge_22318554341080`, `unconditional_branch1_c6_13`, `unconditional_mod21_r4_thm4LB`)
  - `submit/kernel-upgrades-n5-houston`: `lower_five` (`#10`) and `houston_plus_one` (`#4`)
  - `submit/kernel-upgrades-all3`: `lower_five` (`#10`), `houston_plus_one` (`#4`), and `fourchan_bound` (`#3`)
  - `submit/asymptotic-halfar-c4-and-r16`: `lower_bound_from_7_halfar_B` (`#9`) and `asymptotic_lower_c4_2` (`c_4 ≥ 2`)

## Theorem Catalog

### Exported in `AlmanacSolution.lean` (Canonical Templates)

| Wrapper Name | Almanac Target | Statement | Proof Module | Status in Almanac `api_bounds.json` |
| --- | --- | --- | --- | --- |
| `lower_five` | `#10` (`n = 5`) | `Almanac.LowerBoundAt 5 153` | `Superperm.SmallN.HoustonPlus1` | `#10` is `check_level = none`; note `#7` (Kisic, `kernel`) already covers `S(5) ≥ 153` |
| `houston_plus_one` | `#4` (`n ≥ 5`) | `Almanac.LowerBoundFrom 5 (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 2))` | `Superperm.SmallN.HoustonPlus1` | `#4` is `check_level = none`; note `#7` (Kisic, `kernel`) dominates for `n ≥ 6` and `c₄` |
| `fourchan_bound` | `#3` (`n ≥ 2`) | `Almanac.LowerBoundFrom 2 (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 3))` | `Superperm.Common.FourChanLB` | `#3` is `check_level = none`; `n = 3, 4` have no `kernel` entry (`#6`/`#55` are `reviewed`) |
| `lower_bound_from_7_halfar_B` | `#9` (`n ≥ 7`) | `Almanac.LowerBoundFrom 7 expr_halfar_B` (inlined AST) | `Superperm.Asymptotic.HalfarKernel` | Unconditional pure-kernel proof of Halfar's bound for all `n ≥ 7` |
| `asymptotic_lower_c4_2` | `c₄` (`(n-4)!` scale) | `Almanac.AsymptoticLowerAt 4 2` | `Superperm.Asymptotic.HalfarKernel` | Unconditional pure-kernel proof of `c₄ ≥ 2` |

> **Note on `NO_IMPROVEMENT` eligibility**: Under `/lean.txt`, the Almanac judges submissions per target (`n3..n14, c3, c4`), not per historical bound ID. Because `#7` (Kisic's bound, `check_level = kernel`) already proves `S(5) ≥ 153` and strictly stronger bounds for `n ≥ 6` and `c₄ = 2`, and `#6`/`#55` (`check_level = reviewed`, non-`native_decide`) already cover `S(3) ≥ 9` and `S(4) ≥ 33`, the live Almanac preview should always be checked before submitting; `lower_three` and `lower_four` are intentionally kept in `Superperm/SmallN/AlmanacLinks.lean` only and not exported in `AlmanacSolution.lean`.

### Additional Original Pure-Kernel Modules (Internal Library)

| Module | Key Results | Mathlib? |
| --- | --- | --- |
| `Superperm/Common/Cert5.lean` | Kernel-checked optimal superpermutations for `n = 4` (length 33) and `n = 5` (length 153) | No (core Lean) |
| `Superperm/Common/SuperpermCore.lean` | `IsSuperperm`, trivial LB `n! + (n-1)`, sound positional & scan checkers, `cert_n1_1`..`cert_n5_153` | Yes |
| `Superperm/Common/FourChanLB.lean` | `lb_4chan_universal` (`n ≥ 2`), `exact_small_values_n1_to_n4` | Yes |
| `Superperm/SmallN/HoustonPlus1.lean` | `houston_universal_plus1` (`n ≥ 5`), `exact_lb_n5`, `exact_S5_eq_153`, `exact_small_values_n1_to_n5` | Yes |
| `Superperm/Saddle/SaddlePlane.lean` | `f`-orbit/`g₃`-orbit theory, `w3_forbit_disjoint_forces_sig3`, zero-gap saddle closure | Yes |
| `Superperm/Parametric/TropicalDual.lean` | Pure Lean 4 tropical-dual seam-automaton potential checker | No (core Lean) |
| `Superperm/Parametric/ParametricMod21.lean` | Theorem 4 (42 symbolic classes), Theorems 1 & 2 (`n = 21q+13`, `21q+10`, all `q ≥ 1`), concrete `n = 31, 34, 52, 55` bounds beating Jung `#55` | No (core Lean) |
| `Superperm/Asymptotic/HalfarKernel.lean` | Unconditional Halfar `#9` (`n ≥ 7`), `c₄ ≥ 2`, concrete `n = 7..14` bounds in `Almanac` form | Yes |
| `Superperm/Asymptotic/SandwichedCapacity.lean` | Clean-room zero-slack-loss sandwiched `Theorem C` capacity bridge (`almanac_length_ge_boundC_sandwiched`) | Yes |
| `Superperm/Asymptotic/ClosedFormLower.lean` | Exact `r16_d09` `Almanac.Expr` ASTs (`53..69` nodes), universal `ConditionsC` for all branches, `SandwichedHStatement`-parameterized `Almanac` bridges, universal strict dominance & exact `c₆ = 13 > 10` gain over `#9` | Yes |
| `Superperm/Asymptotic/HighOrderDual.lean` | `R16-A / Dual Theorem G` (16 explicit polynomial potentials, tight transitions, zero-slack critical cycle via `TropicalDual`, 6 escape margins), exact leading-term gains (`+(59049/49)(n-13)!`, `+(2187/14)(n-11)!`, `+(567/40)(n-10)!`, `+(147/32)(n-9)!`, `+(343/256)(n-10)!`), `B_univ_r16` tightened spans, and `n = 15..24` dominance table vs `#65` and `#9` (symbolic dual/rational level; does not formalize the full 351-edge automaton extraction from `IsSuperpermutation`) | No (core Lean) |

## Local Verification

```powershell
# Using Lake (standard environment):
lake build AlmanacSolution

# Using scripts/verify_repo.py (direct lean.exe DAG builder + linter + axiom auditor):
python scripts/verify_repo.py --repo . --upstream-cache "$env:TEMP\superperm_lean_upstream_cache" --out-dir "$env:TEMP\superperm_lean_batch1_out" --jobs 4
```

All `.lean` files are checked for UTF-8 (no BOM), zero `\x0c`, `<= 10,000` lines, zero `sorry` / `native_decide` / `admit` / `unsafe` / `implemented_by` / `extern`, and `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`.

## License & Upstream Attribution

Original code in `Superperm/Common/`, `Superperm/SmallN/`, `Superperm/Saddle/`, `Superperm/Parametric/`, `LowerLinks.lean`, and `AlmanacSolution.lean` is licensed under **Apache-2.0** (see [LICENSE](LICENSE)).

Vendored upstream files (see [NOTICE](NOTICE) and [SOURCES.tsv](SOURCES.tsv) for exact commit SHAs, original paths, and SHA-256 digests):

- **Jay Pantone** — `superperm-upper-43-80` (`c8fb7ffdd69be1375580710ae11b47a295b1f0f6`), Apache-2.0: `Challenge.lean`
- **urdvr** — `superpermutations-hunter` (`d45222190031d162feb1f6f3cf5fe2d11fab726d`), Apache-2.0: `Hunter/*.lean`
- **Haruhiyuki (Xiaolong Liu)** — `superpermutations-preimage-chain-lower-bounds` (`8474c74a15fa59b8ce55bcf6bceaaa23b9a3dca8`), CC BY 4.0: `PreimageChain/*.lean`
- **Jakub Halfar (`jhalfar`)** — `superpermutations` (`64ab6a783731744882bc1886124faaf370fa9223`), Apache-2.0: `Superperm/BridgeCore.lean`, `Superperm/Bridge.lean`, `LowerBounds/*.lean`
