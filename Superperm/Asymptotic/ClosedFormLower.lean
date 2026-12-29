import AlmanacDefs
import Superperm.Asymptotic.HalfarKernel
import Superperm.Asymptotic.SandwichedCapacity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Closed-Form Lower-Bound Order Estimation Beyond Halfar `#9`

This module formalizes two cleanly separated layers in pure Lean 4.35.0 kernel
(`0 sorry`, `0 native_decide`, axioms `⊆ {propext, Classical.choice, Quot.sound}`):

1. **Unconditional `Almanac.IsSuperpermutation` Lower Bounds** (re-exported from `HalfarKernel`):
   - `lower_bound_from_7_halfar_B : Almanac.LowerBoundFrom 7 expr_halfar_B` (Almanac `#9`),
   - `asymptotic_lower_c4_2 : Almanac.AsymptoticLowerAt 4 2` (`c_4 ≥ 2`).

2. **Minimal Closed-Form `Almanac.Expr` ASTs, Universal `ConditionsC`, Sandwiched Bridges,
   and Strict Dominance Beyond `#9`** (from `r16_d09` `lean_ready_asymptotic_certs.json`):
   - `expr_branch1_c6_13_vs_halfar` (53 nodes, `n = 3m + 1 ≥ 16`, `t = (4n - 13) / 3`, `p = 4`),
   - `expr_uniform_all_n_ge_15` (65 nodes, ALL `n ≥ 15`, `t = (4n² - 9n - 9) / 9`, `p = (n² + 45) / 9`),
   - `expr_branch0_smooth_mod3_0` (69 nodes, `n = 3m ≥ 15`, `t = (4n⁶ - 9n⁵ - 36n⁴ - 9) / (9n⁴)`),
   - Universal `∀ n` / `∀ m` / `∀ q` proofs of `ConditionsC` for **all** branches:
     `branch1_c6_13`, `uniform_all_n_ge_15`, `branch0_smooth`, `branch0_mod0_all`,
     `branch1_mod1_all`, `branch2_mod2_all`, and `branch2_plus_m1mod6_all`,
   - Exact `expr.eval n ≤ (boundC n cn bn q : ℚ)` and `SandwichedHStatement → Almanac.IsSuperpermutation`
     bridge theorems (keeping the window-exclusion hypothesis `SandwichedHStatement` 100% explicit!),
   - Universal strict dominance theorems proving all three closed-form expressions strictly
     exceed Halfar `#9` for ALL `m ≥ 5` / ALL `n ≥ 15`, plus the exact asymptotic `c_6 = 13 > 10`
     order-gain theorem (`+(3 - ε) * (n - 6)!` over Halfar `#9` on `n = 3m + 1`)!

> **Boundary-Constant Audit Note (`bn = 2 * q + bn_aut`)**:
> Automaton-side boundary constants `bn_aut` computed against `rem = (n - 2)! - (n - 1)` convert
> into `boundC`'s `(n - 2)! - (n - 2)` formula via `bn = 2 * q + bn_aut` (e.g. Branch 1 uses
> `bn = 2 * q + 16`, preserving `c_6 = 13 > 10`; `ParametricMod21` uses `bn = 2 * q_p + 2 * (7 * d + 1)`,
> matching `thm4LB` verbatim; `n = 16` uses `bn = 238`, yielding the exact same integer
> `22,318,554,341,080`). The unconditional end-to-end pure-kernel theorems using these exact
> constants live in `UnconditionalMod1Beyond65`, `UnconditionalMod21Beyond65`, and
> `UnconditionalFiniteAndMod0Beyond65`.
-/

namespace Superperm.Asymptotic.ClosedFormLower

open SuperpermLowerBounds Superperm.Asymptotic.HalfarKernel Superperm.Asymptotic.SandwichedCapacity

/-! ## 1. Unconditional `Almanac` Exports (from `HalfarKernel`) -/

/-- Unconditional Halfar `#9` lower bound for all `n ≥ 7`. -/
theorem lower_bound_from_7_halfar_B : Almanac.LowerBoundFrom 7 expr_halfar_B :=
  HalfarKernel.lower_bound_from_7_halfar_B

/-- Unconditional asymptotic lower bound `c_4 ≥ 2` at the `(n - 4)!` scale. -/
theorem asymptotic_lower_c4_2 : Almanac.AsymptoticLowerAt 4 2 :=
  HalfarKernel.asymptotic_lower_c4_2

/-! ## 2. Helpers: Ceiling Division & `hpv` / `Almanac.fact` Bridges -/

private theorem div_rat_le_ceil_nat {A d : ℕ} (hd : 0 < d) :
    (A : ℚ) / (d : ℚ) ≤ (((A + d - 1) / d : ℕ) : ℚ) := by
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdQ]
  have hmod : (A + d - 1) % d < d := Nat.mod_lt _ hd
  have hdiv : d * ((A + d - 1) / d) + (A + d - 1) % d = A + d - 1 := Nat.div_add_mod _ _
  have hnat : A ≤ ((A + d - 1) / d) * d := by
    have : ((A + d - 1) / d) * d = d * ((A + d - 1) / d) := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

private theorem hpv_cast_rat {n : ℕ} (hn : 3 ≤ n) :
    (hpv n : ℚ) =
      (n.factorial : ℚ) + ((n - 1).factorial : ℚ) + ((n - 2).factorial : ℚ) + (n : ℚ) - 3 := by
  have hbase_ge3 : 3 ≤ n.factorial + (n - 1).factorial + (n - 2).factorial + n := by omega
  unfold hpv
  rw [Nat.cast_sub hbase_ge3]
  push_cast
  rfl

private theorem almanac_base_eval {n : ℕ} (hn : 3 ≤ n) :
    ((Almanac.fact (n - 0) : ℕ) : ℚ) + ((Almanac.fact (n - 1) : ℕ) : ℚ) +
      (((Almanac.fact (n - 2) : ℕ) : ℚ) + ((n : ℚ) - 3)) = (hpv n : ℚ) := by
  have h0 : Almanac.fact (n - 0) = n.factorial := by
    simpa using Superperm.SmallN.AlmanacLinks.almanac_fact_eq n
  have h1 : Almanac.fact (n - 1) = (n - 1).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 1)
  have h2 : Almanac.fact (n - 2) = (n - 2).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 2)
  rw [h0, h1, h2, hpv_cast_rat hn]
  ring

private theorem boundC_ge_rat {n cn bn q : ℕ} (hn : 5 ≤ n) (hcond : ConditionsC n cn bn q) :
    (hpv n : ℚ) +
      ((2 : ℚ) * (q : ℚ) * ((n - 2).factorial : ℚ) -
        ((2 : ℚ) * (q : ℚ) * ((n : ℚ) - 2) + (bn : ℚ))) /
        ((q : ℚ) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - (cn : ℚ) * ((n : ℚ) - 1)) ≤
      (boundC n cn bn q : ℚ) := by
  have hpi_pos : 0 < piC n cn q := hcond.piC_pos hn
  have hnum_le : 2 * q * (n - 2) + bn ≤ 2 * q * (n - 2).factorial :=
    hcond.full_end_le_factorial hn
  have hpi_cast :
      ((piC n cn q : ℕ) : ℚ) =
        (q : ℚ) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - (cn : ℚ) * ((n : ℚ) - 1) := by
    have hZ := hcond.piC_cast hn
    exact_mod_cast hZ
  have hnum_cast :
      ((2 * q * (n - 2).factorial - (2 * q * (n - 2) + bn) : ℕ) : ℚ) =
        (2 : ℚ) * (q : ℚ) * ((n - 2).factorial : ℚ) -
          ((2 : ℚ) * (q : ℚ) * ((n : ℚ) - 2) + (bn : ℚ)) := by
    rw [Nat.cast_sub hnum_le]
    push_cast [Nat.cast_sub (by omega : 2 ≤ n)]
    ring
  have hceil := div_rat_le_ceil_nat
    (A := 2 * q * (n - 2).factorial - (2 * q * (n - 2) + bn)) hpi_pos
  rw [hnum_cast, hpi_cast] at hceil
  unfold boundC
  rw [Nat.cast_add]
  linarith

/-! ## 3. Exact `Almanac.Expr` ASTs from `r16_d09` `lean_ready_asymptotic_certs.json` -/

/-- Exact 53-node `Almanac.Expr` AST for `branch1_c6_13_vs_halfar` (`n = 3m + 1 ≥ 16`):
`t = (4n - 13) / 3`, `p = 4` (achieves `c_6 = 13 > 10` vs Halfar `#9`). -/
def expr_branch1_c6_13_vs_halfar : Almanac.Expr :=
  .add
    (.add
      (.add (.fact 0) (.fact 1))
      (.add (.fact 2) (.sub .var (.const 3))))
    (.div
      (.sub
        (.mul
          (.sub (.mul (.const 4) .var) (.const 13))
          (.sub (.mul (.const 2) (.fact 2)) (.mul (.const 2) (.sub .var (.const 2)))))
        (.mul (.mul (.const 4) (.const 4)) (.const 3)))
      (.sub
        (.mul
          (.sub (.mul (.const 4) .var) (.const 13))
          (.add (.sub (.pow 2) (.mul (.const 4) .var)) (.const 1)))
        (.mul (.mul (.const 2) (.sub .var (.const 1))) (.const 3))))

/-- Exact 65-node `Almanac.Expr` AST for `uniform_all_n_ge_15` (ALL `n ≥ 15`):
`t = (4n² - 9n - 9) / 9`, `p = (n² + 45) / 9` (`c_7` gain `+9` over Halfar `#9`). -/
def expr_uniform_all_n_ge_15 : Almanac.Expr :=
  .add
    (.add
      (.add (.fact 0) (.fact 1))
      (.add (.fact 2) (.sub .var (.const 3))))
    (.div
      (.sub
        (.mul
          (.sub (.sub (.mul (.const 4) (.pow 2)) (.mul (.const 9) .var)) (.const 9))
          (.sub (.mul (.const 2) (.fact 2)) (.mul (.const 2) (.sub .var (.const 2)))))
        (.mul (.mul (.const 4) (.add (.mul (.const (1 / 9)) (.pow 2)) (.const 5))) (.const 9)))
      (.sub
        (.mul
          (.sub (.sub (.mul (.const 4) (.pow 2)) (.mul (.const 9) .var)) (.const 9))
          (.add (.sub (.pow 2) (.mul (.const 4) .var)) (.const 1)))
        (.mul (.mul (.const 2) (.sub .var (.const 1))) (.const 9))))

/-- Exact 69-node `Almanac.Expr` AST for `branch0_smooth_mod3_0` (`n = 3m ≥ 15`):
`t = (4n⁶ - 9n⁵ - 36n⁴ - 9) / (9n⁴)`, `p = (n + 15) / 3`. -/
def expr_branch0_smooth_mod3_0 : Almanac.Expr :=
  .add
    (.add
      (.add (.fact 0) (.fact 1))
      (.add (.fact 2) (.sub .var (.const 3))))
    (.div
      (.sub
        (.mul
          (.sub
            (.sub (.sub (.mul (.const (4 / 9)) (.pow 6)) (.pow 5)) (.mul (.const 4) (.pow 4)))
            (.const 1))
          (.sub (.mul (.const 2) (.fact 2)) (.mul (.const 2) (.sub .var (.const 2)))))
        (.mul (.mul (.const 4) (.add (.mul (.const (1 / 3)) .var) (.const 5))) (.pow 4)))
      (.sub
        (.mul
          (.sub
            (.sub (.sub (.mul (.const (4 / 9)) (.pow 6)) (.pow 5)) (.mul (.const 4) (.pow 4)))
            (.const 1))
          (.add (.sub (.pow 2) (.mul (.const 4) .var)) (.const 1)))
        (.mul (.mul (.const 2) (.sub .var (.const 1))) (.pow 4))))

/-- Exact evaluation formula for `expr_branch1_c6_13_vs_halfar`. -/
theorem expr_branch1_c6_13_eval_eq {n : ℕ} (hn : 3 ≤ n) :
    expr_branch1_c6_13_vs_halfar.eval n =
      (hpv n : ℚ) +
        ((4 * (n : ℚ) - 13) * (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) - 48) /
          ((4 * (n : ℚ) - 13) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 6 * ((n : ℚ) - 1)) := by
  have hb := almanac_base_eval hn
  have h2 : Almanac.fact (n - 2) = (n - 2).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 2)
  change
    (((Almanac.fact (n - 0) : ℕ) : ℚ) + ((Almanac.fact (n - 1) : ℕ) : ℚ) +
      (((Almanac.fact (n - 2) : ℕ) : ℚ) + ((n : ℚ) - 3))) +
      (((4 : ℚ) * (n : ℚ) - 13) *
        ((2 : ℚ) * ((Almanac.fact (n - 2) : ℕ) : ℚ) - (2 : ℚ) * ((n : ℚ) - 2)) -
        ((4 : ℚ) * (4 : ℚ)) * (3 : ℚ)) /
        (((4 : ℚ) * (n : ℚ) - 13) * ((n : ℚ) ^ 2 - (4 : ℚ) * (n : ℚ) + 1) -
          ((2 : ℚ) * ((n : ℚ) - 1)) * (3 : ℚ)) = _
  rw [hb, h2]
  congr 1
  ring_nf

/-- Exact evaluation formula for `expr_uniform_all_n_ge_15`. -/
theorem expr_uniform_eval_eq {n : ℕ} (hn : 3 ≤ n) :
    expr_uniform_all_n_ge_15.eval n =
      (hpv n : ℚ) +
        ((4 * (n : ℚ) * (n : ℚ) - 9 * (n : ℚ) - 9) *
          (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) -
          4 * ((n : ℚ) * (n : ℚ) + 45)) /
          ((4 * (n : ℚ) * (n : ℚ) - 9 * (n : ℚ) - 9) *
            ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 18 * ((n : ℚ) - 1)) := by
  have hb := almanac_base_eval hn
  have h2 : Almanac.fact (n - 2) = (n - 2).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 2)
  change
    (((Almanac.fact (n - 0) : ℕ) : ℚ) + ((Almanac.fact (n - 1) : ℕ) : ℚ) +
      (((Almanac.fact (n - 2) : ℕ) : ℚ) + ((n : ℚ) - 3))) +
      (((4 : ℚ) * (n : ℚ) ^ 2 - (9 : ℚ) * (n : ℚ) - 9) *
        ((2 : ℚ) * ((Almanac.fact (n - 2) : ℕ) : ℚ) - (2 : ℚ) * ((n : ℚ) - 2)) -
        ((4 : ℚ) * ((1 / 9 : ℚ) * (n : ℚ) ^ 2 + 5)) * (9 : ℚ)) /
        (((4 : ℚ) * (n : ℚ) ^ 2 - (9 : ℚ) * (n : ℚ) - 9) *
          ((n : ℚ) ^ 2 - (4 : ℚ) * (n : ℚ) + 1) -
          ((2 : ℚ) * ((n : ℚ) - 1)) * (9 : ℚ)) = _
  rw [hb, h2]
  congr 1
  ring_nf

/-- Exact evaluation formula for `expr_branch0_smooth_mod3_0`. -/
theorem expr_branch0_smooth_eval_eq {n : ℕ} (hn : 3 ≤ n) :
    expr_branch0_smooth_mod3_0.eval n =
      (hpv n : ℚ) +
        ((4 * (n : ℚ) ^ 6 - 9 * (n : ℚ) ^ 5 - 36 * (n : ℚ) ^ 4 - 9) *
          (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) -
          12 * ((n : ℚ) + 15) * (n : ℚ) ^ 4) /
          ((4 * (n : ℚ) ^ 6 - 9 * (n : ℚ) ^ 5 - 36 * (n : ℚ) ^ 4 - 9) *
            ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 18 * (n : ℚ) ^ 4 * ((n : ℚ) - 1)) := by
  have hb := almanac_base_eval hn
  have h2 : Almanac.fact (n - 2) = (n - 2).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 2)
  change
    (((Almanac.fact (n - 0) : ℕ) : ℚ) + ((Almanac.fact (n - 1) : ℕ) : ℚ) +
      (((Almanac.fact (n - 2) : ℕ) : ℚ) + ((n : ℚ) - 3))) +
      ((((4 / 9 : ℚ) * (n : ℚ) ^ 6 - (n : ℚ) ^ 5 - (4 : ℚ) * (n : ℚ) ^ 4) - 1) *
        ((2 : ℚ) * ((Almanac.fact (n - 2) : ℕ) : ℚ) - (2 : ℚ) * ((n : ℚ) - 2)) -
        ((4 : ℚ) * ((1 / 3 : ℚ) * (n : ℚ) + 5)) * (n : ℚ) ^ 4) /
        ((((4 / 9 : ℚ) * (n : ℚ) ^ 6 - (n : ℚ) ^ 5 - (4 : ℚ) * (n : ℚ) ^ 4) - 1) *
          ((n : ℚ) ^ 2 - (4 : ℚ) * (n : ℚ) + 1) -
          ((2 : ℚ) * ((n : ℚ) - 1)) * (n : ℚ) ^ 4) = _
  rw [hb, h2]
  congr 1
  have hnum :
      (((4 / 9 : ℚ) * (n : ℚ) ^ 6 - (n : ℚ) ^ 5 - (4 : ℚ) * (n : ℚ) ^ 4) - 1) *
        ((2 : ℚ) * ((n - 2).factorial : ℚ) - (2 : ℚ) * ((n : ℚ) - 2)) -
        ((4 : ℚ) * ((1 / 3 : ℚ) * (n : ℚ) + 5)) * (n : ℚ) ^ 4 =
      ((4 * (n : ℚ) ^ 6 - 9 * (n : ℚ) ^ 5 - 36 * (n : ℚ) ^ 4 - 9) *
        (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) -
        12 * ((n : ℚ) + 15) * (n : ℚ) ^ 4) / 9 := by ring
  have hden :
      (((4 / 9 : ℚ) * (n : ℚ) ^ 6 - (n : ℚ) ^ 5 - (4 : ℚ) * (n : ℚ) ^ 4) - 1) *
        ((n : ℚ) ^ 2 - (4 : ℚ) * (n : ℚ) + 1) -
        ((2 : ℚ) * ((n : ℚ) - 1)) * (n : ℚ) ^ 4 =
      ((4 * (n : ℚ) ^ 6 - 9 * (n : ℚ) ^ 5 - 36 * (n : ℚ) ^ 4 - 9) *
        ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 18 * (n : ℚ) ^ 4 * ((n : ℚ) - 1)) / 9 := by ring
  rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num : (9 : ℚ) ≠ 0)]

/-! ## 4. Universal Symbolic `ConditionsC` Proofs (All Infinite Branches!) -/

/-- Helper: prove `ConditionsC k cn bn q` from `ℤ` inequalities. -/
private theorem conditionsC_of_int {k cn bn q : ℕ} (hk : 5 ≤ k) (hq : 0 < q)
    (hi : (bn : ℤ) + (cn : ℤ) * (k : ℤ) ≤ (q : ℤ) * (k : ℤ) * ((k : ℤ) - 5))
    (hii : (bn : ℤ) + 4 * (cn : ℤ) + 2 * (q : ℤ) * (k : ℤ) ≤
      4 * (q : ℤ) * ((k : ℤ) - 3) + ((q : ℤ) * ((k : ℤ) - 5) - (cn : ℤ)) * ((k : ℤ) - 2))
    (hiii : 2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ) + (cn : ℤ) * ((k : ℤ) - 1) ≤
      (q : ℤ) * ((k : ℤ) * (k : ℤ) - 4 * (k : ℤ) + 1)) :
    ConditionsC k cn bn q where
  q_pos := hq
  cond_i := by
    have hZ : ((bn + cn * k : ℕ) : ℤ) ≤ ((q * k * (k - 5) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hk]
      exact hi
    exact_mod_cast hZ
  cond_ii := by
    have hslope : cn ≤ q * (k - 5) := by
      have h1 : (cn : ℤ) * (k : ℤ) ≤ (q : ℤ) * ((k : ℤ) - 5) * (k : ℤ) := by linarith
      have h2 : (cn : ℤ) ≤ (q : ℤ) * ((k : ℤ) - 5) :=
        le_of_mul_le_mul_right h1 (by positivity : (0 : ℤ) < (k : ℤ))
      have h3 : ((cn : ℕ) : ℤ) ≤ ((q * (k - 5) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hk]
        exact h2
      exact_mod_cast h3
    have hZ :
        ((bn + 4 * cn + 2 * q * k : ℕ) : ℤ) ≤
          ((4 * q * (k - 3) + (q * (k - 5) - cn) * (k - 2) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hk, Nat.cast_sub (by omega : 3 ≤ k),
        Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub hslope]
      exact hii
    exact_mod_cast hZ
  cond_iii := by
    have hkk : 4 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have hZ :
        ((2 * q * (k - 2) + bn + cn * (k - 1) : ℕ) : ℤ) ≤
          ((q * (k * k - 4 * k + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_sub hkk]
      exact hiii
    exact_mod_cast hZ

/-- Universal `ConditionsC` for `branch1_c6_13_vs_halfar` (`n = 3m + 1`, ALL `m ≥ 4`). -/
theorem conditionsC_branch1_c6_13 {m : ℕ} (hm : 4 ≤ m) :
    ConditionsC (3 * m + 1) 2 16 (4 * m - 3) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hsub1 : ((4 * m - 3 : ℕ) : ℤ) = 4 * (m : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * m)]; push_cast; rfl
  apply conditionsC_of_int (by omega) (by omega)
  · push_cast; rw [hsub1]
    have : (4 * (m : ℤ) - 3) * (3 * (m : ℤ) + 1) * (3 * (m : ℤ) + 1 - 5) - (16 + 2 * (3 * (m : ℤ) + 1)) =
        36 * ((m : ℤ) - 4) ^ 3 + 369 * ((m : ℤ) - 4) ^ 2 + 1229 * ((m : ℤ) - 4) + 1310 := by ring
    have hd : 0 ≤ (m : ℤ) - 4 := by linarith
    nlinarith [sq_nonneg ((m : ℤ) - 4), mul_nonneg hd (sq_nonneg ((m : ℤ) - 4))]
  · push_cast; rw [hsub1]
    have : 4 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) + 1 - 3) + ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) + 1 - 5) - 2) * (3 * (m : ℤ) + 1 - 2) -
        (16 + 4 * 2 + 2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) + 1)) =
        36 * ((m : ℤ) - 4) ^ 3 + 369 * ((m : ℤ) - 4) ^ 2 + 1221 * ((m : ℤ) - 4) + 1280 := by ring
    have hd : 0 ≤ (m : ℤ) - 4 := by linarith
    nlinarith [sq_nonneg ((m : ℤ) - 4), mul_nonneg hd (sq_nonneg ((m : ℤ) - 4))]
  · push_cast; rw [hsub1]; nlinarith

/-- Universal `ConditionsC` for `uniform_all_n_ge_15` (ALL `n ≥ 14`). -/
theorem conditionsC_uniform_ge_15 {n : ℕ} (hn : 14 ≤ n) :
    ConditionsC n 18 (4 * (n * n + 45)) (4 * n * n - 9 * n - 9) := by
  have hnZ : (14 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have h1 : 9 * n ≤ 4 * n * n := Nat.mul_le_mul_right n (by omega)
  have h2 : 9 ≤ 4 * n * n - 9 * n := by
    have hZ : (9 : ℤ) ≤ 4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) := by nlinarith
    have hZ' : ((9 : ℕ) : ℤ) ≤ ((4 * n * n - 9 * n : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1]; exact hZ
    exact_mod_cast hZ'
  have hqZ : ((4 * n * n - 9 * n - 9 : ℕ) : ℤ) = 4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) - 9 := by
    push_cast [Nat.cast_sub h2, Nat.cast_sub h1]; ring
  have hqpos : 0 < 4 * n * n - 9 * n - 9 := by
    have : (0 : ℤ) < 4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) - 9 := by nlinarith
    rw [← hqZ] at this; exact_mod_cast this
  apply conditionsC_of_int (by omega) hqpos
  · rw [hqZ]; push_cast
    have hd : 0 ≤ (n : ℤ) - 14 := by linarith
    have : (4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) - 9) * (n : ℤ) * ((n : ℤ) - 5) - (4 * ((n : ℤ) * (n : ℤ) + 45) + 18 * (n : ℤ)) =
        4 * ((n : ℤ) - 14) ^ 4 + 195 * ((n : ℤ) - 14) ^ 3 + 3518 * ((n : ℤ) - 14) ^ 2 + 27775 * ((n : ℤ) - 14) + 80558 := by ring
    nlinarith [sq_nonneg ((n : ℤ) - 14), mul_nonneg hd (sq_nonneg ((n : ℤ) - 14)), sq_nonneg (((n : ℤ) - 14) ^ 2)]
  · rw [hqZ]; push_cast
    have hd : 0 ≤ (n : ℤ) - 14 := by linarith
    have : (4 * (4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) - 9) * ((n : ℤ) - 3) +
        ((4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) - 9) * ((n : ℤ) - 5) - 18) * ((n : ℤ) - 2)) -
        (4 * ((n : ℤ) * (n : ℤ) + 45) + 4 * 18 + 2 * (4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) - 9) * (n : ℤ)) =
        4 * ((n : ℤ) - 14) ^ 4 + 195 * ((n : ℤ) - 14) ^ 3 + 3510 * ((n : ℤ) - 14) ^ 2 + 27569 * ((n : ℤ) - 14) + 79224 := by ring
    nlinarith [sq_nonneg ((n : ℤ) - 14), mul_nonneg hd (sq_nonneg ((n : ℤ) - 14)), sq_nonneg (((n : ℤ) - 14) ^ 2)]
  · rw [hqZ]; push_cast
    have hd : 0 ≤ (n : ℤ) - 14 := by linarith
    have : (4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) - 9) * ((n : ℤ) * (n : ℤ) - 4 * (n : ℤ) + 1) -
        (2 * (4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) - 9) * ((n : ℤ) - 2) + 4 * ((n : ℤ) * (n : ℤ) + 45) + 18 * ((n : ℤ) - 1)) =
        4 * ((n : ℤ) - 14) ^ 4 + 191 * ((n : ℤ) - 14) ^ 3 + 3379 * ((n : ℤ) - 14) ^ 2 + 26199 * ((n : ℤ) - 14) + 74735 := by ring
    nlinarith [sq_nonneg ((n : ℤ) - 14), mul_nonneg hd (sq_nonneg ((n : ℤ) - 14)), sq_nonneg (((n : ℤ) - 14) ^ 2)]

/-- Universal `ConditionsC` for `branch0_smooth_mod3_0` (`n = 3m`, ALL `m ≥ 4`). -/
theorem conditionsC_branch0_smooth {m : ℕ} (hm : 4 ≤ m) :
    let n := 3 * m
    ConditionsC n (18 * n ^ 4) (12 * (n + 15) * n ^ 4)
      (4 * n ^ 6 - 9 * n ^ 5 - 36 * n ^ 4 - 9) := by
  intro n
  have hn : 12 ≤ n := by omega
  have hnZ : (12 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hn4 : (0 : ℤ) < (n : ℤ) ^ 4 := by positivity
  have h1 : 9 * n ^ 5 ≤ 4 * n ^ 6 := by
    have hZ : (9 : ℤ) * (n : ℤ) ^ 5 ≤ 4 * (n : ℤ) ^ 6 := by
      have hp : (0 : ℤ) < (n : ℤ) ^ 5 := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (9 : ℤ) ≤ 4 * (n : ℤ)) hp.le
      linarith [show 4 * (n : ℤ) * (n : ℤ) ^ 5 = 4 * (n : ℤ) ^ 6 by ring]
    exact_mod_cast hZ
  have h2 : 36 * n ^ 4 ≤ 4 * n ^ 6 - 9 * n ^ 5 := by
    have hZ : (36 : ℤ) * (n : ℤ) ^ 4 ≤ 4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 := by
      have hp : (4 : ℤ) * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 =
          (n : ℤ) ^ 4 * (4 * (n : ℤ) ^ 2 - 9 * (n : ℤ) - 36) := by ring
      have hq : 0 ≤ 4 * (n : ℤ) ^ 2 - 9 * (n : ℤ) - 36 := by nlinarith
      linarith [mul_nonneg hn4.le hq]
    have hZ' : ((36 * n ^ 4 : ℕ) : ℤ) ≤ ((4 * n ^ 6 - 9 * n ^ 5 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1]; exact hZ
    exact_mod_cast hZ'
  have h3 : 9 ≤ 4 * n ^ 6 - 9 * n ^ 5 - 36 * n ^ 4 := by
    have hZ : (9 : ℤ) ≤ 4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 := by
      have hp : (4 : ℤ) * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 =
          (n : ℤ) ^ 4 * (4 * (n : ℤ) ^ 2 - 9 * (n : ℤ) - 36) := by ring
      have hq : 1 ≤ 4 * (n : ℤ) ^ 2 - 9 * (n : ℤ) - 36 := by nlinarith
      have h4 : (9 : ℤ) ≤ (n : ℤ) ^ 4 := by nlinarith
      nlinarith
    have hZ' : ((9 : ℕ) : ℤ) ≤ ((4 * n ^ 6 - 9 * n ^ 5 - 36 * n ^ 4 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h2, Nat.cast_sub h1]; exact hZ
    exact_mod_cast hZ'
  have hqZ : ((4 * n ^ 6 - 9 * n ^ 5 - 36 * n ^ 4 - 9 : ℕ) : ℤ) =
      4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 - 9 := by
    push_cast [Nat.cast_sub h3, Nat.cast_sub h2, Nat.cast_sub h1]; ring
  have hqpos : 0 < 4 * n ^ 6 - 9 * n ^ 5 - 36 * n ^ 4 - 9 := by
    have : (0 : ℤ) < 4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 - 9 := by
      have hp : (4 : ℤ) * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 =
          (n : ℤ) ^ 4 * (4 * (n : ℤ) ^ 2 - 9 * (n : ℤ) - 36) := by ring
      have hq : 1 ≤ 4 * (n : ℤ) ^ 2 - 9 * (n : ℤ) - 36 := by nlinarith
      have h4 : (10 : ℤ) ≤ (n : ℤ) ^ 4 := by nlinarith
      nlinarith
    rw [← hqZ] at this; exact_mod_cast this
  apply conditionsC_of_int (by omega) hqpos
  · rw [hqZ]; push_cast
    have hsub :
        (4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 - 9) * (n : ℤ) * ((n : ℤ) - 5) -
        (12 * ((n : ℤ) + 15) * (n : ℤ) ^ 4 + 18 * (n : ℤ) ^ 4 * (n : ℤ)) =
        (n : ℤ) ^ 4 * (4 * (n : ℤ) ^ 4 - 29 * (n : ℤ) ^ 3 + 9 * (n : ℤ) ^ 2 + 150 * (n : ℤ) - 180)
        - 9 * (n : ℤ) * ((n : ℤ) - 5) := by ring
    have hpoly : 4 * (n : ℤ) ^ 4 - 29 * (n : ℤ) ^ 3 + 9 * (n : ℤ) ^ 2 + 150 * (n : ℤ) - 180 ≥ 100 := by
      have hp : 4 * (n : ℤ) ^ 4 - 29 * (n : ℤ) ^ 3 + 9 * (n : ℤ) ^ 2 + 150 * (n : ℤ) - 180 =
          (n : ℤ) ^ 2 * (4 * (n : ℤ) ^ 2 - 29 * (n : ℤ) + 9) + 150 * (n : ℤ) - 180 := by ring
      rw [hp]
      have hq : 4 * (n : ℤ) ^ 2 - 29 * (n : ℤ) + 9 ≥ 237 := by nlinarith
      nlinarith
    have hm1 : 100 * (n : ℤ) ^ 4 ≤ (n : ℤ) ^ 4 * (4 * (n : ℤ) ^ 4 - 29 * (n : ℤ) ^ 3 + 9 * (n : ℤ) ^ 2 + 150 * (n : ℤ) - 180) := by
      nlinarith
    have hm2 : 9 * (n : ℤ) * ((n : ℤ) - 5) ≤ 100 * (n : ℤ) ^ 4 := by nlinarith
    linarith
  · rw [hqZ]; push_cast
    have hdiff :
        (4 * (4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 - 9) * ((n : ℤ) - 3) +
          ((4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 - 9) * ((n : ℤ) - 5) - 18 * (n : ℤ) ^ 4) * ((n : ℤ) - 2)) -
        (12 * ((n : ℤ) + 15) * (n : ℤ) ^ 4 + 4 * (18 * (n : ℤ) ^ 4) +
          2 * (4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 - 9) * (n : ℤ)) =
        (n : ℤ) ^ 4 * (4 * (n : ℤ) ^ 4 - 29 * (n : ℤ) ^ 3 + (n : ℤ) ^ 2 + 168 * (n : ℤ) - 144) -
          (9 * (n : ℤ) ^ 2 - 45 * (n : ℤ) - 18) := by ring
    have hpoly : 4 * (n : ℤ) ^ 4 - 29 * (n : ℤ) ^ 3 + (n : ℤ) ^ 2 + 168 * (n : ℤ) - 144 ≥ 100 := by
      have hp : 4 * (n : ℤ) ^ 4 - 29 * (n : ℤ) ^ 3 + (n : ℤ) ^ 2 + 168 * (n : ℤ) - 144 =
          (n : ℤ) ^ 2 * (4 * (n : ℤ) ^ 2 - 29 * (n : ℤ) + 1) + 168 * (n : ℤ) - 144 := by ring
      rw [hp]
      have hq : 4 * (n : ℤ) ^ 2 - 29 * (n : ℤ) + 1 ≥ 229 := by nlinarith
      nlinarith
    have hm1 : 100 * (n : ℤ) ^ 4 ≤ (n : ℤ) ^ 4 * (4 * (n : ℤ) ^ 4 - 29 * (n : ℤ) ^ 3 + (n : ℤ) ^ 2 + 168 * (n : ℤ) - 144) := by
      nlinarith
    have hm2 : 9 * (n : ℤ) ^ 2 - 45 * (n : ℤ) - 18 ≤ 100 * (n : ℤ) ^ 4 := by nlinarith
    linarith
  · rw [hqZ]; push_cast
    have hdiff :
        (4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 - 9) * ((n : ℤ) * (n : ℤ) - 4 * (n : ℤ) + 1) -
        (2 * (4 * (n : ℤ) ^ 6 - 9 * (n : ℤ) ^ 5 - 36 * (n : ℤ) ^ 4 - 9) * ((n : ℤ) - 2) +
          12 * ((n : ℤ) + 15) * (n : ℤ) ^ 4 + 18 * (n : ℤ) ^ 4 * ((n : ℤ) - 1)) =
        (n : ℤ) ^ 4 * (4 * (n : ℤ) ^ 4 - 33 * (n : ℤ) ^ 3 + 38 * (n : ℤ) ^ 2 + 141 * (n : ℤ) - 342) -
          (9 * (n : ℤ) ^ 2 - 54 * (n : ℤ) + 45) := by ring
    have hpoly : 4 * (n : ℤ) ^ 4 - 33 * (n : ℤ) ^ 3 + 38 * (n : ℤ) ^ 2 + 141 * (n : ℤ) - 342 ≥ 100 := by
      have hp : 4 * (n : ℤ) ^ 4 - 33 * (n : ℤ) ^ 3 + 38 * (n : ℤ) ^ 2 + 141 * (n : ℤ) - 342 =
          (n : ℤ) ^ 2 * (4 * (n : ℤ) ^ 2 - 33 * (n : ℤ) + 38) + 141 * (n : ℤ) - 342 := by ring
      rw [hp]
      have hq : 4 * (n : ℤ) ^ 2 - 33 * (n : ℤ) + 38 ≥ 218 := by nlinarith
      nlinarith
    have hm1 : 100 * (n : ℤ) ^ 4 ≤ (n : ℤ) ^ 4 * (4 * (n : ℤ) ^ 4 - 33 * (n : ℤ) ^ 3 + 38 * (n : ℤ) ^ 2 + 141 * (n : ℤ) - 342) := by
      nlinarith
    have hm2 : 9 * (n : ℤ) ^ 2 - 54 * (n : ℤ) + 45 ≤ 100 * (n : ℤ) ^ 4 := by nlinarith
    linarith

/-- Universal `ConditionsC` for `branch0_mod0` (`n = 3m + 3`, ALL `m ≥ 4`, `R ≥ 2`). -/
theorem conditionsC_branch0_mod0_all {m R : ℕ} (hm : 4 ≤ m) (hR : 2 ≤ R) :
    ConditionsC (3 * m + 3) (2 * R) (4 * R * (m + 6)) ((4 * m * m + 5 * m - 3) * R - 1) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hRZ : (2 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hT_ge : 3 ≤ 4 * m * m + 5 * m := by nlinarith
  have hTR_ge : 1 ≤ (4 * m * m + 5 * m - 3) * R := by
    have : 1 ≤ 4 * m * m + 5 * m - 3 := by omega
    exact Nat.mul_pos this (by omega)
  have hqZ : (((4 * m * m + 5 * m - 3) * R - 1 : ℕ) : ℤ) =
      (4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3) * (R : ℤ) - 1 := by
    push_cast [Nat.cast_sub hTR_ge, Nat.cast_sub hT_ge]; ring
  have hRpos : (0 : ℤ) < (R : ℤ) := by positivity
  have hqpos : 0 < (4 * m * m + 5 * m - 3) * R - 1 := by
    have : 2 ≤ 4 * m * m + 5 * m - 3 := by
      have : 5 ≤ 4 * m * m + 5 * m := by nlinarith
      omega
    have : 4 ≤ (4 * m * m + 5 * m - 3) * R := Nat.mul_le_mul this hR
    omega
  apply conditionsC_of_int (by omega) hqpos
  · rw [hqZ]; push_cast
    have hcoeff : 0 ≤ 36 * (m : ℤ) ^ 3 + 21 * (m : ℤ) ^ 2 - 66 * (m : ℤ) - 12 := by nlinarith
    have hmul : 0 ≤ (R : ℤ) * (36 * (m : ℤ) ^ 3 + 21 * (m : ℤ) ^ 2 - 66 * (m : ℤ) - 12) :=
      mul_nonneg hRpos.le hcoeff
    nlinarith
  · rw [hqZ]; push_cast
    have hcoeff : 0 ≤ 36 * (m : ℤ) ^ 3 + 21 * (m : ℤ) ^ 2 - 74 * (m : ℤ) - 3 := by nlinarith
    have hmul : 0 ≤ (R : ℤ) * (36 * (m : ℤ) ^ 3 + 21 * (m : ℤ) ^ 2 - 74 * (m : ℤ) - 3) :=
      mul_nonneg hRpos.le hcoeff
    nlinarith
  · rw [hqZ]; push_cast
    have hcoeff : 0 ≤ 36 * (m : ℤ) ^ 3 + 9 * (m : ℤ) ^ 2 - 76 * (m : ℤ) - 21 := by nlinarith
    have hmul : 0 ≤ (R : ℤ) * (36 * (m : ℤ) ^ 3 + 9 * (m : ℤ) ^ 2 - 76 * (m : ℤ) - 21) :=
      mul_nonneg hRpos.le hcoeff
    nlinarith

/-- Universal `ConditionsC` for `branch1_mod1` (`n = 3m + 1`, ALL `m ≥ 4`, `d ≥ 11`). -/
theorem conditionsC_branch1_mod1_all {m d : ℕ} (hm : 4 ≤ m) (hd : 11 ≤ d) :
    ConditionsC (3 * m + 1) (2 * d) (2 * (7 * d + 1)) ((4 * m - 3) * d - 1) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdZ : (11 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have h1 : 3 ≤ 4 * m := by omega
  have h2 : 1 ≤ (4 * m - 3) * d := Nat.mul_pos (by omega) (by omega)
  have hqZ : (((4 * m - 3) * d - 1 : ℕ) : ℤ) = (4 * (m : ℤ) - 3) * (d : ℤ) - 1 := by
    push_cast [Nat.cast_sub h2, Nat.cast_sub h1]; ring
  have hqpos : 0 < (4 * m - 3) * d - 1 := by
    have : 11 ≤ (4 * m - 3) * d := by
      have := Nat.mul_le_mul (by omega : 13 ≤ 4 * m - 3) hd
      omega
    omega
  apply conditionsC_of_int (by omega) hqpos
  · rw [hqZ]; push_cast
    have hcoeff : 0 ≤ 36 * (m : ℤ) ^ 2 - 69 * (m : ℤ) + 4 := by nlinarith
    nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ)) hcoeff]
  · rw [hqZ]; push_cast
    have hcoeff : 0 ≤ 36 * (m : ℤ) ^ 2 - 69 * (m : ℤ) - 4 := by nlinarith
    nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ)) hcoeff]
  · rw [hqZ]; push_cast
    have hcoeff : 0 ≤ 36 * (m : ℤ) ^ 2 - 81 * (m : ℤ) + 4 := by nlinarith
    nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ)) hcoeff]

/-- Universal `ConditionsC` for `branch2_mod2` (`n = 3m + 2`, ALL `m ≥ 4`, `r1 ≥ 3m + 1`). -/
theorem conditionsC_branch2_mod2_all {m r1 : ℕ} (hm : 4 ≤ m) (hr1 : 3 * m + 1 ≤ r1) :
    let d := (m + 3) * (r1 - 1) - 1
    ConditionsC (3 * m + 2) (2 * d) (2 * ((2 * m * m + 4) * d + 11 * m + 27))
      (2 * (m * m + m - 1) * d - (m + 3)) := by
  intro d
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hrZ : 3 * (m : ℤ) + 1 ≤ (r1 : ℤ) := by exact_mod_cast hr1
  have hd_ge : 1 ≤ (m + 3) * (r1 - 1) := Nat.mul_pos (by omega) (by omega)
  have hdZ : (d : ℤ) = ((m : ℤ) + 3) * ((r1 : ℤ) - 1) - 1 := by
    change (((m + 3) * (r1 - 1) - 1 : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub hd_ge, Nat.cast_sub (by omega : 1 ≤ r1)]; ring
  have hd_lb : 3 * (m : ℤ) * ((m : ℤ) + 3) - 1 ≤ (d : ℤ) := by nlinarith
  have hd_lb' : (83 : ℤ) ≤ (d : ℤ) := by nlinarith
  have h1 : 1 ≤ m * m + m := by nlinarith
  have h2 : m + 3 ≤ 2 * (m * m + m - 1) * d := by
    have hZ : (m : ℤ) + 3 ≤ 2 * ((m : ℤ) * (m : ℤ) + (m : ℤ) - 1) * (d : ℤ) := by nlinarith
    have : ((m + 3 : ℕ) : ℤ) ≤ ((2 * (m * m + m - 1) * d : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1]; exact hZ
    exact_mod_cast this
  have hqZ : ((2 * (m * m + m - 1) * d - (m + 3) : ℕ) : ℤ) =
      2 * ((m : ℤ) * (m : ℤ) + (m : ℤ) - 1) * (d : ℤ) - ((m : ℤ) + 3) := by
    push_cast [Nat.cast_sub h2, Nat.cast_sub h1]; ring
  have hqpos : 0 < 2 * (m * m + m - 1) * d - (m + 3) := by
    have : (0 : ℤ) < 2 * ((m : ℤ) * (m : ℤ) + (m : ℤ) - 1) * (d : ℤ) - ((m : ℤ) + 3) := by nlinarith
    rw [← hqZ] at this; exact_mod_cast this
  apply conditionsC_of_int (by omega) hqpos
  · rw [hqZ]; push_cast
    have hdiff :
        (2 * ((m : ℤ) ^ 2 + (m : ℤ) - 1) * (d : ℤ) - ((m : ℤ) + 3)) * (3 * (m : ℤ) + 2) * (3 * (m : ℤ) - 3) -
        (2 * ((2 * (m : ℤ) ^ 2 + 4) * (d : ℤ) + 11 * (m : ℤ) + 27) + 2 * (d : ℤ) * (3 * (m : ℤ) + 2)) =
        (d : ℤ) * (18 * (m : ℤ) ^ 4 + 12 * (m : ℤ) ^ 3 - 40 * (m : ℤ) ^ 2 - 12 * (m : ℤ)) -
          (9 * (m : ℤ) ^ 3 + 24 * (m : ℤ) ^ 2 + 7 * (m : ℤ) + 36) := by ring
    have hc : 18 * (m : ℤ) ^ 4 + 12 * (m : ℤ) ^ 3 - 40 * (m : ℤ) ^ 2 - 12 * (m : ℤ) ≥ 100 * (m : ℤ) ^ 2 := by
      have hp : 18 * (m : ℤ) ^ 4 + 12 * (m : ℤ) ^ 3 - 140 * (m : ℤ) ^ 2 - 12 * (m : ℤ) =
          (m : ℤ) * ((m : ℤ) * (18 * (m : ℤ) ^ 2 + 12 * (m : ℤ) - 140) - 12) := by ring
      have hq : 18 * (m : ℤ) ^ 2 + 12 * (m : ℤ) - 140 ≥ 196 := by nlinarith
      nlinarith
    have hlin : (d : ℤ) * (100 * (m : ℤ) ^ 2) ≥ 9 * (m : ℤ) ^ 3 + 24 * (m : ℤ) ^ 2 + 7 * (m : ℤ) + 36 := by
      nlinarith
    have hmul : (d : ℤ) * (100 * (m : ℤ) ^ 2) ≤ (d : ℤ) * (18 * (m : ℤ) ^ 4 + 12 * (m : ℤ) ^ 3 - 40 * (m : ℤ) ^ 2 - 12 * (m : ℤ)) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    linarith
  · rw [hqZ]; push_cast
    have hdiff :
        (4 * (2 * ((m : ℤ) ^ 2 + (m : ℤ) - 1) * (d : ℤ) - ((m : ℤ) + 3)) * (3 * (m : ℤ) - 1) +
          ((2 * ((m : ℤ) ^ 2 + (m : ℤ) - 1) * (d : ℤ) - ((m : ℤ) + 3)) * (3 * (m : ℤ) - 3) - 2 * (d : ℤ)) * (3 * (m : ℤ))) -
        (2 * ((2 * (m : ℤ) ^ 2 + 4) * (d : ℤ) + 11 * (m : ℤ) + 27) + 4 * (2 * (d : ℤ)) +
          2 * (2 * ((m : ℤ) ^ 2 + (m : ℤ) - 1) * (d : ℤ) - ((m : ℤ) + 3)) * (3 * (m : ℤ) + 2)) =
        (d : ℤ) * (18 * (m : ℤ) ^ 4 + 12 * (m : ℤ) ^ 3 - 44 * (m : ℤ) ^ 2 - 16 * (m : ℤ)) -
          (9 * (m : ℤ) ^ 3 + 24 * (m : ℤ) ^ 2 + 5 * (m : ℤ) + 30) := by ring
    have hc : 18 * (m : ℤ) ^ 4 + 12 * (m : ℤ) ^ 3 - 44 * (m : ℤ) ^ 2 - 16 * (m : ℤ) ≥ 100 * (m : ℤ) ^ 2 := by
      have hp : 18 * (m : ℤ) ^ 4 + 12 * (m : ℤ) ^ 3 - 144 * (m : ℤ) ^ 2 - 16 * (m : ℤ) =
          (m : ℤ) * ((m : ℤ) * (18 * (m : ℤ) ^ 2 + 12 * (m : ℤ) - 144) - 16) := by ring
      have hq : 18 * (m : ℤ) ^ 2 + 12 * (m : ℤ) - 144 ≥ 192 := by nlinarith
      nlinarith
    have hlin : (d : ℤ) * (100 * (m : ℤ) ^ 2) ≥ 9 * (m : ℤ) ^ 3 + 24 * (m : ℤ) ^ 2 + 5 * (m : ℤ) + 30 := by
      nlinarith
    have hmul : (d : ℤ) * (100 * (m : ℤ) ^ 2) ≤ (d : ℤ) * (18 * (m : ℤ) ^ 4 + 12 * (m : ℤ) ^ 3 - 44 * (m : ℤ) ^ 2 - 16 * (m : ℤ)) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    linarith
  · rw [hqZ]; push_cast
    have hdiff :
        (2 * ((m : ℤ) ^ 2 + (m : ℤ) - 1) * (d : ℤ) - ((m : ℤ) + 3)) * ((3 * (m : ℤ) + 2) * (3 * (m : ℤ) + 2) - 4 * (3 * (m : ℤ) + 2) + 1) -
        (2 * (2 * ((m : ℤ) ^ 2 + (m : ℤ) - 1) * (d : ℤ) - ((m : ℤ) + 3)) * (3 * (m : ℤ)) +
          2 * ((2 * (m : ℤ) ^ 2 + 4) * (d : ℤ) + 11 * (m : ℤ) + 27) + 2 * (d : ℤ) * (3 * (m : ℤ) + 1)) =
        (d : ℤ) * (18 * (m : ℤ) ^ 4 + 6 * (m : ℤ) ^ 3 - 40 * (m : ℤ) ^ 2 - 4) -
          (9 * (m : ℤ) ^ 3 + 21 * (m : ℤ) ^ 2 + (m : ℤ) + 45) := by ring
    have hc : 18 * (m : ℤ) ^ 4 + 6 * (m : ℤ) ^ 3 - 40 * (m : ℤ) ^ 2 - 4 ≥ 100 * (m : ℤ) ^ 2 := by
      have hp : 18 * (m : ℤ) ^ 4 + 6 * (m : ℤ) ^ 3 - 140 * (m : ℤ) ^ 2 - 4 =
          (m : ℤ) ^ 2 * (18 * (m : ℤ) ^ 2 + 6 * (m : ℤ) - 140) - 4 := by ring
      have hq : 18 * (m : ℤ) ^ 2 + 6 * (m : ℤ) - 140 ≥ 172 := by nlinarith
      nlinarith
    have hlin : (d : ℤ) * (100 * (m : ℤ) ^ 2) ≥ 9 * (m : ℤ) ^ 3 + 21 * (m : ℤ) ^ 2 + (m : ℤ) + 45 := by
      nlinarith
    have hmul : (d : ℤ) * (100 * (m : ℤ) ^ 2) ≤ (d : ℤ) * (18 * (m : ℤ) ^ 4 + 6 * (m : ℤ) ^ 3 - 40 * (m : ℤ) ^ 2 - 4) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    linarith

/-- Universal `ConditionsC` for `branch2_plus_m1mod6` (`R12-A`, `n = 18q + 23`, ALL `q ≥ 1`). -/
theorem conditionsC_branch2_plus_m1mod6_all {q : ℕ} (hq : 1 ≤ q) :
    let m := 6 * q + 1
    let r1 := (4 * q + 1) * (14 * q + 3)
    let k := 28 * q * q + 27 * q + 3
    let d := 2 * r1 + 2 * k - 1
    ConditionsC (18 * q + 23) (2 * d) (4 * ((m * m + 1) * d + 4 * r1 + 8))
      (2 * (m * m + m - 1) * d - 4) := by
  intro m r1 k d
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hmZ : (m : ℤ) = 6 * (q : ℤ) + 1 := by push_cast [m]; rfl
  have hr1Z : (r1 : ℤ) = 56 * (q : ℤ) ^ 2 + 26 * (q : ℤ) + 3 := by push_cast [r1]; ring
  have hkZ : (k : ℤ) = 28 * (q : ℤ) ^ 2 + 27 * (q : ℤ) + 3 := by push_cast [k]; ring
  have hd_ge : 1 ≤ 2 * r1 + 2 * k := by omega
  have hdZ : (d : ℤ) = 168 * (q : ℤ) ^ 2 + 106 * (q : ℤ) + 11 := by
    change ((2 * r1 + 2 * k - 1 : ℕ) : ℤ) = _
    rw [Nat.cast_sub hd_ge]; push_cast; linarith
  have h1 : 1 ≤ m * m + m := by nlinarith
  have h2 : 4 ≤ 2 * (m * m + m - 1) * d := by
    have hZ : (4 : ℤ) ≤ 2 * ((m : ℤ) * (m : ℤ) + (m : ℤ) - 1) * (d : ℤ) := by nlinarith
    have : ((4 : ℕ) : ℤ) ≤ ((2 * (m * m + m - 1) * d : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1]; exact hZ
    exact_mod_cast this
  have hqcZ : ((2 * (m * m + m - 1) * d - 4 : ℕ) : ℤ) =
      2 * ((m : ℤ) * (m : ℤ) + (m : ℤ) - 1) * (d : ℤ) - 4 := by
    push_cast [Nat.cast_sub h2, Nat.cast_sub h1]; ring
  have hq_pos : 0 < 2 * (m * m + m - 1) * d - 4 := by
    have : (0 : ℤ) < 2 * ((m : ℤ) * (m : ℤ) + (m : ℤ) - 1) * (d : ℤ) - 4 := by nlinarith
    rw [← hqcZ] at this
    exact_mod_cast this
  apply conditionsC_of_int (by omega) hq_pos
  · rw [hqcZ]; push_cast
    rw [hmZ, hr1Z, hdZ]
    have hq_sub : (q : ℤ) - 1 ≥ 0 := by linarith
    have : 0 ≤ (q : ℤ) ^ 4 * 1000000 := by positivity
    nlinarith [sq_nonneg ((q : ℤ) - 1), mul_nonneg hq_sub (sq_nonneg ((q : ℤ) - 1)),
      mul_nonneg (sq_nonneg (q : ℤ)) (sq_nonneg ((q : ℤ) - 1)),
      mul_nonneg (mul_nonneg (sq_nonneg (q : ℤ)) (sq_nonneg (q : ℤ))) (sq_nonneg ((q : ℤ) - 1))]
  · rw [hqcZ]; push_cast
    rw [hmZ, hr1Z, hdZ]
    have hq_sub : (q : ℤ) - 1 ≥ 0 := by linarith
    nlinarith [sq_nonneg ((q : ℤ) - 1), mul_nonneg hq_sub (sq_nonneg ((q : ℤ) - 1)),
      mul_nonneg (sq_nonneg (q : ℤ)) (sq_nonneg ((q : ℤ) - 1)),
      mul_nonneg (mul_nonneg (sq_nonneg (q : ℤ)) (sq_nonneg (q : ℤ))) (sq_nonneg ((q : ℤ) - 1))]
  · rw [hqcZ]; push_cast
    rw [hmZ, hr1Z, hdZ]
    have hq_sub : (q : ℤ) - 1 ≥ 0 := by linarith
    nlinarith [sq_nonneg ((q : ℤ) - 1), mul_nonneg hq_sub (sq_nonneg ((q : ℤ) - 1)),
      mul_nonneg (sq_nonneg (q : ℤ)) (sq_nonneg ((q : ℤ) - 1)),
      mul_nonneg (mul_nonneg (sq_nonneg (q : ℤ)) (sq_nonneg (q : ℤ))) (sq_nonneg ((q : ℤ) - 1))]

/-! ## 5. `SandwichedHStatement` → `Almanac.IsSuperpermutation` Bridges -/

/-- Exact rational inequality `expr_branch1_c6_13_vs_halfar.eval (3m+1) ≤ boundC (3m+1) 2 16 (4m-3)`. -/
theorem expr_branch1_c6_13_le_boundC {m : ℕ} (hm : 4 ≤ m) :
    expr_branch1_c6_13_vs_halfar.eval (3 * m + 1) ≤ (boundC (3 * m + 1) 2 16 (4 * m - 3) : ℚ) := by
  have hcond := conditionsC_branch1_c6_13 hm
  have hb := boundC_ge_rat (by omega : 5 ≤ 3 * m + 1) hcond
  rw [expr_branch1_c6_13_eval_eq (by omega)]
  have hq : ((4 * m - 3 : ℕ) : ℚ) = 4 * (m : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * m)]; push_cast; rfl
  have hnum_eq :
      (4 * ((3 * m + 1 : ℕ) : ℚ) - 13) * (2 * ((3 * m + 1 - 2).factorial : ℚ) - 2 * (((3 * m + 1 : ℕ) : ℚ) - 2)) - 48 =
      3 * ((2 : ℚ) * ((4 * m - 3 : ℕ) : ℚ) * ((3 * m + 1 - 2).factorial : ℚ) -
        ((2 : ℚ) * ((4 * m - 3 : ℕ) : ℚ) * (((3 * m + 1 : ℕ) : ℚ) - 2) + 16)) := by
    rw [hq]; push_cast; ring
  have hden_eq :
      (4 * ((3 * m + 1 : ℕ) : ℚ) - 13) * (((3 * m + 1 : ℕ) : ℚ) * ((3 * m + 1 : ℕ) : ℚ) - 4 * ((3 * m + 1 : ℕ) : ℚ) + 1) -
        6 * (((3 * m + 1 : ℕ) : ℚ) - 1) =
      3 * (((4 * m - 3 : ℕ) : ℚ) * (((3 * m + 1 : ℕ) : ℚ) * ((3 * m + 1 : ℕ) : ℚ) - 4 * ((3 * m + 1 : ℕ) : ℚ) + 1) -
        (2 : ℚ) * (((3 * m + 1 : ℕ) : ℚ) - 1)) := by
    rw [hq]; push_cast; ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (by norm_num : (3 : ℚ) ≠ 0)]
  push_cast at hb ⊢
  exact hb

/-- Bridge from `SandwichedHStatement` to `Almanac.IsSuperpermutation` for `branch1_c6_13_vs_halfar`. -/
theorem branch1_c6_13_from_sandwichedH {m : ℕ} (hm : 5 ≤ m)
    (hH : SandwichedHStatement (3 * m + 1) 2 16 (4 * m - 3)) :
    ∀ w : Almanac.Word (3 * m + 1), Almanac.IsSuperpermutation (3 * m + 1) w →
      expr_branch1_c6_13_vs_halfar.eval (3 * m + 1) ≤ (w.length : ℚ) := by
  intro w hw
  have h1 := expr_branch1_c6_13_le_boundC (by omega : 4 ≤ m)
  have h2 : (boundC (3 * m + 1) 2 16 (4 * m - 3) : ℚ) ≤ (w.length : ℚ) := by
    exact_mod_cast almanac_length_ge_boundC_sandwiched (by omega)
      (conditionsC_branch1_c6_13 (by omega)) hH w hw
  exact h1.trans h2

/-- Bridge from `SandwichedHStatement` to `Almanac.IsSuperpermutation` for `uniform_all_n_ge_15`. -/
theorem uniform_all_n_ge_15_from_sandwichedH {n : ℕ} (hn : 15 ≤ n)
    (hH : SandwichedHStatement n 18 (4 * (n * n + 45)) (4 * n * n - 9 * n - 9)) :
    ∀ w : Almanac.Word n, Almanac.IsSuperpermutation n w →
      expr_uniform_all_n_ge_15.eval n ≤ (w.length : ℚ) := by
  intro w hw
  have hcond := conditionsC_uniform_ge_15 (by omega : 14 ≤ n)
  have hb := boundC_ge_rat (by omega : 5 ≤ n) hcond
  have h1 : expr_uniform_all_n_ge_15.eval n ≤ (boundC n 18 (4 * (n * n + 45)) (4 * n * n - 9 * n - 9) : ℚ) := by
    rw [expr_uniform_eval_eq (by omega)]
    have hnZ : (15 : ℕ) ≤ n := hn
    have hsub1 : 9 * n ≤ 4 * n * n := Nat.mul_le_mul_right n (by omega)
    have hsub2 : 9 ≤ 4 * n * n - 9 * n := by
      have : (9 : ℤ) ≤ 4 * (n : ℤ) * (n : ℤ) - 9 * (n : ℤ) := by
        have hnQ : (15 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        nlinarith
      have : ((9 : ℕ) : ℤ) ≤ ((4 * n * n - 9 * n : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hsub1]; exact this
      exact_mod_cast this
    have hqcast : ((4 * n * n - 9 * n - 9 : ℕ) : ℚ) = 4 * (n : ℚ) * (n : ℚ) - 9 * (n : ℚ) - 9 := by
      push_cast [Nat.cast_sub hsub2, Nat.cast_sub hsub1]; ring
    rw [hqcast] at hb
    push_cast at hb
    have hnum_eq :
        ((4 * (n : ℚ) * (n : ℚ) - 9 * (n : ℚ) - 9) * (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) -
          4 * ((n : ℚ) * (n : ℚ) + 45)) =
        2 * (4 * (n : ℚ) * (n : ℚ) - 9 * (n : ℚ) - 9) * ((n - 2).factorial : ℚ) -
          (2 * (4 * (n : ℚ) * (n : ℚ) - 9 * (n : ℚ) - 9) * ((n : ℚ) - 2) + 4 * ((n : ℚ) * (n : ℚ) + 45)) := by ring
    rw [hnum_eq]
    convert hb using 3
  have h2 : (boundC n 18 (4 * (n * n + 45)) (4 * n * n - 9 * n - 9) : ℚ) ≤ (w.length : ℚ) := by
    exact_mod_cast almanac_length_ge_boundC_sandwiched (by omega) hcond hH w hw
  exact h1.trans h2

/-- Bridge from `SandwichedHStatement` to `Almanac.IsSuperpermutation` for `branch0_smooth_mod3_0`. -/
theorem branch0_smooth_from_sandwichedH {m : ℕ} (hm : 5 ≤ m)
    (hH : SandwichedHStatement (3 * m) (18 * (3 * m) ^ 4) (12 * (3 * m + 15) * (3 * m) ^ 4)
      (4 * (3 * m) ^ 6 - 9 * (3 * m) ^ 5 - 36 * (3 * m) ^ 4 - 9)) :
    ∀ w : Almanac.Word (3 * m), Almanac.IsSuperpermutation (3 * m) w →
      expr_branch0_smooth_mod3_0.eval (3 * m) ≤ (w.length : ℚ) := by
  intro w hw
  have hcond := conditionsC_branch0_smooth (by omega : 4 ≤ m)
  have hb := boundC_ge_rat (by omega : 5 ≤ 3 * m) hcond
  have hn : 15 ≤ 3 * m := by omega
  have hsub1 : 9 * (3 * m) ^ 5 ≤ 4 * (3 * m) ^ 6 := by
    have : (9 : ℤ) * ((3 * m : ℕ) : ℤ) ^ 5 ≤ 4 * ((3 * m : ℕ) : ℤ) ^ 6 := by
      have : (15 : ℤ) ≤ ((3 * m : ℕ) : ℤ) := by exact_mod_cast hn
      nlinarith [pow_pos (by linarith : (0 : ℤ) < ((3 * m : ℕ) : ℤ)) 5]
    exact_mod_cast this
  have hsub2 : 36 * (3 * m) ^ 4 ≤ 4 * (3 * m) ^ 6 - 9 * (3 * m) ^ 5 := by
    have : (36 : ℤ) * ((3 * m : ℕ) : ℤ) ^ 4 ≤ 4 * ((3 * m : ℕ) : ℤ) ^ 6 - 9 * ((3 * m : ℕ) : ℤ) ^ 5 := by
      have hnZ : (15 : ℤ) ≤ ((3 * m : ℕ) : ℤ) := by exact_mod_cast hn
      have hp : 0 ≤ ((3 * m : ℕ) : ℤ) ^ 4 * (4 * ((3 * m : ℕ) : ℤ) ^ 2 - 9 * ((3 * m : ℕ) : ℤ) - 36) :=
        mul_nonneg (by positivity) (by nlinarith)
      linarith
    have : ((36 * (3 * m) ^ 4 : ℕ) : ℤ) ≤ ((4 * (3 * m) ^ 6 - 9 * (3 * m) ^ 5 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hsub1]; exact this
    exact_mod_cast this
  have hsub3 : 9 ≤ 4 * (3 * m) ^ 6 - 9 * (3 * m) ^ 5 - 36 * (3 * m) ^ 4 := by
    have : (9 : ℤ) ≤ 4 * ((3 * m : ℕ) : ℤ) ^ 6 - 9 * ((3 * m : ℕ) : ℤ) ^ 5 - 36 * ((3 * m : ℕ) : ℤ) ^ 4 := by
      have hnZ : (15 : ℤ) ≤ ((3 * m : ℕ) : ℤ) := by exact_mod_cast hn
      have hp : (1 : ℤ) ≤ 4 * ((3 * m : ℕ) : ℤ) ^ 2 - 9 * ((3 * m : ℕ) : ℤ) - 36 := by nlinarith
      have h4 : (9 : ℤ) ≤ ((3 * m : ℕ) : ℤ) ^ 4 := by nlinarith
      nlinarith
    have : ((9 : ℕ) : ℤ) ≤ ((4 * (3 * m) ^ 6 - 9 * (3 * m) ^ 5 - 36 * (3 * m) ^ 4 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hsub2, Nat.cast_sub hsub1]; exact this
    exact_mod_cast this
  have hqcast :
      ((4 * (3 * m) ^ 6 - 9 * (3 * m) ^ 5 - 36 * (3 * m) ^ 4 - 9 : ℕ) : ℚ) =
        4 * ((3 * m : ℕ) : ℚ) ^ 6 - 9 * ((3 * m : ℕ) : ℚ) ^ 5 - 36 * ((3 * m : ℕ) : ℚ) ^ 4 - 9 := by
    push_cast [Nat.cast_sub hsub3, Nat.cast_sub hsub2, Nat.cast_sub hsub1]; ring
  have h1 : expr_branch0_smooth_mod3_0.eval (3 * m) ≤
      (boundC (3 * m) (18 * (3 * m) ^ 4) (12 * (3 * m + 15) * (3 * m) ^ 4)
        (4 * (3 * m) ^ 6 - 9 * (3 * m) ^ 5 - 36 * (3 * m) ^ 4 - 9) : ℚ) := by
    rw [expr_branch0_smooth_eval_eq (by omega)]
    rw [hqcast] at hb
    push_cast at hb
    have hnum_eq :
        (4 * ((3 * m : ℕ) : ℚ) ^ 6 - 9 * ((3 * m : ℕ) : ℚ) ^ 5 - 36 * ((3 * m : ℕ) : ℚ) ^ 4 - 9) *
          (2 * ((3 * m - 2).factorial : ℚ) - 2 * (((3 * m : ℕ) : ℚ) - 2)) -
          12 * (((3 * m : ℕ) : ℚ) + 15) * ((3 * m : ℕ) : ℚ) ^ 4 =
        2 * (4 * ((3 * m : ℕ) : ℚ) ^ 6 - 9 * ((3 * m : ℕ) : ℚ) ^ 5 - 36 * ((3 * m : ℕ) : ℚ) ^ 4 - 9) *
          ((3 * m - 2).factorial : ℚ) -
        (2 * (4 * ((3 * m : ℕ) : ℚ) ^ 6 - 9 * ((3 * m : ℕ) : ℚ) ^ 5 - 36 * ((3 * m : ℕ) : ℚ) ^ 4 - 9) *
          (((3 * m : ℕ) : ℚ) - 2) + 12 * (((3 * m : ℕ) : ℚ) + 15) * ((3 * m : ℕ) : ℚ) ^ 4) := by ring
    push_cast at hnum_eq ⊢
    rw [hnum_eq]
    exact hb
  have h2 : (boundC (3 * m) (18 * (3 * m) ^ 4) (12 * (3 * m + 15) * (3 * m) ^ 4)
      (4 * (3 * m) ^ 6 - 9 * (3 * m) ^ 5 - 36 * (3 * m) ^ 4 - 9) : ℚ) ≤ (w.length : ℚ) := by
    exact_mod_cast almanac_length_ge_boundC_sandwiched (by omega) hcond hH w hw
  exact h1.trans h2

/-! ## 6. Universal Strict Dominance Over Halfar `#9` & Exact `c_6 = 13 > 10` Gain -/

private theorem rat_sub_gt_zero_of_cross {A D cn bn q : ℚ}
    (hD : 0 < D) (hden : 0 < q * D - cn) (hA : 0 ≤ A)
    (hcross : bn * D < cn * A) :
    A / D < (q * A - bn) / (q * D - cn) := by
  have h : 0 < (q * A - bn) * D - A * (q * D - cn) := by linarith
  have hdiv : 0 < (q * A - bn) / (q * D - cn) - A / D := by
    rw [div_sub_div _ _ (ne_of_gt hden) (ne_of_gt hD)]
    exact div_pos (by linarith) (mul_pos hden hD)
  linarith

private theorem fact_nm2_ge_pow4 {n : ℕ} (hn : 7 ≤ n) :
    (n - 2).factorial ≥ (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
  have h1 : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
    have := Nat.mul_factorial_pred (n := n - 2) (by omega)
    rw [show n - 2 - 1 = n - 3 by omega] at this; exact this.symm
  have h2 : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
    have := Nat.mul_factorial_pred (n := n - 3) (by omega)
    rw [show n - 3 - 1 = n - 4 by omega] at this; exact this.symm
  have h3 : (n - 4).factorial = (n - 4) * (n - 5).factorial := by
    have := Nat.mul_factorial_pred (n := n - 4) (by omega)
    rw [show n - 4 - 1 = n - 5 by omega] at this; exact this.symm
  have h4 : n - 5 ≤ (n - 5).factorial := Nat.self_le_factorial _
  rw [h1, h2, h3]
  have hm := Nat.mul_le_mul_left ((n - 2) * (n - 3) * (n - 4)) h4
  calc (n - 2) * (n - 3) * (n - 4) * (n - 5)
      ≤ (n - 2) * (n - 3) * (n - 4) * (n - 5).factorial := hm
    _ = (n - 2) * ((n - 3) * ((n - 4) * (n - 5).factorial)) := by ring

/-- **Universal strict dominance**: `expr_branch1_c6_13_vs_halfar` strictly beats Halfar `#9`
for ALL `n ≥ 7` (and in particular on its entire branch `n = 3m + 1`, `m ≥ 5`). -/
theorem branch1_c6_13_gt_halfar_all {n : ℕ} (hn : 7 ≤ n) :
    expr_halfar_B.eval n < expr_branch1_c6_13_vs_halfar.eval n := by
  rw [expr_halfar_B_eval_eq hn, expr_branch1_c6_13_eval_eq (by omega)]
  have hnQ : (7 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hD : (0 : ℚ) < (n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1 := by nlinarith
  have hq : (0 : ℚ) < 4 * (n : ℚ) - 13 := by linarith
  have hden : (0 : ℚ) < (4 * (n : ℚ) - 13) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 6 * ((n : ℚ) - 1) := by
    nlinarith
  have hfac_ge : (((n - 2) * (n - 3) * (n - 4) * (n - 5) : ℕ) : ℚ) ≤ ((n - 2).factorial : ℚ) := by
    exact_mod_cast fact_nm2_ge_pow4 hn
  push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 5 ≤ n)] at hfac_ge
  have hA : (0 : ℚ) ≤ 2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2) := by
    have : 2 * ((n : ℚ) - 2) ≤ 2 * ((n - 2).factorial : ℚ) := by
      have hself : (n : ℚ) - 2 ≤ ((n - 2).factorial : ℚ) := by
        have := Nat.self_le_factorial (n - 2)
        have hZ : ((n - 2 : ℕ) : ℚ) ≤ ((n - 2).factorial : ℚ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega : 2 ≤ n)] at hZ; push_cast at hZ; exact hZ
      linarith
    linarith
  have hcross :
      (48 : ℚ) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) <
        (6 * ((n : ℚ) - 1)) * (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) := by
    have hpoly : 48 * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) <
        6 * ((n : ℚ) - 1) * (2 * (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5)) - 2 * ((n : ℚ) - 2)) := by
      nlinarith [sq_nonneg ((n : ℚ) - 7), mul_nonneg (by linarith : (0 : ℚ) ≤ (n : ℚ) - 7) (sq_nonneg ((n : ℚ) - 7))]
    have hm := mul_le_mul_of_nonneg_left (by linarith : 2 * (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5)) - 2 * ((n : ℚ) - 2) ≤ 2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) (by linarith : (0 : ℚ) ≤ 6 * ((n : ℚ) - 1))
    linarith
  have hmain := rat_sub_gt_zero_of_cross hD hden hA hcross
  have hrew : (2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2))) =
      2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2) := by ring
  rw [hrew]
  linarith

/-- **Universal strict dominance**: `expr_uniform_all_n_ge_15` strictly beats Halfar `#9`
for ALL `n ≥ 15`. -/
theorem uniform_gt_halfar_all {n : ℕ} (hn : 15 ≤ n) :
    expr_halfar_B.eval n < expr_uniform_all_n_ge_15.eval n := by
  rw [expr_halfar_B_eval_eq (by omega), expr_uniform_eval_eq (by omega)]
  have hnQ : (15 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hD : (0 : ℚ) < (n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1 := by nlinarith
  have hden : (0 : ℚ) <
      (4 * (n : ℚ) * (n : ℚ) - 9 * (n : ℚ) - 9) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) -
        18 * ((n : ℚ) - 1) := by nlinarith
  have hfac_ge : (((n - 2) * (n - 3) * (n - 4) * (n - 5) : ℕ) : ℚ) ≤ ((n - 2).factorial : ℚ) := by
    exact_mod_cast fact_nm2_ge_pow4 (by omega)
  push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 5 ≤ n)] at hfac_ge
  have hA : (0 : ℚ) ≤ 2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2) := by nlinarith
  have hcross :
      (4 * ((n : ℚ) * (n : ℚ) + 45)) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) <
        (18 * ((n : ℚ) - 1)) * (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) := by
    have hpoly :
        (4 * ((n : ℚ) * (n : ℚ) + 45)) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) <
          (18 * ((n : ℚ) - 1)) * (2 * (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5)) - 2 * ((n : ℚ) - 2)) := by
      have hd : (n : ℚ) - 15 ≥ 0 := by linarith
      nlinarith [sq_nonneg ((n : ℚ) - 15), mul_nonneg hd (sq_nonneg ((n : ℚ) - 15)),
        mul_nonneg (sq_nonneg ((n : ℚ) - 15)) (sq_nonneg ((n : ℚ) - 15)),
        mul_nonneg (sq_nonneg (n : ℚ)) (sq_nonneg ((n : ℚ) - 15))]
    have hm := mul_le_mul_of_nonneg_left (by linarith : 2 * (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5)) - 2 * ((n : ℚ) - 2) ≤ 2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) (by linarith : (0 : ℚ) ≤ 18 * ((n : ℚ) - 1))
    linarith
  have hmain := rat_sub_gt_zero_of_cross hD hden hA hcross
  have hrew : (2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2))) =
      2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2) := by ring
  rw [hrew]
  linarith

/-- **Universal strict dominance**: `expr_branch0_smooth_mod3_0` strictly beats Halfar `#9`
for ALL `n ≥ 15`. -/
theorem branch0_smooth_gt_halfar_all {n : ℕ} (hn : 15 ≤ n) :
    expr_halfar_B.eval n < expr_branch0_smooth_mod3_0.eval n := by
  rw [expr_halfar_B_eval_eq (by omega), expr_branch0_smooth_eval_eq (by omega)]
  have hnQ : (15 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hD : (0 : ℚ) < (n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1 := by nlinarith
  have hq : (0 : ℚ) < 4 * (n : ℚ) ^ 6 - 9 * (n : ℚ) ^ 5 - 36 * (n : ℚ) ^ 4 - 9 := by
    have : (0 : ℚ) < (n : ℚ) ^ 4 * (4 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 36) - 9 := by
      have hp : 4 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 36 ≥ 729 := by nlinarith
      nlinarith [pow_pos (by linarith : (0 : ℚ) < (n : ℚ)) 4]
    linarith
  have hden : (0 : ℚ) <
      (4 * (n : ℚ) ^ 6 - 9 * (n : ℚ) ^ 5 - 36 * (n : ℚ) ^ 4 - 9) *
        ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 18 * (n : ℚ) ^ 4 * ((n : ℚ) - 1) := by
    have hp : 4 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 36 ≥ 729 := by nlinarith
    have hD2 : (n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1 ≥ 166 := by nlinarith
    have hq_lb : 4 * (n : ℚ) ^ 6 - 9 * (n : ℚ) ^ 5 - 36 * (n : ℚ) ^ 4 - 9 ≥ 700 * (n : ℚ) ^ 4 := by
      nlinarith [pow_pos (by linarith : (0 : ℚ) < (n : ℚ)) 4]
    nlinarith [pow_pos (by linarith : (0 : ℚ) < (n : ℚ)) 4]
  have hfac_ge : (((n - 2) * (n - 3) * (n - 4) * (n - 5) : ℕ) : ℚ) ≤ ((n - 2).factorial : ℚ) := by
    exact_mod_cast fact_nm2_ge_pow4 (by omega)
  push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 5 ≤ n)] at hfac_ge
  have hA : (0 : ℚ) ≤ 2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2) := by
    have hself : (n : ℚ) - 2 ≤ ((n - 2).factorial : ℚ) := by
      have := Nat.self_le_factorial (n - 2)
      have hZ : ((n - 2 : ℕ) : ℚ) ≤ ((n - 2).factorial : ℚ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 2 ≤ n)] at hZ; push_cast at hZ; exact hZ
    linarith
  have hcross :
      (12 * ((n : ℚ) + 15) * (n : ℚ) ^ 4) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) <
        (18 * (n : ℚ) ^ 4 * ((n : ℚ) - 1)) * (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)) := by
    have hn4_pos : (0 : ℚ) < (n : ℚ) ^ 4 := by positivity
    have hbase :
        12 * ((n : ℚ) + 15) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) <
          18 * ((n : ℚ) - 1) * (2 * (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5)) - 2 * ((n : ℚ) - 2)) := by
      have hd : (n : ℚ) - 15 ≥ 0 := by linarith
      nlinarith [sq_nonneg ((n : ℚ) - 15), mul_nonneg hd (sq_nonneg ((n : ℚ) - 15)),
        mul_nonneg (sq_nonneg ((n : ℚ) - 15)) (sq_nonneg ((n : ℚ) - 15)),
        mul_nonneg (sq_nonneg (n : ℚ)) (sq_nonneg ((n : ℚ) - 15))]
    have hm1 := mul_lt_mul_of_pos_left hbase hn4_pos
    have hm2 := mul_le_mul_of_nonneg_left
      (by linarith : 2 * (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5)) - 2 * ((n : ℚ) - 2) ≤
        2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 18) hn4_pos.le) (by linarith : (0 : ℚ) ≤ (n : ℚ) - 1))
    linarith
  have hmain := rat_sub_gt_zero_of_cross hD hden hA hcross
  have hrew : (2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2))) =
      2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2) := by ring
  rw [hrew]
  linarith

/-- Helper: `(n - 2)! = (n - 2)(n - 3)(n - 4)(n - 5)(n - 6)!` in `ℚ` for `n ≥ 6`. -/
private theorem fact_nm2_eq_quartic_mul_nm6 {n : ℕ} (hn : 6 ≤ n) :
    ((n - 2).factorial : ℚ) =
      ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n - 6).factorial : ℚ) := by
  have h1 : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
    have := Nat.mul_factorial_pred (n := n - 2) (by omega)
    rw [show n - 2 - 1 = n - 3 by omega] at this; exact this.symm
  have h2 : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
    have := Nat.mul_factorial_pred (n := n - 3) (by omega)
    rw [show n - 3 - 1 = n - 4 by omega] at this; exact this.symm
  have h3 : (n - 4).factorial = (n - 4) * (n - 5).factorial := by
    have := Nat.mul_factorial_pred (n := n - 4) (by omega)
    rw [show n - 4 - 1 = n - 5 by omega] at this; exact this.symm
  have h4 : (n - 5).factorial = (n - 5) * (n - 6).factorial := by
    have := Nat.mul_factorial_pred (n := n - 5) (by omega)
    rw [show n - 5 - 1 = n - 6 by omega] at this; exact this.symm
  rw [h1, h2, h3, h4]
  push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 5 ≤ n)]
  ring

/-- **Asymptotic Order-Gain Theorem (`c_6 = 13 > 10`)**:
For every `ε > 0`, for all sufficiently large `n`, `expr_branch1_c6_13_vs_halfar` exceeds
Halfar `#9` (`expr_halfar_B`) by at least `(3 - ε) * (n - 6)!`. -/
theorem branch1_c6_13_gain_over_halfar :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (3 - ε) * ((n - 6).factorial : ℚ) ≤
        expr_branch1_c6_13_vs_halfar.eval n - expr_halfar_B.eval n := by
  intro ε hε
  have hnum_pos : (1 : ℤ) ≤ ε.num := by
    have hp : (0 : ℤ) < ε.num := Rat.num_pos.mpr hε
    omega
  have hε_den : ε * (ε.den : ℚ) = (ε.num : ℚ) := Rat.mul_den_eq_num ε
  refine ⟨max 100 (400 * ε.den), ?_⟩
  intro n hn
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hnM : 400 * ε.den ≤ n := (le_max_right _ _).trans hn
  have hnQ : (100 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn100
  have hεn : (400 : ℚ) ≤ ε * (n : ℚ) := by
    have h1 : (1 : ℚ) ≤ (ε.num : ℚ) := by exact_mod_cast hnum_pos
    have h2 : (400 : ℚ) ≤ ε * ((400 * ε.den : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    have h3 : ((400 * ε.den : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnM
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hε.le)
  rw [expr_branch1_c6_13_eval_eq (by omega), expr_halfar_B_eval_eq (by omega)]
  set D : ℚ := (n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1
  set q : ℚ := 4 * (n : ℚ) - 13
  set A : ℚ := 2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 2)
  set F : ℚ := ((n - 6).factorial : ℚ)
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hden_pos : 0 < q * D - 6 * ((n : ℚ) - 1) := by dsimp [q, D]; nlinarith
  have hprod_pos : 0 < (q * D - 6 * ((n : ℚ) - 1)) * D := mul_pos hden_pos hD_pos
  have hdiff_eq :
      ((hpv n : ℚ) + (q * A - 48) / (q * D - 6 * ((n : ℚ) - 1))) -
        ((hpv n : ℚ) + (2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2))) / D) =
      (6 * ((n : ℚ) - 1) * A - 48 * D) / ((q * D - 6 * ((n : ℚ) - 1)) * D) := by
    have hA_eq : 2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2)) = A := by dsimp [A]; ring
    rw [hA_eq]
    have hsub : (q * A - 48) / (q * D - 6 * ((n : ℚ) - 1)) - A / D =
        ((q * A - 48) * D - (q * D - 6 * ((n : ℚ) - 1)) * A) / ((q * D - 6 * ((n : ℚ) - 1)) * D) :=
      div_sub_div _ _ (ne_of_gt hden_pos) (ne_of_gt hD_pos)
    rw [show ((q * A - 48) * D - (q * D - 6 * ((n : ℚ) - 1)) * A) =
      6 * ((n : ℚ) - 1) * A - 48 * D by ring] at hsub
    linarith
  rw [hdiff_eq, le_div_iff₀ hprod_pos]
  -- Reduce using `A = 2 * (n-2)(n-3)(n-4)(n-5) * F - 2*(n-2)`
  have hF_ge1 : (1 : ℚ) ≤ F := by
    dsimp [F]; exact_mod_cast Nat.factorial_pos (n - 6)
  have hA_eq : A = 2 * (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5)) * F - 2 * ((n : ℚ) - 2) := by
    dsimp [A, F]
    rw [fact_nm2_eq_quartic_mul_nm6 (by omega)]
    ring
  rw [hA_eq]
  -- Compare leading coefficient of `F`:
  -- `LHS = (3 - ε) * (q*D - 6*(n-1)) * D ≤ (3 - ε) * 4 * n^5`
  -- `RHS = 12 * (n-1)(n-2)(n-3)(n-4)(n-5) * F - 12*(n-1)(n-2) - 48*D`
  -- Since `12*(n-1)(n-2)(n-3)(n-4)(n-5) ≥ 12*n^5 - 200*n^4` and `4*ε*n^5 ≥ 1600*n^4`,
  -- we have a huge margin for ALL `n ≥ 100`!
  have hdenom_ub : (q * D - 6 * ((n : ℚ) - 1)) * D ≤ 4 * (n : ℚ) ^ 5 := by
    dsimp [q, D]
    have hp : 4 * (n : ℚ) ^ 5 - ((4 * (n : ℚ) - 13) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 6 * ((n : ℚ) - 1)) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) =
        45 * (n : ℚ) ^ 4 - 170 * (n : ℚ) ^ 3 + 236 * (n : ℚ) ^ 2 - 78 * (n : ℚ) + 7 := by ring
    have hpos : 0 ≤ 45 * (n : ℚ) ^ 4 - 170 * (n : ℚ) ^ 3 + 236 * (n : ℚ) ^ 2 - 78 * (n : ℚ) + 7 := by
      have : 45 * (n : ℚ) ^ 4 - 170 * (n : ℚ) ^ 3 + 236 * (n : ℚ) ^ 2 - 78 * (n : ℚ) + 7 =
          (n : ℚ) ^ 3 * (45 * (n : ℚ) - 170) + (n : ℚ) * (236 * (n : ℚ) - 78) + 7 := by ring
      rw [this]; nlinarith [pow_pos (by linarith : (0 : ℚ) < (n : ℚ)) 3]
    linarith
  have hpoly_lb :
      12 * (n : ℚ) ^ 5 - 180 * (n : ℚ) ^ 4 ≤
        12 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) := by
    have hdiff :
        12 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) -
          (12 * (n : ℚ) ^ 5 - 180 * (n : ℚ) ^ 4) =
        1020 * (n : ℚ) ^ 3 - 2700 * (n : ℚ) ^ 2 + 3288 * (n : ℚ) - 1440 := by ring
    have hpos : 0 ≤ 1020 * (n : ℚ) ^ 3 - 2700 * (n : ℚ) ^ 2 + 3288 * (n : ℚ) - 1440 := by
      have : 1020 * (n : ℚ) ^ 3 - 2700 * (n : ℚ) ^ 2 + 3288 * (n : ℚ) - 1440 =
          (n : ℚ) ^ 2 * (1020 * (n : ℚ) - 2700) + (3288 * (n : ℚ) - 1440) := by ring
      rw [this]; nlinarith
    linarith
  have htail_ub : 12 * ((n : ℚ) - 1) * ((n : ℚ) - 2) + 48 * D ≤ 100 * (n : ℚ) ^ 4 := by
    dsimp [D]; nlinarith [pow_pos (by linarith : (0 : ℚ) < (n : ℚ)) 3]
  have hcoeff_lb :
      12 * (n : ℚ) ^ 5 - 280 * (n : ℚ) ^ 4 ≤
        12 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) -
          (12 * ((n : ℚ) - 1) * ((n : ℚ) - 2) + 48 * D) := by linarith
  have hF_mul := mul_le_mul_of_nonneg_right hcoeff_lb (by linarith : (0 : ℚ) ≤ F)
  have hF_tail : (12 * ((n : ℚ) - 1) * ((n : ℚ) - 2) + 48 * D) ≤
      (12 * ((n : ℚ) - 1) * ((n : ℚ) - 2) + 48 * D) * F := by
    have ht_nn : 0 ≤ 12 * ((n : ℚ) - 1) * ((n : ℚ) - 2) + 48 * D := by dsimp [D]; nlinarith
    nlinarith
  have hrhs_ge : (12 * (n : ℚ) ^ 5 - 280 * (n : ℚ) ^ 4) * F ≤
      6 * ((n : ℚ) - 1) * (2 * (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5)) * F -
        2 * ((n : ℚ) - 2)) - 48 * D := by linarith
  have hcoeff_pos : 0 ≤ 12 * (n : ℚ) ^ 5 - 280 * (n : ℚ) ^ 4 := by
    have : 12 * (n : ℚ) ^ 5 - 280 * (n : ℚ) ^ 4 = (n : ℚ) ^ 4 * (12 * (n : ℚ) - 280) := by ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith)
  by_cases h3 : 3 - ε ≤ 0
  · have hlhs : (3 - ε) * F * ((q * D - 6 * ((n : ℚ) - 1)) * D) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h3 (by linarith)) hprod_pos.le
    have hrhs : 0 ≤ (12 * (n : ℚ) ^ 5 - 280 * (n : ℚ) ^ 4) * F :=
      mul_nonneg hcoeff_pos (by linarith)
    linarith
  · push Not at h3
    have h1 : (3 - ε) * ((q * D - 6 * ((n : ℚ) - 1)) * D) ≤ (3 - ε) * (4 * (n : ℚ) ^ 5) :=
      mul_le_mul_of_nonneg_left hdenom_ub h3.le
    have h2 : 400 * (n : ℚ) ^ 4 ≤ ε * (n : ℚ) ^ 5 := by
      have hm := mul_le_mul_of_nonneg_right hεn (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 4)
      linarith
    have h3' : (3 - ε) * ((q * D - 6 * ((n : ℚ) - 1)) * D) ≤ 12 * (n : ℚ) ^ 5 - 280 * (n : ℚ) ^ 4 := by
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3' (by linarith : (0 : ℚ) ≤ F)
    linarith

end Superperm.Asymptotic.ClosedFormLower

#print axioms Superperm.Asymptotic.ClosedFormLower.lower_bound_from_7_halfar_B
#print axioms Superperm.Asymptotic.ClosedFormLower.asymptotic_lower_c4_2
#print axioms Superperm.Asymptotic.ClosedFormLower.conditionsC_branch1_c6_13
#print axioms Superperm.Asymptotic.ClosedFormLower.conditionsC_uniform_ge_15
#print axioms Superperm.Asymptotic.ClosedFormLower.conditionsC_branch0_smooth
#print axioms Superperm.Asymptotic.ClosedFormLower.conditionsC_branch0_mod0_all
#print axioms Superperm.Asymptotic.ClosedFormLower.conditionsC_branch1_mod1_all
#print axioms Superperm.Asymptotic.ClosedFormLower.conditionsC_branch2_mod2_all
#print axioms Superperm.Asymptotic.ClosedFormLower.conditionsC_branch2_plus_m1mod6_all
#print axioms Superperm.Asymptotic.ClosedFormLower.branch1_c6_13_from_sandwichedH
#print axioms Superperm.Asymptotic.ClosedFormLower.uniform_all_n_ge_15_from_sandwichedH
#print axioms Superperm.Asymptotic.ClosedFormLower.branch0_smooth_from_sandwichedH
#print axioms Superperm.Asymptotic.ClosedFormLower.branch1_c6_13_gt_halfar_all
#print axioms Superperm.Asymptotic.ClosedFormLower.uniform_gt_halfar_all
#print axioms Superperm.Asymptotic.ClosedFormLower.branch0_smooth_gt_halfar_all
#print axioms Superperm.Asymptotic.ClosedFormLower.branch1_c6_13_gain_over_halfar
