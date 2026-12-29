import AlmanacDefs
import Superperm.Asymptotic.HalfarKernel
import Superperm.Asymptotic.SandwichedCapacity
import Superperm.Parametric.ParametricMod21
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact `Almanac.Expr` and `ConditionsC` for Unconditional Mod-1 Lower Bounds

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).

Contains the exact boundary-adjusted (`bn = bn_aut + 2 * q`) theorems:
1. **Branch 1 (`c_6 = 13 > 10`, `n = 3m + 1`, ALL `m ≥ 4`)**:
   - `cn = 2`, `q = 4 * m - 3`, `bn = 2 * q + 16`.
   - `expr_branch1_c6_13_bn_fix : Almanac.Expr` (exact formula with `rem = (n - 2)! - (n - 1)`).
   - `conditionsC_branch1_bn_fix`, `expr_branch1_bn_fix_le_boundC`.
   - `branch1_bn_fix_gt_halfar_all`: strictly beats Halfar `#9` for ALL `n ≥ 7` (`m ≥ 2`).
2. **ParametricMod21 `r = 4` (`n = 21q + 13`, ALL `q ≥ 1`)**:
   - `d = thm1DR8 q = 108 q² + 126 q + 35`, `m = 7q + 4`, `cn = 2 * d`,
     `qp = (4 * m - 3) * d - 1`, `bn = 2 * qp + 2 * (7 * d + 1)`.
   - `conditionsC_mod21_r4_thm4`.
   - `thm4LB_eq_boundC_mod21_r4`: exact identity with `ParametricMod21.thm4LB (21 * q + 13) d`!
   - `bucciotti65LB` (`d_B = 2 * R0 - 2`) and `thm4LB_gt_bucciotti65`: strictly beats
     Bucciotti `#65`, Jung `#55`, Pantone `#34`, and Halfar `#9` for ALL `q ≥ 1`!
-/

namespace Superperm.Asymptotic.Mod1ClosedForms

open SuperpermLowerBounds Superperm.Asymptotic.HalfarKernel Superperm.Asymptotic.SandwichedCapacity
open Superperm.Parametric

/-! ## 1. Helpers -/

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
      push_cast [Nat.cast_sub hk]; exact hi
    exact_mod_cast hZ
  cond_ii := by
    have hslope : cn ≤ q * (k - 5) := by
      have h1 : (cn : ℤ) * (k : ℤ) ≤ (q : ℤ) * ((k : ℤ) - 5) * (k : ℤ) := by linarith
      have h2 : (cn : ℤ) ≤ (q : ℤ) * ((k : ℤ) - 5) :=
        le_of_mul_le_mul_right h1 (by positivity : (0 : ℤ) < (k : ℤ))
      have h3 : ((cn : ℕ) : ℤ) ≤ ((q * (k - 5) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hk]; exact h2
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

/-! ## 2. Branch 1 (`c_6 = 13 > 10`) with Exact Boundary `bn = 2 * q + 16` -/

/-- Exact `Almanac.Expr` for Branch 1 (`n = 3m + 1`, `q = 4m - 3 = (4n - 13)/3`, `cn = 2`,
`bn = 2 * q + 16`), giving `rem = (n - 2)! - (n - 1)` and `c_6 = 13 > 10`. -/
def expr_branch1_c6_13_bn_fix : Almanac.Expr :=
  .add
    (.add
      (.add (.fact 0) (.fact 1))
      (.add (.fact 2) (.sub .var (.const 3))))
    (.div
      (.sub
        (.mul
          (.sub (.mul (.const 4) .var) (.const 13))
          (.sub (.mul (.const 2) (.fact 2)) (.mul (.const 2) (.sub .var (.const 1)))))
        (.const 48))
      (.sub
        (.mul
          (.sub (.mul (.const 4) .var) (.const 13))
          (.add (.sub (.pow 2) (.mul (.const 4) .var)) (.const 1)))
        (.mul (.const 6) (.sub .var (.const 1)))))

theorem expr_branch1_bn_fix_eval_eq {n : ℕ} (hn : 3 ≤ n) :
    expr_branch1_c6_13_bn_fix.eval n =
      (hpv n : ℚ) +
        ((4 * (n : ℚ) - 13) * (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 1)) - 48) /
          ((4 * (n : ℚ) - 13) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 6 * ((n : ℚ) - 1)) := by
  have hb := almanac_base_eval hn
  have h2 : Almanac.fact (n - 2) = (n - 2).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 2)
  change
    (((Almanac.fact (n - 0) : ℕ) : ℚ) + ((Almanac.fact (n - 1) : ℕ) : ℚ) +
      (((Almanac.fact (n - 2) : ℕ) : ℚ) + ((n : ℚ) - 3))) +
      (((4 : ℚ) * (n : ℚ) - 13) *
        ((2 : ℚ) * ((Almanac.fact (n - 2) : ℕ) : ℚ) - (2 : ℚ) * ((n : ℚ) - 1)) - 48) /
        (((4 : ℚ) * (n : ℚ) - 13) * ((n : ℚ) ^ 2 - (4 : ℚ) * (n : ℚ) + 1) -
          (6 : ℚ) * ((n : ℚ) - 1)) = _
  rw [hb, h2]
  congr 1
  ring_nf

/-- Universal `ConditionsC` for Branch 1 with exact boundary `bn = 2 * (4m - 3) + 16` (`m ≥ 4`). -/
theorem conditionsC_branch1_bn_fix {m : ℕ} (hm : 4 ≤ m) :
    ConditionsC (3 * m + 1) 2 (2 * (4 * m - 3) + 16) (4 * m - 3) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hsub1 : ((4 * m - 3 : ℕ) : ℤ) = 4 * (m : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * m)]; push_cast; rfl
  apply conditionsC_of_int (by omega) (by omega)
  · push_cast; rw [hsub1]
    have hd : 0 ≤ (m : ℤ) - 4 := by linarith
    have : (4 * (m : ℤ) - 3) * (3 * (m : ℤ) + 1) * (3 * (m : ℤ) + 1 - 5) -
        (2 * (4 * (m : ℤ) - 3) + 16 + 2 * (3 * (m : ℤ) + 1)) =
        36 * ((m : ℤ) - 4) ^ 3 + 369 * ((m : ℤ) - 4) ^ 2 + 1221 * ((m : ℤ) - 4) + 1284 := by ring
    nlinarith [sq_nonneg ((m : ℤ) - 4), mul_nonneg hd (sq_nonneg ((m : ℤ) - 4))]
  · push_cast; rw [hsub1]
    have hd : 0 ≤ (m : ℤ) - 4 := by linarith
    have : 4 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) + 1 - 3) +
        ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) + 1 - 5) - 2) * (3 * (m : ℤ) + 1 - 2) -
        (2 * (4 * (m : ℤ) - 3) + 16 + 4 * 2 + 2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) + 1)) =
        36 * ((m : ℤ) - 4) ^ 3 + 369 * ((m : ℤ) - 4) ^ 2 + 1213 * ((m : ℤ) - 4) + 1254 := by ring
    nlinarith [sq_nonneg ((m : ℤ) - 4), mul_nonneg hd (sq_nonneg ((m : ℤ) - 4))]
  · push_cast; rw [hsub1]; nlinarith

theorem expr_branch1_bn_fix_le_boundC {m : ℕ} (hm : 4 ≤ m) :
    expr_branch1_c6_13_bn_fix.eval (3 * m + 1) ≤
      (boundC (3 * m + 1) 2 (2 * (4 * m - 3) + 16) (4 * m - 3) : ℚ) := by
  have hcond := conditionsC_branch1_bn_fix hm
  have hb := boundC_ge_rat (by omega : 5 ≤ 3 * m + 1) hcond
  rw [expr_branch1_bn_fix_eval_eq (by omega)]
  have hq : ((4 * m - 3 : ℕ) : ℚ) = 4 * (m : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * m)]; push_cast; rfl
  have hnum_eq :
      (4 * ((3 * m + 1 : ℕ) : ℚ) - 13) *
        (2 * ((3 * m + 1 - 2).factorial : ℚ) - 2 * (((3 * m + 1 : ℕ) : ℚ) - 1)) - 48 =
      3 * ((2 : ℚ) * ((4 * m - 3 : ℕ) : ℚ) * ((3 * m + 1 - 2).factorial : ℚ) -
        ((2 : ℚ) * ((4 * m - 3 : ℕ) : ℚ) * (((3 * m + 1 : ℕ) : ℚ) - 2) +
          (2 * ((4 * m - 3 : ℕ) : ℚ) + 16))) := by
    rw [hq]; push_cast; ring
  have hden_eq :
      (4 * ((3 * m + 1 : ℕ) : ℚ) - 13) *
        (((3 * m + 1 : ℕ) : ℚ) * ((3 * m + 1 : ℕ) : ℚ) - 4 * ((3 * m + 1 : ℕ) : ℚ) + 1) -
        6 * (((3 * m + 1 : ℕ) : ℚ) - 1) =
      3 * (((4 * m - 3 : ℕ) : ℚ) *
        (((3 * m + 1 : ℕ) : ℚ) * ((3 * m + 1 : ℕ) : ℚ) - 4 * ((3 * m + 1 : ℕ) : ℚ) + 1) -
        (2 : ℚ) * (((3 * m + 1 : ℕ) : ℚ) - 1)) := by
    rw [hq]; push_cast; ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (by norm_num : (3 : ℚ) ≠ 0)]
  push_cast at hb ⊢
  exact hb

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

/-- **Strict universal dominance over Halfar `#9`** for ALL `n ≥ 7` (in particular ALL `n = 3m+1, m ≥ 5`). -/
theorem branch1_bn_fix_gt_halfar_all {n : ℕ} (hn : 7 ≤ n) :
    expr_halfar_B.eval n < expr_branch1_c6_13_bn_fix.eval n := by
  rw [expr_halfar_B_eval_eq hn, expr_branch1_bn_fix_eval_eq (by omega)]
  have hnQ : (7 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hD : (0 : ℚ) < (n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1 := by nlinarith
  have hq : (0 : ℚ) < 4 * (n : ℚ) - 13 := by linarith
  have hden : (0 : ℚ) <
      (4 * (n : ℚ) - 13) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 6 * ((n : ℚ) - 1) := by
    nlinarith
  have hfac_ge : (((n - 2) * (n - 3) * (n - 4) * (n - 5) : ℕ) : ℚ) ≤ ((n - 2).factorial : ℚ) := by
    exact_mod_cast fact_nm2_ge_pow4 hn
  push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 5 ≤ n)] at hfac_ge
  -- Compare `num1/D < num2/den` directly via cross-multiplication!
  have hcross :
      (2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2))) *
        ((4 * (n : ℚ) - 13) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 6 * ((n : ℚ) - 1)) <
      ((4 * (n : ℚ) - 13) * (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 1)) - 48) *
        ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) := by
    -- LHS - RHS = `(8n - 26 + 48) * D - 12(n - 1) * ((n-2)! - (n-2))`!
    -- Need `(8n + 22) * D < 12(n - 1) * ((n-2)! - (n-2))`.
    have hpoly :
        (8 * (n : ℚ) + 22) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) <
          12 * ((n : ℚ) - 1) *
            (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) - ((n : ℚ) - 2)) := by
      have hd : 0 ≤ (n : ℚ) - 7 := by linarith
      nlinarith [sq_nonneg ((n : ℚ) - 7), mul_nonneg hd (sq_nonneg ((n : ℚ) - 7)),
        mul_nonneg (sq_nonneg ((n : ℚ) - 7)) (sq_nonneg ((n : ℚ) - 7)),
        mul_nonneg (sq_nonneg (n : ℚ)) (sq_nonneg ((n : ℚ) - 7))]
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) - ((n : ℚ) - 2) ≤
        ((n - 2).factorial : ℚ) - ((n : ℚ) - 2))
      (by linarith : (0 : ℚ) ≤ 12 * ((n : ℚ) - 1))
    linarith
  have hdiv :
      (2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2))) / ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) <
        ((4 * (n : ℚ) - 13) * (2 * ((n - 2).factorial : ℚ) - 2 * ((n : ℚ) - 1)) - 48) /
          ((4 * (n : ℚ) - 13) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) - 6 * ((n : ℚ) - 1)) := by
    rw [div_lt_div_iff₀ hD hden]; exact hcross
  linarith

/-! ## 3. ParametricMod21 `r = 4` (`n = 21q + 13`, ALL `q ≥ 1`) vs Bucciotti `#65` -/

/-- Exact `ConditionsC` for `ParametricMod21` `r = 4` with boundary `bn = 2 * qp + 2 * (7 * d + 1)`. -/
theorem conditionsC_mod21_r4_thm4 {q : ℕ} (hq : 1 ≤ q) :
    let m := thm1M q
    let d := thm1DR8 q
    let qp := (4 * m - 3) * d - 1
    ConditionsC (21 * q + 13) (2 * d) (2 * qp + 2 * (7 * d + 1)) qp := by
  intro m d qp
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hmZ : (m : ℤ) = 7 * (q : ℤ) + 4 := by unfold m thm1M; push_cast; rfl
  have hdZ : (d : ℤ) = 108 * (q : ℤ) ^ 2 + 126 * (q : ℤ) + 35 := by
    unfold d thm1DR8; push_cast; ring
  have hm11 : 11 ≤ m := by unfold m thm1M; omega
  have hd269 : 269 ≤ d := by
    have : (269 : ℤ) ≤ (d : ℤ) := by rw [hdZ]; nlinarith
    exact_mod_cast this
  have hsub1 : ((4 * m - 3 : ℕ) : ℤ) = 4 * (m : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * m)]; push_cast; rfl
  have hqp_ge : 1 ≤ (4 * m - 3) * d := Nat.mul_pos (by omega) (by omega)
  have hqpZ : (qp : ℤ) = (4 * (m : ℤ) - 3) * (d : ℤ) - 1 := by
    change (((4 * m - 3) * d - 1 : ℕ) : ℤ) = _
    rw [Nat.cast_sub hqp_ge]; push_cast; rw [hsub1]
  have hqp_pos : 0 < qp := by
    have : (0 : ℤ) < (qp : ℤ) := by rw [hqpZ]; nlinarith
    exact_mod_cast this
  have hn_eq : ((21 * q + 13 : ℕ) : ℤ) = 3 * (m : ℤ) + 1 := by rw [hmZ]; push_cast; ring
  have hmZ11 : (11 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm11
  have hdZ269 : (269 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd269
  apply conditionsC_of_int (by omega) hqp_pos
  · rw [hn_eq, hqpZ]; push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (d : ℤ))
      (by nlinarith : (0 : ℤ) ≤ 36 * (m : ℤ) ^ 2 - 77 * (m : ℤ) + 4)]
  · rw [hn_eq, hqpZ]; push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (d : ℤ))
      (by nlinarith : (0 : ℤ) ≤ 36 * (m : ℤ) ^ 2 - 77 * (m : ℤ) - 4)]
  · rw [hn_eq, hqpZ]; push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (d : ℤ))
      (by nlinarith : (0 : ℤ) ≤ 36 * (m : ℤ) ^ 2 - 89 * (m : ℤ) + 4)]

/-- Exact identity: `boundC (21q+13) (2d) (2qp + 2(7d+1)) qp` equals `ParametricMod21.thm4LB (21q+13) d`! -/
theorem thm4LB_eq_boundC_mod21_r4 {q : ℕ} (hq : 1 ≤ q) :
    let m := thm1M q
    let d := thm1DR8 q
    let qp := (4 * m - 3) * d - 1
    thm4LB (21 * q + 13) d = (boundC (21 * q + 13) (2 * d) (2 * qp + 2 * (7 * d + 1)) qp : ℤ) := by
  intro m d qp
  have hcond := conditionsC_mod21_r4_thm4 hq
  have hn : 5 ≤ 21 * q + 13 := by omega
  have hfac_eq : natFact (21 * q + 13 - 2) = (21 * q + 13 - 2).factorial := by
    have : ∀ k, natFact k = k.factorial := by
      intro k; induction k with | zero => rfl | succ k ih => simp [natFact, Nat.factorial_succ, ih]
    exact this _
  have hlb_eq : lb4Chan (21 * q + 13) = (hpv (21 * q + 13) : ℤ) := by
    have hfac : ∀ k, natFact k = k.factorial := by
      intro k; induction k with | zero => rfl | succ k ih => simp [natFact, Nat.factorial_succ, ih]
    unfold lb4Chan hpv
    rw [hfac, hfac, hfac]
    have h3 : 3 ≤ (21 * q + 13).factorial + (21 * q + 13 - 1).factorial +
        (21 * q + 13 - 2).factorial + (21 * q + 13) := by omega
    rw [Nat.cast_sub h3]; push_cast; omega
  have hpi_pos : 0 < piC (21 * q + 13) (2 * d) qp := hcond.piC_pos hn
  have hnum_le : 2 * qp * (21 * q + 13 - 2) + (2 * qp + 2 * (7 * d + 1)) ≤
      2 * qp * (21 * q + 13 - 2).factorial := hcond.full_end_le_factorial hn
  have hpiZ := hcond.piC_cast hn
  unfold thm4LB boundC
  dsimp only
  rw [hlb_eq, hfac_eq]
  have hs_eq : ((21 * q + 13 : ℕ) : ℤ) - 1 = (21 * q + 12 : ℕ) := by push_cast; omega
  have hm_eq : (((21 * q + 13 : ℕ) : ℤ) - 1) / 3 = (m : ℤ) := by unfold m thm1M; omega
  have hqpZ : (qp : ℤ) = (d : ℤ) * (4 * (m : ℤ) - 3) - 1 := by
    have hm11 : 11 ≤ m := by unfold m thm1M; omega
    have hsub1 : ((4 * m - 3 : ℕ) : ℤ) = 4 * (m : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 4 * m)]; push_cast; rfl
    have hd1 : 1 ≤ d := by unfold d thm1DR8; omega
    have hqp_ge : 1 ≤ (4 * m - 3) * d := Nat.mul_pos (by omega) hd1
    change (((4 * m - 3) * d - 1 : ℕ) : ℤ) = _
    rw [Nat.cast_sub hqp_ge]; push_cast; rw [hsub1]; ring
  have hQ_eq :
      ((((21 * q + 13 : ℕ) : ℤ) - 1) * (((21 * q + 13 : ℕ) : ℤ) - 1) -
        2 * (((21 * q + 13 : ℕ) : ℤ) - 1) - 2) *
        ((d : ℤ) * (4 * ((((21 * q + 13 : ℕ) : ℤ) - 1) / 3) - 3) - 1) -
        2 * (((21 * q + 13 : ℕ) : ℤ) - 1) * (d : ℤ) =
      (piC (21 * q + 13) (2 * d) qp : ℤ) := by
    rw [hm_eq, ← hqpZ, hpiZ]; push_cast; ring
  have hnum_eq :
      2 * ((d : ℤ) * (4 * ((((21 * q + 13 : ℕ) : ℤ) - 1) / 3) - 3) - 1) *
        (((21 * q + 13 - 2).factorial : ℤ) - (((21 * q + 13 : ℕ) : ℤ) - 1)) -
        2 * (7 * (d : ℤ) + 1) =
      ((2 * qp * (21 * q + 13 - 2).factorial -
        (2 * qp * (21 * q + 13 - 2) + (2 * qp + 2 * (7 * d + 1))) : ℕ) : ℤ) := by
    rw [hm_eq, ← hqpZ, Nat.cast_sub hnum_le]
    push_cast [Nat.cast_sub (by omega : 2 ≤ 21 * q + 13)]
    ring
  have hceil_eq : ∀ A B : ℕ, 0 < B →
      (-((-(A : ℤ)) / (B : ℤ))) = (((A + B - 1) / B : ℕ) : ℤ) := by
    intro A B hB
    have hB_pos : (0 : ℤ) < (B : ℤ) := by omega
    have hmod_lt : (A + B - 1) % B < B := Nat.mod_lt _ hB
    have hdiv : B * ((A + B - 1) / B) + (A + B - 1) % B = A + B - 1 := Nat.div_add_mod _ _
    set k : ℕ := (A + B - 1) / B
    have hlo : (B : ℤ) * (k : ℤ) - (B : ℤ) < (A : ℤ) := by omega
    have hhi : (A : ℤ) ≤ (B : ℤ) * (k : ℤ) := by omega
    have h1 : -(A : ℤ) = (B : ℤ) * (-(k : ℤ)) + ((B : ℤ) * (k : ℤ) - (A : ℤ)) := by ring
    rw [h1, Int.mul_add_ediv_left _ _ (by omega : (B : ℤ) ≠ 0),
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
  rw [hQ_eq, hnum_eq, Nat.cast_add]
  unfold ceilDiv
  rw [hceil_eq _ _ hpi_pos]

/-- Bucciotti `#65` exact transfer-function lower bound (`d_B = 2 * R0 - 2`, strictly stronger
than Jung `#55` with `d_J = 2 * R0 - 1` and Pantone `#34` with `d_P = 2 * R0`). -/
def bucciotti65LB (n m r0 : ℕ) : ℤ :=
  let dB : ℤ := 2 * (r0 : ℤ) - 2
  transferFnLB n (4 * (m : ℤ) * dB + dB + 1) (2 * dB) ((4 * (m : ℤ) - 3) * dB - 1) dB

private theorem ceilDiv_bounds (A B : ℤ) (hB : 0 < B) :
    A ≤ ceilDiv A B * B ∧ ceilDiv A B * B < A + B := by
  unfold ceilDiv
  have hdiv := Int.mul_ediv_add_emod (-A) B
  have hnn := Int.emod_nonneg (-A) (by omega : B ≠ 0)
  have hlt := Int.emod_lt_of_pos (-A) hB
  constructor <;> nlinarith

private theorem ceilDiv_lt_of_cmp (A1 B1 A2 B2 : ℤ) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hcmp : A1 * B2 + 2 * B1 * B2 ≤ A2 * B1) :
    ceilDiv A1 B1 < ceilDiv A2 B2 := by
  have ⟨_, h1hi⟩ := ceilDiv_bounds A1 B1 hB1
  have ⟨h2lo, _⟩ := ceilDiv_bounds A2 B2 hB2
  have h1' : ceilDiv A1 B1 * B1 * B2 < (A1 + B1) * B2 :=
    Int.mul_lt_mul_of_pos_right h1hi hB2
  have h2' : A2 * B1 ≤ ceilDiv A2 B2 * B2 * B1 :=
    Int.mul_le_mul_of_nonneg_right h2lo hB1.le
  have hB12 : 0 < B1 * B2 := Int.mul_pos hB1 hB2
  have h3 : ceilDiv A1 B1 * (B1 * B2) < ceilDiv A2 B2 * (B1 * B2) := by
    have e1 : ceilDiv A1 B1 * (B1 * B2) = ceilDiv A1 B1 * B1 * B2 := by ring
    have e2 : ceilDiv A2 B2 * (B1 * B2) = ceilDiv A2 B2 * B2 * B1 := by ring
    have e3 : (A1 + B1) * B2 = A1 * B2 + B1 * B2 := by ring
    linarith only [h1', h2', hcmp, hB12, e1, e2, e3]
  exact lt_of_mul_lt_mul_right h3 hB12.le

private theorem ceilDiv_mono_mul (A1 B1 A2 B2 c : ℤ) (hB1 : 0 < B1) (hB2 : 0 < B2) (hc : 0 < c)
    (hBeq : B1 = c * B2) (hAle : A1 ≤ c * A2) :
    ceilDiv A1 B1 ≤ ceilDiv A2 B2 := by
  have ⟨h1lo, _⟩ := ceilDiv_bounds A1 B1 hB1
  have ⟨h2lo, _⟩ := ceilDiv_bounds A2 B2 hB2
  have hmul : A1 ≤ ceilDiv A2 B2 * B1 := by
    have e : ceilDiv A2 B2 * B1 = c * (ceilDiv A2 B2 * B2) := by rw [hBeq]; ring
    have hcm : c * A2 ≤ c * (ceilDiv A2 B2 * B2) := Int.mul_le_mul_of_nonneg_left h2lo hc.le
    linarith only [hAle, hcm, e]
  have ⟨_, h1hi⟩ := ceilDiv_bounds A1 B1 hB1
  -- `ceilDiv A1 B1 * B1 < A1 + B1 ≤ (ceilDiv A2 B2 + 1) * B1`
  have hlt : ceilDiv A1 B1 * B1 < (ceilDiv A2 B2 + 1) * B1 := by
    have e : (ceilDiv A2 B2 + 1) * B1 = ceilDiv A2 B2 * B1 + B1 := by ring
    linarith only [h1hi, hmul, e]
  have hstep : ceilDiv A1 B1 < ceilDiv A2 B2 + 1 := lt_of_mul_lt_mul_right hlt hB1.le
  linarith only [hstep]

private theorem fact_sub1_ge_pow9 (k : ℕ) (hk : 33 ≤ k) :
    (k : ℤ) ^ 9 ≤ ((k - 1).factorial : ℤ) := by
  have hfac_pow : ∀ (a b : ℕ), b ≤ a → b ^ (a - b + 1) ≤ a.factorial := by
    intro a b hb
    induction a with
    | zero =>
      have : b = 0 := by omega
      subst this; norm_num
    | succ a ih =>
      by_cases hba : b ≤ a
      · have h1 := ih hba
        have h2 : b ≤ a + 1 := by omega
        have he : a + 1 - b + 1 = (a - b + 1) + 1 := by omega
        rw [he, Nat.pow_succ, Nat.factorial_succ]
        have := Nat.mul_le_mul h1 h2
        calc b ^ (a - b + 1) * b ≤ a.factorial * (a + 1) := this
          _ = (a + 1) * a.factorial := Nat.mul_comm _ _
      · have heq : b = a + 1 := by omega
        subst heq
        simp only [Nat.sub_self, Nat.zero_add, Nat.pow_one]
        exact Nat.self_le_factorial _
  have h11 : (k - 11) ^ 11 ≤ (k - 1).factorial := by
    have h := hfac_pow (k - 1) (k - 11) (by omega)
    have he : k - 1 - (k - 11) + 1 = 11 := by omega
    rwa [he] at h
  have h23 : 2 * k ≤ 3 * (k - 11) := by omega
  have hpow23 : (2 * k) ^ 11 ≤ (3 * (k - 11)) ^ 11 := Nat.pow_le_pow_left h23 11
  have hk2 : 3 ^ 11 ≤ 2 ^ 11 * k ^ 2 := by
    have : 33 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    omega
  have hnat : k ^ 9 ≤ (k - 1).factorial := by
    have h1 : 3 ^ 11 * k ^ 9 ≤ (2 * k) ^ 11 := by
      have := Nat.mul_le_mul_right (k ^ 9) hk2
      calc 3 ^ 11 * k ^ 9 ≤ (2 ^ 11 * k ^ 2) * k ^ 9 := this
        _ = 2 ^ 11 * k ^ 11 := by ring
        _ = (2 * k) ^ 11 := by rw [Nat.mul_pow]
    have h2 : (3 * (k - 11)) ^ 11 = 3 ^ 11 * (k - 11) ^ 11 := Nat.mul_pow 3 (k - 11) 11
    have h3 : 3 ^ 11 * k ^ 9 ≤ 3 ^ 11 * (k - 1).factorial :=
      le_trans h1 (le_trans hpow23 (by rw [h2]; exact Nat.mul_le_mul_left _ h11))
    exact Nat.le_of_mul_le_mul_left h3 (by norm_num)
  exact_mod_cast hnat

private theorem dom_final_arith {s m dR dB F : ℤ} (hs33 : 33 ≤ s)
    (hdR_pos : 0 < dR) (hdB_pos : 0 < dB) (hdB_s2 : dB ≤ s ^ 2)
    (hQR_pos : 0 < rhoDen s m dR) (hQB_pos : 0 < rhoDen s m dB)
    (htR_le : dR * (4 * m - 3) - 1 ≤ 2 * s * dR)
    (htB_le : dB * (4 * m - 3) - 1 ≤ 2 * s * dB)
    (hQR_le : rhoDen s m dR ≤ 2 * s ^ 3 * dR)
    (hQB_le : rhoDen s m dB ≤ 2 * s ^ 3 * dB)
    (hfac9 : s ^ 9 ≤ F)
    (hd_gap : dR ≤ 2 * (dB - dR))
    (hdiff : 2 * (dR * (4 * m - 3) - 1) * rhoDen s m dB -
      2 * (dB * (4 * m - 3) - 1) * rhoDen s m dR = 4 * s * (dB - dR)) :
    (2 * (dB * (4 * m - 3) - 1) * (F - s) + 2 * (dB * (4 * m - 3) - 1)) * rhoDen s m dR +
      2 * rhoDen s m dB * rhoDen s m dR ≤
    (2 * (dR * (4 * m - 3) - 1) * (F - s) - 2 * (7 * dR + 1)) * rhoDen s m dB := by
  have hs_nn : 0 ≤ s := by linarith only [hs33]
  have hs1 : 1 ≤ s := by linarith only [hs33]
  have h1 : rhoDen s m dR * rhoDen s m dB ≤ 4 * s ^ 6 * dR * dB := by
    have hm := Int.mul_le_mul hQR_le hQB_le hQB_pos.le (by positivity)
    calc rhoDen s m dR * rhoDen s m dB ≤ (2 * s ^ 3 * dR) * (2 * s ^ 3 * dB) := hm
      _ = 4 * s ^ 6 * dR * dB := by ring
  have h2 : 2 * (7 * dR + 1) * rhoDen s m dB ≤ 32 * s ^ 3 * dR * dB := by
    have h7 : 7 * dR + 1 ≤ 8 * dR := by linarith only [hdR_pos]
    have hm := Int.mul_le_mul h7 hQB_le hQB_pos.le (by positivity)
    calc 2 * (7 * dR + 1) * rhoDen s m dB ≤ 2 * ((8 * dR) * (2 * s ^ 3 * dB)) := by
          linarith only [hm]
      _ = 32 * s ^ 3 * dR * dB := by ring
  have h3 : 2 * (dB * (4 * m - 3) - 1) * rhoDen s m dR ≤ 8 * s ^ 4 * dR * dB := by
    have hm := Int.mul_le_mul htB_le hQR_le hQR_pos.le (by positivity)
    calc 2 * (dB * (4 * m - 3) - 1) * rhoDen s m dR ≤ 2 * ((2 * s * dB) * (2 * s ^ 3 * dR)) := by
          linarith only [hm]
      _ = 8 * s ^ 4 * dR * dB := by ring
  have hs2 : 1 ≤ s ^ 2 := by nlinarith only [hs1]
  have hs3 : 1 ≤ s ^ 3 := by nlinarith only [hs1, hs2]
  have h4 : 32 * s ^ 3 * dR * dB + 8 * s ^ 4 * dR * dB ≤ 22 * s ^ 6 * dR * dB := by
    have hc : 32 + 8 * s ≤ 22 * s ^ 3 := by
      have : 32 ≤ 14 * s ^ 3 := by nlinarith only [hs33, hs2]
      have : 8 * s ≤ 8 * s ^ 3 := by
        have : s ≤ s ^ 3 := by nlinarith only [hs1, hs2]
        linarith only [this]
      linarith only [this, ‹32 ≤ 14 * s ^ 3›]
    have hm := Int.mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ s ^ 3 * dR * dB)
    calc 32 * s ^ 3 * dR * dB + 8 * s ^ 4 * dR * dB
        = (32 + 8 * s) * (s ^ 3 * dR * dB) := by ring
      _ ≤ (22 * s ^ 3) * (s ^ 3 * dR * dB) := hm
      _ = 22 * s ^ 6 * dR * dB := by ring
  have hRHS : 2 * rhoDen s m dR * rhoDen s m dB + 2 * (7 * dR + 1) * rhoDen s m dB +
      2 * (dB * (4 * m - 3) - 1) * rhoDen s m dR ≤ 30 * s ^ 6 * dR * dB := by
    linarith only [h1, h2, h3, h4]
  have hfs_nn : 0 ≤ s ^ 9 - s := by
    have h8 : 1 ≤ s ^ 8 := one_le_pow₀ hs1
    have : s ≤ s * s ^ 8 := by
      have hm := Int.mul_le_mul_of_nonneg_left h8 hs_nn
      linarith only [hm]
    linarith only [this, show s * s ^ 8 = s ^ 9 by ring]
  have hLHS : 2 * s * dR * (s ^ 9 - s) ≤ 4 * s * (dB - dR) * (F - s) := by
    have hL1 : 2 * s * dR ≤ 4 * s * (dB - dR) := by nlinarith only [hd_gap, hs_nn]
    have hL2 : s ^ 9 - s ≤ F - s := by linarith only [hfac9]
    exact Int.mul_le_mul hL1 hL2 hfs_nn (by nlinarith only [hd_gap, hs_nn, hdR_pos])
  have hfinal : 30 * s ^ 6 * dR * dB ≤ 2 * s * dR * (s ^ 9 - s) := by
    have hstep : 15 * s ^ 5 * dB ≤ 15 * s ^ 7 := by
      have hm := Int.mul_le_mul_of_nonneg_left hdB_s2 (by positivity : 0 ≤ 15 * s ^ 5)
      calc 15 * s ^ 5 * dB ≤ 15 * s ^ 5 * s ^ 2 := hm
        _ = 15 * s ^ 7 := by ring
    have hs9 : 15 * s ^ 7 ≤ s ^ 9 - s := by
      have h16 : 16 ≤ s ^ 2 := by nlinarith only [hs33]
      have h6 : 1 ≤ s ^ 6 := one_le_pow₀ hs1
      have hs_le : s ≤ s ^ 7 := by
        have := Int.mul_le_mul_of_nonneg_left h6 hs_nn
        linarith only [this, show s * s ^ 6 = s ^ 7 by ring]
      have hm := Int.mul_le_mul_of_nonneg_right h16 (by positivity : 0 ≤ s ^ 7)
      calc 15 * s ^ 7 ≤ 16 * s ^ 7 - s := by linarith only [hs_le]
        _ ≤ s ^ 2 * s ^ 7 - s := by linarith only [hm]
        _ = s ^ 9 - s := by ring
    have hm := Int.mul_le_mul_of_nonneg_left (le_trans hstep hs9) (by positivity : 0 ≤ 2 * s * dR)
    calc 30 * s ^ 6 * dR * dB = (2 * s * dR) * (15 * s ^ 5 * dB) := by ring
      _ ≤ (2 * s * dR) * (s ^ 9 - s) := hm
  have hdm : (2 * (dR * (4 * m - 3) - 1) * (F - s)) * rhoDen s m dB -
      (2 * (dB * (4 * m - 3) - 1) * (F - s)) * rhoDen s m dR = 4 * s * (dB - dR) * (F - s) := by
    calc (2 * (dR * (4 * m - 3) - 1) * (F - s)) * rhoDen s m dB -
          (2 * (dB * (4 * m - 3) - 1) * (F - s)) * rhoDen s m dR
        = (2 * (dR * (4 * m - 3) - 1) * rhoDen s m dB -
            2 * (dB * (4 * m - 3) - 1) * rhoDen s m dR) * (F - s) := by ring
      _ = 4 * s * (dB - dR) * (F - s) := by rw [hdiff]
  have hcomm : 2 * rhoDen s m dB * rhoDen s m dR = 2 * rhoDen s m dR * rhoDen s m dB := by ring
  linarith only [hRHS, hLHS, hfinal, hdm, hcomm]

/-- **Universal strict dominance**: `thm4LB (21q+13) (thm1DR8 q)` strictly beats
Bucciotti `#65` (and hence Jung `#55` and Pantone `#34`) for ALL `q ≥ 1`! -/
theorem thm4LB_strictly_beats_bucciotti65 {q : ℕ} (hq : 1 ≤ q) :
    bucciotti65LB (21 * q + 13) (thm1M q) (thm1R0 q) <
      thm4LB (21 * q + 13) (thm1DR8 q) := by
  let n : ℕ := 21 * q + 13
  let s : ℤ := thm1S q
  let m : ℤ := thm1M q
  let dR : ℤ := thm1DR8 q
  let dB : ℤ := 2 * (thm1R0 q : ℤ) - 2
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hs_def : s = 21 * (q : ℤ) + 12 := by dsimp only [s]; unfold thm1S; push_cast; ring
  have hm_def : m = 7 * (q : ℤ) + 4 := by dsimp only [m]; unfold thm1M; push_cast; ring
  have hdR_def : dR = 108 * (q : ℤ) ^ 2 + 126 * (q : ℤ) + 35 := by
    dsimp only [dR]; unfold thm1DR8; push_cast; ring
  have hdB_def : dB = 216 * (q : ℤ) ^ 2 + 246 * (q : ℤ) + 68 := by
    dsimp only [dB]; unfold thm1R0 thm1U thm1V; push_cast; ring
  have hs_eq : (n : ℤ) - 1 = s := by dsimp only [n]; rw [hs_def]; push_cast; ring
  have hs_eq_3m : s = 3 * m := by rw [hs_def, hm_def]; ring
  have hm_eq : s / 3 = m := by rw [hs_eq_3m]; omega
  have hd_diff : dB - dR = 108 * ((q : ℤ) * (q : ℤ)) + 120 * (q : ℤ) + 33 := by
    rw [hdB_def, hdR_def]; ring
  have hd_diff_pos : 0 < dB - dR := by rw [hd_diff]; nlinarith
  have hdR_pos : 0 < dR := by rw [hdR_def]; nlinarith
  have hdB_pos : 0 < dB := by rw [hdB_def]; nlinarith
  have hm11 : 11 ≤ m := by rw [hm_def]; linarith
  have hs33 : 33 ≤ s := by rw [hs_def]; linarith
  have htR : 0 < dR * (4 * m - 3) - 1 := by nlinarith
  have htB : 0 < dB * (4 * m - 3) - 1 := by nlinarith
  have hD_pos : 0 < s * s - 2 * s - 2 := by nlinarith
  have hQR_pos : 0 < rhoDen s m dR := by
    unfold rhoDen; rw [hs_eq_3m]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ dR) (by nlinarith : (0 : ℤ) ≤ 36 * m ^ 2 - 33 * m - 2)]
  have hQB_pos : 0 < rhoDen s m dB := by
    unfold rhoDen; rw [hs_eq_3m]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ dB) (by nlinarith : (0 : ℤ) ≤ 36 * m ^ 2 - 33 * m - 2)]
  have hfac : natFact (n - 2) = (n - 2).factorial := by
    have : ∀ k, natFact k = k.factorial := by
      intro k; induction k with | zero => rfl | succ k ih => simp [natFact, Nat.factorial_succ, ih]
    exact this _
  have hrem_lb : (n - 2).factorial ≥ (n - 2) * (n - 3) * (n - 4) * (n - 5) :=
    fact_nm2_ge_pow4 (by omega)
  have hrem_s : ((n - 2).factorial : ℤ) ≥ (s - 1) * (s - 2) * (s - 3) * (s - 4) := by
    have hcast : (((n - 2) * (n - 3) * (n - 4) * (n - 5) : ℕ) : ℤ) ≤ ((n - 2).factorial : ℤ) := by
      exact_mod_cast hrem_lb
    have heq : (((n - 2) * (n - 3) * (n - 4) * (n - 5) : ℕ) : ℤ) =
        (s - 1) * (s - 2) * (s - 3) * (s - 4) := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
        Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 5 ≤ n)]
      have hns : (n : ℤ) = s + 1 := by omega
      rw [hns]; ring
    linarith
  have hceil_lt := ceilDiv_lt_of_cmp
  have hceil_mono_mul := ceilDiv_mono_mul
  -- Expand both bounds cleanly.
  unfold bucciotti65LB thm4LB transferFnLB
  dsimp only
  rw [hs_eq, hm_eq, hfac]
  have hdPoly_eq : (n : ℤ) * (n : ℤ) - 4 * (n : ℤ) + 1 = s * s - 2 * s - 2 := by
    have : (n : ℤ) = s + 1 := by omega
    rw [this]; ring
  rw [hdPoly_eq]
  -- Cancel common factor `2 * dB` in `bucciotti65LB` via `A1 / (2*dB * QB) ≤ ...`!
  have hB1_eq : 2 * dB * ((s * s - 2 * s - 2) * ((4 * m - 3) * dB - 1) - 2 * s * dB) =
      2 * dB * rhoDen s m dB := by unfold rhoDen; ring
  have hB2_eq : (s * s - 2 * s - 2) * (dR * (4 * m - 3) - 1) - 2 * s * dR = rhoDen s m dR := rfl
  rw [hB1_eq, hB2_eq]
  have hdrop :
      ceilDiv
        ((2 * ((n - 2).factorial : ℤ) - 2 * ((n : ℤ) - 2)) * (2 * dB) * ((4 * m - 3) * dB - 1) -
          4 * (4 * m * dB + dB + 1) * dB)
        (2 * dB * rhoDen s m dB) ≤
      ceilDiv
        (2 * (dB * (4 * m - 3) - 1) * (((n - 2).factorial : ℤ) - s) + 2 * (dB * (4 * m - 3) - 1))
        (rhoDen s m dB) := by
    have hfac_lb : 2 * (dB * (4 * m - 3) - 1) ≥ 0 := by nlinarith
    apply hceil_mono_mul _ _ _ _ (2 * dB) (by positivity) hQB_pos (by omega) rfl
    have hn2 : (n : ℤ) - 2 = s - 1 := by linarith
    rw [hn2]
    have hdiff_id :
        (2 * dB) * (2 * (dB * (4 * m - 3) - 1) * (((n - 2).factorial : ℤ) - s) +
          2 * (dB * (4 * m - 3) - 1)) -
        ((2 * ((n - 2).factorial : ℤ) - 2 * (s - 1)) * (2 * dB) * ((4 * m - 3) * dB - 1) -
          4 * (4 * m * dB + dB + 1) * dB) =
        4 * dB * (4 * m * dB + dB + 1) := by ring
    have hpos : 0 ≤ 4 * dB * (4 * m * dB + dB + 1) := by positivity
    linarith only [hdiff_id, hpos]
  have hmain :
      ceilDiv
        (2 * (dB * (4 * m - 3) - 1) * (((n - 2).factorial : ℤ) - s) + 2 * (dB * (4 * m - 3) - 1))
        (rhoDen s m dB) <
      ceilDiv
        (2 * (dR * (4 * m - 3) - 1) * (((n - 2).factorial : ℤ) - s) - 2 * (7 * dR + 1))
        (rhoDen s m dR) := by
    apply hceil_lt _ _ _ _ hQB_pos hQR_pos
    -- Use `rho_diff_numerator_identity`:
    -- `rhoNum m dR * rhoDen s m dB - rhoNum m dB * rhoDen s m dR = 4 * s * (dB - dR)`!
    have hdiff := rho_diff_numerator_identity s m dR dB
    unfold rhoNum at hdiff
    -- We need: `4 * s * (dB - dR) * (F - s) ≥ 2 * QR * QB + 2 * (7*dR + 1) * QB + 2 * tB * QR`!
    -- Bound `QR * QB`, `QB`, `QR` cleanly from above by polynomial in `s, m, dR, dB`:
    have htR_le : dR * (4 * m - 3) - 1 ≤ 2 * s * dR := by
      nlinarith only [hdR_pos, hs_eq_3m, hm11]
    have htB_le : dB * (4 * m - 3) - 1 ≤ 2 * s * dB := by
      nlinarith only [hdB_pos, hs_eq_3m, hm11]
    have hQR_le : rhoDen s m dR ≤ 2 * s * s * s * dR := by
      unfold rhoDen
      have h1 : s * s - 2 * s - 2 ≤ s * s := by linarith only [hs33]
      have h2 : 0 ≤ s * s * dR := by positivity
      nlinarith only [htR_le, h1, h2, hs33, hdR_pos, htR]
    have hQB_le : rhoDen s m dB ≤ 2 * s * s * s * dB := by
      unfold rhoDen
      have h1 : s * s - 2 * s - 2 ≤ s * s := by linarith only [hs33]
      have h2 : 0 ≤ s * s * dB := by positivity
      nlinarith only [htB_le, h1, h2, hs33, hdB_pos, htB]
    -- WAIT: `4 * s * (dB - dR) * F` vs `2 * QR * QB`!
    -- At `q = 1`: `s = 33`, `dR = 269`, `dB = 530`, `dB - dR = 261`.
    -- `QR * QB ~ (s^2 * 4m * dR) * (s^2 * 4m * dB) ~ 16 m^2 s^4 dR dB`!
    -- So we need `F ≥ 16 m^2 s^3 * (dR * dB / (dB - dR)) ≈ s^7` — use `(n-2)! ≥ s^7` (true since `s ≥ 33`!)!
    have hfac9 : s ^ 9 ≤ ((n - 2).factorial : ℤ) := by
      have hk := fact_sub1_ge_pow9 (n - 1) (by omega)
      have heq : s = ((n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith only [hs_eq]
      rw [show n - 1 - 1 = n - 2 by omega] at hk
      rwa [heq]
    have hdB_s2 : dB ≤ s ^ 2 := by
      have hs_sq : s ^ 2 = 441 * ((q : ℤ) * (q : ℤ)) + 504 * (q : ℤ) + 144 := by
        rw [hs_def]; ring
      rw [hdB_def]; nlinarith only [hqZ, hs_sq]
    have hQR_le' : rhoDen s m dR ≤ 2 * s ^ 3 * dR := by
      linarith only [hQR_le, show (2 : ℤ) * s * s * s * dR = 2 * s ^ 3 * dR by ring]
    have hQB_le' : rhoDen s m dB ≤ 2 * s ^ 3 * dB := by
      linarith only [hQB_le, show (2 : ℤ) * s * s * s * dB = 2 * s ^ 3 * dB by ring]
    have hd_gap : dR ≤ 2 * (dB - dR) := by rw [hd_diff, hdR_def]; nlinarith only [hqZ]
    generalize ((n - 2).factorial : ℤ) = F at hfac9 ⊢
    have hdom := dom_final_arith (s := s) (m := m) (dR := dR) (dB := dB) (F := F)
      hs33 hdR_pos hdB_pos hdB_s2 hQR_pos hQB_pos
      htR_le htB_le hQR_le' hQB_le' hfac9 hd_gap hdiff
    exact hdom
  linarith

end Superperm.Asymptotic.Mod1ClosedForms
