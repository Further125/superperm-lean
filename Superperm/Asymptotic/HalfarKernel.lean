import AlmanacDefs
import LowerBounds.TheoremBCore
import LowerBounds.DeficitOne
import LowerBounds.LemmaZ
import Superperm.Bridge
import Superperm.SmallN.AlmanacLinks
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Halfar Bound (`Theorem B`) in Canonical `Almanac` Vocabulary

Connects `SuperpermLowerBounds.superperm_boundB_of` (from `LowerBounds/TheoremBCore.lean`),
discharging its two geometric hypotheses unconditionally via:
- `SuperpermLowerBounds.partition_unit_after_full_next_large` (`LowerBounds/DeficitOne.lean`),
- `SuperpermLowerBounds.lemma_Z` (`LowerBounds/LemmaZ.lean`),

and translating through `SuperpermBridge.hunter_le_ssuper_iff` to `Almanac.IsSuperpermutation`:

1. `superperm_boundB_unconditional`: `boundB k ≤ Hunter.Ssuper k` for all `k ≥ 7`.
2. `covers_length_ge_boundB`: `∀ w : List (Fin k), Covers w → boundB k ≤ w.length` for all `k ≥ 7`.
3. `lower_bound_from_7_halfar_B`: `Almanac.LowerBoundFrom 7 expr_halfar_B` (Almanac `#9`),
   where `expr_halfar_B` is `n! + (n - 1)! + (n - 2)! + n - 3 + 2 * ((n - 2)! - (n - 2)) / (n^2 - 4n + 1)`.
4. `asymptotic_lower_c4_2`: `Almanac.AsymptoticLowerAt 4 2` (`c_4 ≥ 2` at the `(n - 4)!` scale).
5. Concrete values `lower_bound_7_halfar_B` through `lower_bound_14_halfar_B` in `Almanac.LowerBoundAt`.
-/

namespace Superperm.Asymptotic.HalfarKernel

open SuperpermLowerBounds SuperpermBridge SuperpermutationBounds

/-- Discharges `G5Statement k` unconditionally for all `k ≥ 7`. -/
theorem g5_holds {k : ℕ} (hk : 7 ≤ k) : G5Statement k :=
  fun _ hp _ _ _ partition => partition_unit_after_full_next_large (by omega : 5 ≤ k) hp partition

/-- Discharges `ZStatement k` unconditionally for all `k ≥ 5`. -/
theorem z_holds {k : ℕ} (hk : 5 ≤ k) : ZStatement k :=
  fun _ hP _ hred s hsEnd hzero hmu => lemma_Z hk hP hred s hsEnd hzero hmu

/-- **Unconditional Theorem B (Halfar lower bound)** for `Hunter.Ssuper k`, all `k ≥ 7`. -/
theorem superperm_boundB_unconditional {k : ℕ} (hk : 7 ≤ k) :
    boundB k ≤ Hunter.Ssuper k :=
  superperm_boundB_of hk (g5_holds hk) (z_holds (by omega))

/-- **Unconditional Theorem B** for covering words `List (Fin k)`, all `k ≥ 7`. -/
theorem covers_length_ge_boundB {k : ℕ} (hk : 7 ≤ k) :
    ∀ w : List (Fin k), Covers w → boundB k ≤ w.length :=
  (hunter_le_ssuper_iff (by omega)).mp (superperm_boundB_unconditional hk)

/-- Any word satisfying `Almanac.IsSuperpermutation n w` satisfies `SuperpermutationBounds.Covers w`. -/
theorem covers_of_almanac {n : ℕ} {w : Almanac.Word n}
    (hw : Almanac.IsSuperpermutation n w) : Covers w := by
  intro p hlen hnd
  obtain ⟨u, v, huv⟩ := hw p hnd hlen
  exact ⟨u, v, huv.symm⟩

/-- **Unconditional Theorem B** for `Almanac.IsSuperpermutation n w`, all `n ≥ 7`. -/
theorem almanac_length_ge_boundB {n : ℕ} (hn : 7 ≤ n) {w : Almanac.Word n}
    (hw : Almanac.IsSuperpermutation n w) : boundB n ≤ w.length :=
  covers_length_ge_boundB hn w (covers_of_almanac hw)

/-- The canonical Halfar `#9` formula in `Almanac.Expr`:
`n! + (n - 1)! + (n - 2)! + n - 3 + 2 * ((n - 2)! - (n - 2)) / (n^2 - 4n + 1)`. -/
def expr_halfar_B : Almanac.Expr :=
  .add
    (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) .var) (.const 3))
    (.div
      (.mul (.const 2) (.sub (.fact 2) (.sub .var (.const 2))))
      (.add (.sub (.pow 2) (.mul (.const 4) .var)) (.const 1)))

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

/-- Evaluation of `expr_halfar_B` equals the natural rational expression for all `n ≥ 7`. -/
theorem expr_halfar_B_eval_eq {n : ℕ} (hn : 7 ≤ n) :
    expr_halfar_B.eval n =
      (hpv n : ℚ) +
        (2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2))) /
          ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) := by
  have hfac0 : Almanac.fact (n - 0) = n.factorial := by
    simpa using Superperm.SmallN.AlmanacLinks.almanac_fact_eq n
  have hfac1 : Almanac.fact (n - 1) = (n - 1).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 1)
  have hfac2 : Almanac.fact (n - 2) = (n - 2).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 2)
  have hbase_ge3 : 3 ≤ n.factorial + (n - 1).factorial + (n - 2).factorial + n := by omega
  have hhpv : (hpv n : ℚ) =
      (n.factorial : ℚ) + ((n - 1).factorial : ℚ) + ((n - 2).factorial : ℚ) + (n : ℚ) - 3 := by
    unfold hpv
    rw [Nat.cast_sub hbase_ge3]
    push_cast
    rfl
  change
    ((Almanac.fact (n - 0) : ℕ) : ℚ) +
      ((Almanac.fact (n - 1) : ℕ) : ℚ) +
      ((Almanac.fact (n - 2) : ℕ) : ℚ) +
      (n : ℚ) - (3 : ℚ) +
      ((2 : ℚ) * (((Almanac.fact (n - 2) : ℕ) : ℚ) - ((n : ℚ) - (2 : ℚ)))) /
        ((n : ℚ) ^ 2 - (4 : ℚ) * (n : ℚ) + (1 : ℚ)) = _
  rw [hfac0, hfac1, hfac2, hhpv, sq]

/-- For every `n ≥ 7`, the continuous Halfar formula is at most the integer ceiling `boundB n`. -/
theorem expr_halfar_B_le_boundB {n : ℕ} (hn : 7 ≤ n) :
    expr_halfar_B.eval n ≤ (boundB n : ℚ) := by
  rw [expr_halfar_B_eval_eq hn]
  unfold boundB
  have hT : n - 2 ≤ (n - 2).factorial := Nat.self_le_factorial _
  have h4n : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  have hd_pos : 0 < n * n - 4 * n + 1 := Nat.succ_pos _
  have hA_cast :
      ((2 * ((n - 2).factorial - (n - 2)) : ℕ) : ℚ) =
        2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2)) := by
    rw [Nat.cast_mul, Nat.cast_sub hT, Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    rfl
  have hd_cast :
      ((n * n - 4 * n + 1 : ℕ) : ℚ) = (n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub h4n]
    push_cast
    rfl
  have hceil := div_rat_le_ceil_nat (A := 2 * ((n - 2).factorial - (n - 2))) hd_pos
  rw [hA_cast, hd_cast] at hceil
  rw [Nat.cast_add]
  linarith

/-- **Halfar `#9` Lower Bound for all `n ≥ 7`** in canonical `Almanac.LowerBoundFrom` form. -/
theorem lower_bound_from_7_halfar_B : Almanac.LowerBoundFrom 7 expr_halfar_B := by
  intro n hn w hw
  have h1 : expr_halfar_B.eval n ≤ (boundB n : ℚ) := expr_halfar_B_le_boundB hn
  have h2 : (boundB n : ℚ) ≤ (w.length : ℚ) := by
    exact_mod_cast almanac_length_ge_boundB hn hw
  exact h1.trans h2

/-- Helper: `(n - 2)! = (n - 2) * (n - 3) * (n - 4)!` in `ℚ` for `n ≥ 4`. -/
private theorem fact_nm2_eq_quad_mul_nm4 {n : ℕ} (hn : 4 ≤ n) :
    ((n - 2).factorial : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n - 4).factorial : ℚ) := by
  have h1 : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
    have := Nat.mul_factorial_pred (n := n - 2) (by omega)
    rw [show n - 2 - 1 = n - 3 by omega] at this
    exact this.symm
  have h2 : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
    have := Nat.mul_factorial_pred (n := n - 3) (by omega)
    rw [show n - 3 - 1 = n - 4 by omega] at this
    exact this.symm
  rw [h1, h2]
  have hc2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; rfl
  have hc3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; rfl
  push_cast
  rw [hc2, hc3]
  ring

/-- **Asymptotic Lower Bound `c_4 ≥ 2`** at the `(n - 4)!` scale in canonical `Almanac.AsymptoticLowerAt` form.
Derived directly from `lower_bound_from_7_halfar_B`. -/
theorem asymptotic_lower_c4_2 : Almanac.AsymptoticLowerAt 4 2 := by
  intro ε hε
  refine ⟨max 7 (2 * ε.den), ?_⟩
  intro n hn w hw
  have hn7 : 7 ≤ n := (le_max_left _ _).trans hn
  have hnM : 2 * ε.den ≤ n := (le_max_right _ _).trans hn
  have hhalf := lower_bound_from_7_halfar_B n hn7 w hw
  rw [expr_halfar_B_eval_eq hn7] at hhalf
  have hfac0 : Almanac.fact n = n.factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq n
  have hfac1 : Almanac.fact (n - 1) = (n - 1).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 1)
  have hfac2 : Almanac.fact (n - 2) = (n - 2).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 2)
  have hfac4 : Almanac.fact (n - 4) = (n - 4).factorial :=
    Superperm.SmallN.AlmanacLinks.almanac_fact_eq (n - 4)
  have hbase_ge3 : 3 ≤ n.factorial + (n - 1).factorial + (n - 2).factorial + n := by omega
  have hhpv : (hpv n : ℚ) =
      (n.factorial : ℚ) + ((n - 1).factorial : ℚ) + ((n - 2).factorial : ℚ) + (n : ℚ) - 3 := by
    unfold hpv
    rw [Nat.cast_sub hbase_ge3]
    push_cast
    rfl
  -- Show `(2 : ℚ) ≤ ε * (n : ℚ)` using `ε * ε.den = ε.num ≥ 1`.
  have hnum_pos : (1 : ℤ) ≤ ε.num := by
    have hp : (0 : ℤ) < ε.num := Rat.num_pos.mpr hε
    omega
  have hε_den : ε * (ε.den : ℚ) = (ε.num : ℚ) := Rat.mul_den_eq_num ε
  have hε_mul_2den : (2 : ℚ) ≤ ε * ((2 * ε.den : ℕ) : ℚ) := by
    have h1 : (1 : ℚ) ≤ (ε.num : ℚ) := by exact_mod_cast hnum_pos
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith [hε_den]
  have hεn : (2 : ℚ) ≤ ε * (n : ℚ) := by
    have hnMQ : ((2 * ε.den : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnM
    have hmul : ε * ((2 * ε.den : ℕ) : ℚ) ≤ ε * (n : ℚ) :=
      mul_le_mul_of_nonneg_left hnMQ hε.le
    exact hε_mul_2den.trans hmul
  -- Show `2 * (n - 5) ≤ ε * (n^2 - 4n + 1)` and `2 * (n - 2) ≤ (n - 3) * (n^2 - 4n + 1)`.
  have hnQ : (7 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn7
  have hd_pos : (0 : ℚ) < (n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1 := by nlinarith
  have hf4_nn : (0 : ℚ) ≤ ((n - 4).factorial : ℚ) := by positivity
  have hcoeff : 2 * ((n : ℚ) - 5) ≤ ε * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) := by
    have h1 : 2 * ((n : ℚ) - 5) ≤ ε * (n : ℚ) * ((n : ℚ) - 5) :=
      mul_le_mul_of_nonneg_right hεn (by linarith)
    have h2 : (n : ℚ) * ((n : ℚ) - 5) ≤ (n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1 := by nlinarith
    have h3 : ε * ((n : ℚ) * ((n : ℚ) - 5)) ≤ ε * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) :=
      mul_le_mul_of_nonneg_left h2 hε.le
    linarith
  have hlin : 2 * ((n : ℚ) - 2) ≤ ((n : ℚ) - 3) * ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) := by
    nlinarith
  have hkey :
      (2 - ε) * ((n - 4).factorial : ℚ) ≤
        ((n : ℚ) - 3) +
          (2 * (((n - 2).factorial : ℚ) - ((n : ℚ) - 2))) /
            ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) := by
    rw [fact_nm2_eq_quad_mul_nm4 (by omega : 4 ≤ n)]
    have hmul :
        ((2 - ε) * ((n - 4).factorial : ℚ) - ((n : ℚ) - 3)) *
          ((n : ℚ) * (n : ℚ) - 4 * (n : ℚ) + 1) ≤
          2 * (((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n - 4).factorial : ℚ) - ((n : ℚ) - 2)) := by
      have hm := mul_nonneg (sub_nonneg.mpr hcoeff) hf4_nn
      nlinarith
    have hdiv := (le_div_iff₀ hd_pos).mpr hmul
    linarith
  unfold Almanac.asymptoticFormAt
  rw [hfac0, hfac1, hfac2, hfac4]
  rw [hhpv] at hhalf
  linarith

/-- Concrete Halfar numerical bounds for `n = 7, …, 14`. -/
theorem lower_bound_7_halfar_B : Almanac.LowerBoundAt 7 5895 := by
  intro w hw
  exact (by decide : boundB 7 = 5895) ▸ almanac_length_ge_boundB (by norm_num) hw

theorem lower_bound_8_halfar_B : Almanac.LowerBoundAt 8 46129 := by
  intro w hw
  exact (by decide : boundB 8 = 46129) ▸ almanac_length_ge_boundB (by norm_num) hw

theorem lower_bound_9_halfar_B : Almanac.LowerBoundAt 9 408465 := by
  intro w hw
  exact (by decide : boundB 9 = 408465) ▸ almanac_length_ge_boundB (by norm_num) hw

theorem lower_bound_10_halfar_B : Almanac.LowerBoundAt 10 4033329 := by
  intro w hw
  exact (by decide : boundB 10 = 4033329) ▸ almanac_length_ge_boundB (by norm_num) hw

theorem lower_bound_11_halfar_B : Almanac.LowerBoundAt 11 43917793 := by
  intro w hw
  exact (by decide : boundB 11 = 43917793) ▸ almanac_length_ge_boundB (by norm_num) hw

theorem lower_bound_12_halfar_B : Almanac.LowerBoundAt 12 522622030 := by
  intro w hw
  exact (by decide : boundB 12 = 522622030) ▸ almanac_length_ge_boundB (by norm_num) hw

theorem lower_bound_13_halfar_B : Almanac.LowerBoundAt 13 6746615766 := by
  intro w hw
  exact (by decide : boundB 13 = 6746615766) ▸ almanac_length_ge_boundB (by norm_num) hw

theorem lower_bound_14_halfar_B : Almanac.LowerBoundAt 14 93891107960 := by
  intro w hw
  exact (by decide : boundB 14 = 93891107960) ▸ almanac_length_ge_boundB (by norm_num) hw

end Superperm.Asymptotic.HalfarKernel

#print axioms Superperm.Asymptotic.HalfarKernel.superperm_boundB_unconditional
#print axioms Superperm.Asymptotic.HalfarKernel.covers_length_ge_boundB
#print axioms Superperm.Asymptotic.HalfarKernel.lower_bound_from_7_halfar_B
#print axioms Superperm.Asymptotic.HalfarKernel.asymptotic_lower_c4_2
