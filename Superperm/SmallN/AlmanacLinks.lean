import AlmanacDefs
import Superperm.Common.SuperpermCore
import Superperm.Common.FourChanLB
import Superperm.SmallN.HoustonPlus1
import Mathlib.Data.Rat.Cast.Order

/-!
# Almanac Links for `Superperm.Common` and `Superperm.SmallN`

Connects our first-principles, zero-`sorry`, zero-`native_decide` superpermutation
lower bounds to the canonical `Almanac.*` definitions in `AlmanacDefs.lean`:

- `isSuperperm_of_almanac`: converts `Almanac.IsSuperpermutation n w` to `Superperm.Common.IsSuperperm n w`.
- `almanac_fact_eq`: proves `Almanac.fact k = k.factorial`.
- `lower_five`: `Almanac.LowerBoundAt 5 153` (Almanac target `#10`).
- `houston_plus_one`: `Almanac.LowerBoundFrom 5 (n! + (n-1)! + (n-2)! + n - 2)` (Almanac `#4`).
- `fourchan_bound`: `Almanac.LowerBoundFrom 2 (n! + (n-1)! + (n-2)! + n - 3)` (Almanac `#3`).
- `lower_three`: `Almanac.LowerBoundAt 3 9` (kept here only; not exported in `AlmanacSolution.lean`).
- `lower_four`: `Almanac.LowerBoundAt 4 33` (kept here only; not exported in `AlmanacSolution.lean`).
-/

namespace Superperm.SmallN.AlmanacLinks

/-- Any word satisfying `Almanac.IsSuperpermutation` satisfies `Superperm.Common.IsSuperperm`. -/
theorem isSuperperm_of_almanac (n : Nat) (w : Almanac.Word n)
    (h : Almanac.IsSuperpermutation n w) : Superperm.Common.IsSuperperm n w := by
  intro σ
  exact h (Superperm.Common.permList σ)
    (Superperm.Common.permList_nodup σ)
    (Superperm.Common.permList_length σ)

/-- `Almanac.fact` coincides with Mathlib's `Nat.factorial`. -/
theorem almanac_fact_eq : ∀ k : Nat, Almanac.fact k = k.factorial
  | 0 => rfl
  | k + 1 => by simp [Almanac.fact, Nat.factorial_succ, almanac_fact_eq k]

private theorem rat_bound_of_nat_sub {a b c : Nat} (hba : b ≤ a) (hle : a - b ≤ c) :
    (a : Rat) - (b : Rat) ≤ (c : Rat) := by
  have hcast : ((a - b : Nat) : Rat) ≤ (c : Rat) := by exact_mod_cast hle
  rwa [Nat.cast_sub hba] at hcast

/-- `S(3) ≥ 9` in the canonical `Almanac.LowerBoundAt` template (kept in `AlmanacLinks` only). -/
theorem lower_three : Almanac.LowerBoundAt 3 9 := by
  intro w hw
  exact Superperm.Common.exact_lb_n3 w (isSuperperm_of_almanac 3 w hw)

/-- `S(4) ≥ 33` in the canonical `Almanac.LowerBoundAt` template (kept in `AlmanacLinks` only). -/
theorem lower_four : Almanac.LowerBoundAt 4 33 := by
  intro w hw
  exact Superperm.Common.exact_lb_n4 w (isSuperperm_of_almanac 4 w hw)

/-- `S(5) ≥ 153` in the canonical `Almanac.LowerBoundAt` template (Almanac `#10`). -/
theorem lower_five : Almanac.LowerBoundAt 5 153 := by
  intro w hw
  exact Superperm.SmallN.exact_lb_n5 w (isSuperperm_of_almanac 5 w hw)

/-- Houston's universal `4chan + 1` bound for all `n ≥ 5` (Almanac `#4`). -/
theorem houston_plus_one :
    Almanac.LowerBoundFrom 5
      (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 2)) := by
  intro n hn w hw
  have hnat : n.factorial + (n - 1).factorial + (n - 2).factorial + n - 2 ≤ w.length :=
    Superperm.SmallN.houston_universal_plus1 n hn w (isSuperperm_of_almanac n w hw)
  have hba : 2 ≤ n.factorial + (n - 1).factorial + (n - 2).factorial + n := by omega
  have hsum_cast :
      (n.factorial : Rat) + ((n - 1).factorial : Rat) + ((n - 2).factorial : Rat) + (n : Rat) =
        ((n.factorial + (n - 1).factorial + (n - 2).factorial + n : Nat) : Rat) := by
    push_cast
    rfl
  change
    ((Almanac.fact (n - 0) : Nat) : Rat) +
      ((Almanac.fact (n - 1) : Nat) : Rat) +
      ((Almanac.fact (n - 2) : Nat) : Rat) +
      (n : Rat) - ((2 : Nat) : Rat) ≤ (w.length : Rat)
  simp only [Nat.sub_zero, almanac_fact_eq]
  rw [hsum_cast]
  exact rat_bound_of_nat_sub hba hnat

/-- The universal 4chan lower bound for all `n ≥ 2` (Almanac `#3`). -/
theorem fourchan_bound :
    Almanac.LowerBoundFrom 2
      (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 3)) := by
  intro n hn w hw
  have hnat : n.factorial + (n - 1).factorial + (n - 2).factorial + n - 3 ≤ w.length :=
    Superperm.Common.lb_4chan_universal n hn w (isSuperperm_of_almanac n w hw)
  have hfac : 1 ≤ n.factorial := Nat.factorial_pos n
  have hba : 3 ≤ n.factorial + (n - 1).factorial + (n - 2).factorial + n := by omega
  have hsum_cast :
      (n.factorial : Rat) + ((n - 1).factorial : Rat) + ((n - 2).factorial : Rat) + (n : Rat) =
        ((n.factorial + (n - 1).factorial + (n - 2).factorial + n : Nat) : Rat) := by
    push_cast
    rfl
  change
    ((Almanac.fact (n - 0) : Nat) : Rat) +
      ((Almanac.fact (n - 1) : Nat) : Rat) +
      ((Almanac.fact (n - 2) : Nat) : Rat) +
      (n : Rat) - ((3 : Nat) : Rat) ≤ (w.length : Rat)
  simp only [Nat.sub_zero, almanac_fact_eq]
  rw [hsum_cast]
  exact rat_bound_of_nat_sub hba hnat

end Superperm.SmallN.AlmanacLinks
