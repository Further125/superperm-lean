import AlmanacDefs
import Superperm.SmallN.AlmanacLinks
import Superperm.SmallN.N8Lower46134
import Superperm.Asymptotic.HalfarKernel

/-!
# Top-level Linking Module for Superpermutation Almanac Submissions

Re-exports canonical `Almanac.*`-typed kernel-checked lower-bound theorems
for direct reference from `AlmanacSolution.lean`.
-/

namespace LowerLinks

/-- `S(5) ≥ 153` (Almanac `#10`, pure kernel proof). -/
theorem lower_five : Almanac.LowerBoundAt 5 153 :=
  Superperm.SmallN.AlmanacLinks.lower_five

/-- `S(8) ≥ 46,134` (unconditional pure-kernel proof). -/
theorem lower_eight_46134 : Almanac.LowerBoundAt 8 46134 :=
  Superperm.SmallN.N8Lower46134.lower_eight_46134

/-- Houston's universal `4chan + 1` bound for all `n ≥ 5` (Almanac `#4`, pure kernel proof). -/
theorem houston_plus_one :
    Almanac.LowerBoundFrom 5
      (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 2)) :=
  Superperm.SmallN.AlmanacLinks.houston_plus_one

/-- Universal 4chan lower bound for all `n ≥ 2` (Almanac `#3`, pure kernel proof). -/
theorem fourchan_bound :
    Almanac.LowerBoundFrom 2
      (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 3)) :=
  Superperm.SmallN.AlmanacLinks.fourchan_bound

/-- Unconditional Halfar `#9` lower bound for all `n ≥ 7` (pure kernel proof). -/
theorem lower_bound_from_7_halfar_B :
    Almanac.LowerBoundFrom 7
      (.add
        (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) .var) (.const 3))
        (.div
          (.mul (.const 2) (.sub (.fact 2) (.sub .var (.const 2))))
          (.add (.sub (.pow 2) (.mul (.const 4) .var)) (.const 1)))) :=
  Superperm.Asymptotic.HalfarKernel.lower_bound_from_7_halfar_B

/-- Unconditional asymptotic lower bound `c_4 ≥ 2` at the `(n - 4)!` scale (pure kernel proof). -/
theorem asymptotic_lower_c4_2 : Almanac.AsymptoticLowerAt 4 2 :=
  Superperm.Asymptotic.HalfarKernel.asymptotic_lower_c4_2

end LowerLinks
