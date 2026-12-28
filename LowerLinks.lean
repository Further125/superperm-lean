import AlmanacDefs
import Superperm.SmallN.AlmanacLinks

/-!
# Top-level Linking Module for Superpermutation Almanac Submissions

Re-exports canonical `Almanac.*`-typed kernel-checked lower-bound theorems
for direct reference from `AlmanacSolution.lean`.
-/

namespace LowerLinks

/-- `S(5) ≥ 153` (Almanac `#10`, pure kernel proof). -/
theorem lower_five : Almanac.LowerBoundAt 5 153 :=
  Superperm.SmallN.AlmanacLinks.lower_five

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

end LowerLinks
