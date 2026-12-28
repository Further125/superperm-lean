import AlmanacDefs
import LowerLinks

namespace AlmanacSubmission

/-- Pure-kernel proof of S(5) ≥ 153 (Almanac #10). -/
theorem lower_five : Almanac.LowerBoundAt 5 153 := LowerLinks.lower_five

/-- Pure-kernel proof of Houston's 4chan + 1 bound for n ≥ 5 (Almanac #4). -/
theorem houston_plus_one :
    Almanac.LowerBoundFrom 5 (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 2)) :=
  LowerLinks.houston_plus_one

/-- Pure-kernel proof of the universal 4chan bound for n ≥ 2 (Almanac #3). -/
theorem fourchan_bound :
    Almanac.LowerBoundFrom 2 (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 3)) :=
  LowerLinks.fourchan_bound

end AlmanacSubmission
