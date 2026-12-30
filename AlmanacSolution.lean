import AlmanacDefs
import LowerLinks

namespace AlmanacSubmission

/-- Pure-kernel proof of S(5) >= 153 (Almanac #10). -/
theorem lower_five : Almanac.LowerBoundAt 5 153 := LowerLinks.lower_five

/-- Pure-kernel unconditional proof of S(8) >= 46,134. -/
theorem lower_eight_46134 : Almanac.LowerBoundAt 8 46134 := LowerLinks.lower_eight_46134

/-- Pure-kernel proof of Houston's 4chan + 1 bound for n >= 5 (Almanac #4). -/
theorem houston_plus_one :
    Almanac.LowerBoundFrom 5 (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 2)) :=
  LowerLinks.houston_plus_one

/-- Pure-kernel proof of the universal 4chan bound for n >= 2 (Almanac #3). -/
theorem fourchan_bound :
    Almanac.LowerBoundFrom 2 (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) (.var)) (.const 3)) :=
  LowerLinks.fourchan_bound

/-- Pure-kernel unconditional proof of Halfar's bound for n >= 7 (Almanac #9). -/
theorem lower_bound_from_7_halfar_B :
    Almanac.LowerBoundFrom 7
      (.add
        (.sub (.add (.add (.add (.fact 0) (.fact 1)) (.fact 2)) .var) (.const 3))
        (.div
          (.mul (.const 2) (.sub (.fact 2) (.sub .var (.const 2))))
          (.add (.sub (.pow 2) (.mul (.const 4) .var)) (.const 1)))) :=
  LowerLinks.lower_bound_from_7_halfar_B

/-- Pure-kernel unconditional proof of c_4 >= 2 at the (n - 4)! scale. -/
theorem asymptotic_lower_c4_2 : Almanac.AsymptoticLowerAt 4 2 := LowerLinks.asymptotic_lower_c4_2

end AlmanacSubmission
