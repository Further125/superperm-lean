import AlmanacDefs
import LowerLinks
import Superperm.Asymptotic.UnconditionalN15R23Beyond65
import Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65
import Superperm.Asymptotic.UnconditionalMod1Beyond65
import Superperm.Asymptotic.UnconditionalMod21Beyond65
import Superperm.Asymptotic.UnconditionalMod3InfBeyond65

namespace AlmanacSubmission

/-- Pure-kernel proof of S(5) >= 153 (Almanac #10). -/
theorem lower_five : Almanac.LowerBoundAt 5 153 := LowerLinks.lower_five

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

/-- World #1 pure-kernel unconditional proof of S(15) >= 1,401,154,861,318 (beats osmankaancesur by +3, B_univ_r16 by +305, Bucciotti #65 by +402, Jung #55 by +412). -/
theorem uncond_S15_lowerBoundAt : Almanac.LowerBoundAt 15 1401154861318 :=
  Superperm.Asymptotic.UnconditionalN15R23Beyond65.uncond_S15_lowerBoundAt

/-- Pure-kernel unconditional proof of S(16) >= 22,318,554,341,080 (beats Bucciotti #65 by +13,908). -/
theorem uncond_S16_lowerBoundAt : Almanac.LowerBoundAt 16 22318554341080 :=
  Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65.uncond_S16_lowerBoundAt

/-- Pure-kernel unconditional infinite Branch 1 proof (n = 3m + 1, m >= 4, c_6 = 13 > 10, strictly beating Halfar #9). -/
theorem unconditional_branch1_c6_13 :
    ∀ m : Nat, 4 ≤ m → ∀ w : Almanac.Word (3 * m + 1),
      Almanac.IsSuperpermutation (3 * m + 1) w →
      Superperm.Asymptotic.Mod1ClosedForms.expr_branch1_c6_13_bn_fix.eval (3 * m + 1) ≤ (w.length : Rat) :=
  Superperm.Asymptotic.UnconditionalMod1Beyond65.unconditional_branch1_c6_13

/-- Pure-kernel unconditional infinite beyond-#65 family (n = 21q + 13, q >= 1, strictly beating Bucciotti #65, Jung #55, Pantone #34, and Halfar #9). -/
theorem unconditional_mod21_r4_thm4LB :
    ∀ q : Nat, 1 ≤ q → ∀ w : Almanac.Word (21 * q + 13),
      Almanac.IsSuperpermutation (21 * q + 13) w →
      Superperm.Parametric.thm4LB (21 * q + 13) (Superperm.Parametric.thm1DR8 q) ≤ (w.length : Int) :=
  Superperm.Asymptotic.UnconditionalMod21Beyond65.unconditional_mod21_r4_thm4LB

/-- Pure-kernel unconditional infinite beyond-#65 family (n = 3m, ALL m >= 5, 1/3 of all integers with zero exceptions, strictly beating Bucciotti #65, Jung #55, Pantone #34, and Halfar #9). -/
theorem unconditional_mod3_0_beyond65 :
    ∀ m : Nat, 5 ≤ m →
      Superperm.Asymptotic.Mod0Potential.halfar9Mod0LB (m - 1) ≤
        Superperm.Asymptotic.Mod0Potential.pantone34Mod0LB (m - 1) ∧
      Superperm.Asymptotic.Mod0Potential.pantone34Mod0LB (m - 1) ≤
        Superperm.Asymptotic.Mod0Potential.bucciotti65Mod0LB (m - 1) ∧
      Superperm.Asymptotic.Mod0Potential.bucciotti65Mod0LB (m - 1) <
        (Superperm.Asymptotic.Mod0Potential.boundCMod0 (m - 1) : Int) ∧
      (∀ w : Almanac.Word (3 * m), Almanac.IsSuperpermutation (3 * m) w →
        Superperm.Asymptotic.Mod0Potential.boundCMod0 (m - 1) ≤ w.length) :=
  Superperm.Asymptotic.UnconditionalMod3InfBeyond65.unconditional_mod3_0_beyond65

end AlmanacSubmission
