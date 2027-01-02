import AlmanacDefs
import Superperm.Asymptotic.UnconditionalMod21Beyond65

namespace AlmanacSubmission

theorem unconditional_mod21_r4_thm4LB : ∀ q : Nat, 1 ≤ q → ∀ w : Almanac.Word (21 * q + 13), Almanac.IsSuperpermutation (21 * q + 13) w → Superperm.Parametric.thm4LB (21 * q + 13) (Superperm.Parametric.thm1DR8 q) ≤ (w.length : Int) := Superperm.Asymptotic.UnconditionalMod21Beyond65.unconditional_mod21_r4_thm4LB

end AlmanacSubmission
