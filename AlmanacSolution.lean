import AlmanacDefs
import Superperm.Asymptotic.UnconditionalMod3InfBeyond65

namespace AlmanacSubmission

theorem unconditional_mod3_0_boundC : ∀ m : Nat, 5 ≤ m → ∀ w : Almanac.Word (3 * m), Almanac.IsSuperpermutation (3 * m) w → Superperm.Asymptotic.Mod0Potential.boundCMod0 (m - 1) ≤ w.length := Superperm.Asymptotic.UnconditionalMod3InfBeyond65.unconditional_mod3_0_boundC

end AlmanacSubmission
