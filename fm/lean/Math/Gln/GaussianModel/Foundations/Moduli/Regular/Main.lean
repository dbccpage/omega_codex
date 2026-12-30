import Gln.GaussianModel.Foundations.Moduli.Regular.LeadingTerms
import Gln.GaussianModel.Foundations.Moduli.Regular.ChineseRemainder

namespace GaussianFoundations.Moduli
open Regular

instance {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) : Regularity c where
  thin_layer := thin_layer c.toCurve
  thin_layer_leg := thin_layer_leg c.toCurve
  map_K_T r _ := map_K_inf_T r
  map_Γ_K_T r _ l _ _ := map_Γ_K_T r l
  map_K_sup r _ _ := map_K_sup r
  two_legs M _ := two_legs M
  leading_one := leading_one
  leading_Γ r _ l _ _ _ _ _ := leading_Γ r l
  leading_two w₁ w₃ _ := leading_two w₁ w₃
  exists_bound_on_jumps := exists_bound_on_jumps c

end GaussianFoundations.Moduli
