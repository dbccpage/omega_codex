import Gln.Motives.AbelianVarieties.Shtukas.Theta.GaussianFlags.CoefficientBox
import Gln.Motives.AbelianVarieties.Shtukas.Theta.GaussianFlags.Average
open scoped FiniteCoverTheory.Flags

namespace ShtukaTheory.Theta

instance steps [HeightAverageLaws] (W : HeightedPlaceSystem) : Steps W where
  sameAt := GaussianFlags.sameAt
  same := GaussianFlags.same
  oppAt := GaussianFlags.oppAt
  light := GaussianFlags.light
  average a b c d := have h := GaussianFlags.Setting.mk a b c d; ⟨h.hasLaw, h.light, h.sameAt, fun _ _ p _ => h.gap_le p⟩
  law Y := (GaussianFlags.anti Y).law Y.var_pos
  law_betti := GaussianFlags.law_betti
  law_bigΛ _ _ _ := GaussianFlags.law_bigΛ
  nearly_oppAt Y _ _ _ := GaussianFlags.nearly_oppAt Y
  large Y _ := GaussianFlags.large Y
  actEquiv_congr Y _ _ _ := GaussianFlags.actEquiv_congr Y
  slope := GaussianFlags.slope

end ShtukaTheory.Theta
