import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.SmallOrderOperators
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Defs

namespace RankTwoForms.Planes.Acts
open Polynomial

theorem coeff_rat_cut {R : Type} [CommRing R] {p : R[X]} {k n} (l : n < k) : (p %ₘ X ^ k).coeff n = p.coeff n := by
  simp [modByMonic_eq_sub_mul_div, coeff_X_pow_mul', l.not_ge]

end RankTwoForms.Planes.Acts
