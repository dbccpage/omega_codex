import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.XiFunction
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.NarrowProfileEnergy

namespace GaussianFoundations.Zeros

theorem riemann (rh : RiemannHypothesis) : Riemann where
  summable := by simpa using (Zeta.formula rh).sparse.summable
  centre := by_contra fun h => Zeta.zeta_ne_zero one_half_pos (by simpa using apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
  explicit := Zeta.explicit (Zeta.formula rh)
  narrow := Zeta.narrow (Zeta.formula rh)

end GaussianFoundations.Zeros
