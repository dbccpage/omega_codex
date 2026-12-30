import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Curves
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Example

namespace GaussianFoundations.SlidingFunctions.Elliptic

variable [Systems.Calculus] [Consequences.LFunctions] (c : Consequences.Choices) (purity : Purity) (law : SatoTate.Orthogonality)
include c purity law

theorem theorems : EllipticCurves.Theorems := fun K _ _ E _ =>
  let e := (IsAlgClosed.lift : K →ₐ[ℚ] Qbar).equivFieldRange.toRingEquiv
  have := NumberField.of_ringEquiv _ _ e
  holds c purity law E e

theorem firstExample : EllipticCurves.FirstExample := firstExample_of (theorems c purity law ℚ _)

end GaussianFoundations.SlidingFunctions.Elliptic
