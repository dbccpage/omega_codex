import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs
import Gln.GaussianModel.RankTwo.Planes.Defs

namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations Maass

variable {τ : Scale} {L K : Lin} [World L] [Sheaves L] [Places L] [Tensor K] [ValuedField K]

def IsPlace (W : AllFields τ L) (p : RayPrime) (v : L.Place) (x : GaussianFoundations.Galois.Point L K) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] ⦃θ : ℝ⦄ (f : Mat ι κ) (X : L.Sub ι), 0 < θ → ValuedField.test θ f (x X) = testAt (Planes.power W p 1) v θ f X

end RankTwoForms.Integers.Orbits.Galois
