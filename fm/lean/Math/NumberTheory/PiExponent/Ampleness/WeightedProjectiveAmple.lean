import number_theory.pi_exponent.ampleness.ClosedAmpleRestriction
import number_theory.pi_exponent.ampleness.ProjectiveO1Ample
import number_theory.pi_exponent.geometry.WeightedProjectiveEmbedding

namespace OAI

noncomputable section

namespace PiExponent.WeightedCompactification

open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

variable {R ι σ : Type} [CommRing R]

theorem lineBundle_ample [IsDomain R] [Finite σ] [Nonempty σ] (a : σ → ι →₀ ℕ) :
    (lineBundle (R := R) a).IsAmple :=
  LineBundle.IsAmple.pullback_closedImmersion (ProjectiveO1.lineBundle (R := R) (σ := σ))
    ProjectiveO1.lineBundle_ample (projectiveMonomialMap a)

end PiExponent.WeightedCompactification

end

end OAI
