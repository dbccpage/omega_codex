import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.SlowGrowthDiagonals
import Gln.GaussianModel.RankTwo.Points.Legs.CanonicalQuadrics

namespace RankTwoForms.Same
open GaussianFoundations Maass Planes Points Descent Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}
  {Y : Coordinate W} (R : S.Realises Y) {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] (φ : Lattices.Lat → ℝ)

structure HasNear : Prop where
  shallow : ∃ s ∈ typicalFar W, ∀ (P : Arithmetic.Path W) (B : P.Chosen R (Canonical R)), P.toFar ∈ s → ∃ η, Descent.IsNear B.shallow.coeff.id.spec φ η
  deep {t d} : Arithmetic.Depths t d → ∃ s ∈ typicalFar W, ∃ u ∈ Lift.Near.usual Θ t,
    ∀ (P : Arithmetic.Path W) (B : P.Chosen R (Canonical R)) (n : P.I → ℕ) (A : B.Residue Q (d ∘ n)),
      P.toFar ∈ s → Tendsto n P.𝒰 atTop → (∀ᶠ i in P.𝒰, (n i, P.x i) ∈ u) → ∃ η, Descent.IsNear A.spec φ η

end RankTwoForms.Same
