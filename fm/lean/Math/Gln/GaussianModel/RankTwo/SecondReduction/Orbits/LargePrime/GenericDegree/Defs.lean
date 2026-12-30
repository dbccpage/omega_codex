import Gln.GaussianModel.RankTwo.GenericSurface.Degree.MeanDegree
import Gln.GaussianModel.RankTwo.Points.Line.Defs

namespace RankTwoForms.Integers.Orbits.Sharp
open GaussianFoundations Maass Lattices Planes Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

def FareyBound (Y : Rules W) : Prop := ∀ M η : ℝ, 0 < η → ∀ᶠ Λ : ℝ in atTop, ∀ (f : Degree.Family Y Unit) (d : ℝ),
  (∀ B, ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, f.tilt Λ B l ζ ≤ d) → ∀ s : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ A : ℝ in atTop, ∀ᶠ q : RayPrime in cofinite,
    ∃ Z : Finset Qbar, M * q.1 ≤ #Z * ε ∧ ∀ k, size k ≤ s → ∀ {Q : Width τ} [Q.Linear] (Φ : Planes.Frame W Q), Q.scale = q.1 → (∀ P, On Φ.sitesᶜ (f.val P)) →
      ∀ (κ : Type) [Finite κ], ∀ v ∈ Set.Icc 0 M, Points.Line.rankOn Φ.toActs κ v ⊤ (fun z => f.val ⟨k * dil (.real A / q.leg), q.leg, 1, z⟩) Z id
        (fun _ => ε / q.1) ≤ f.corank * v + d + η

end RankTwoForms.Integers.Orbits.Sharp
