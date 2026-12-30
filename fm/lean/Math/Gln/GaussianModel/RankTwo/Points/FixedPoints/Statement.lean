import Gln.GaussianModel.RankTwo.Points.FixedPoints.Defs
import Gln.GaussianModel.RankTwo.Descent.Modules.FieldLimit

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes ValuedField Filter
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω]

def NetsOn (S : GenericSurface Ω) (Y : Rules W) (s : Set (Far W)) : Prop :=
  ∀ {J : Type} [Countable J] (φ : J → Lattices.Lat → ℝ), (∀ j, Measurable (φ j)) → (∀ j, Bdd (φ j)) → ∃ (n : ℕ → ℕ) (g : ∀ c, Fin (n c + 1) → G),
    TendsToType (Descent.inMean atTop fun c => .uniform (Fin (n c + 1))) (fun _ => .refl S.const) (fun x => S.value (g x.1 x.2)) S.member ∧
    ∀ {α : Type} [Finite α] (m : α → Member) (j), ∀ θ > 0, ∀ ε > 0, ∀ᶠ c in atTop, ∀ F ∈ s, ∀ (p) (X : (F.K.Red θ).Sub (Σ _ : α, Unit)),
      |(F.w fun z => φ j (F.plane z) * F.testOf Y p m X z) - Weight.uniform _ fun k => φ j (g c k) * F.testOf Y p m X fun _ => (g c k, 0)| ≤ ε

def HasNets (S : GenericSurface Ω) (Y : Rules W) : Prop := ∃ s ∈ typicalFar W, NetsOn S Y s

end RankTwoForms.Points
