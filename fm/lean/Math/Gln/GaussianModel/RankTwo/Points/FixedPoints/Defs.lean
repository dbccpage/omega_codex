import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Means
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Lattices Planes ValuedField
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {α : Type} [Finite α]

def Far.testOf (F : Far W) (Y : Rules W) (p : α → Equiv.Perm Site) (m : α → Member) {θ} (X : (F.K.Red θ).Sub (Σ _ : α, Unit)) (z : F.Pt) : ℝ :=
  exc X (redMod θ (blockOf (F.value Y z) p m))

def FixedOn (Y : Rules W) (s : Set (Far W)) : Prop :=
  ∀ {α J : Type} [Finite α] [Finite J] (m : α → Member) (φ : J → Lattices.Lat → ℝ) {θ ε : ℝ}, (∀ j, Measurable (φ j)) → (∀ j, Bdd (φ j)) → 0 < θ → 0 < ε →
    ∃ ν : Weight G, ν.IsMean ∧ ν.IsFinite ∧ ∀ F ∈ s, ∀ (p j) (X : (F.K.Red θ).Sub (Σ _ : α, Unit)),
      |(F.w fun z => φ j (F.plane z) * F.testOf Y p m X z) - ν fun g => φ j g * F.testOf Y p m X fun _ => (g, 0)| ≤ ε

def HasFixed (Y : Rules W) : Prop := ∃ s ∈ typicalFar W, FixedOn Y s

end RankTwoForms.Points
