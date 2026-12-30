import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Defs

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

noncomputable def leaves (E : Profile G) (Y A : Ω.Sub Unit) : ℝ := exc ⊤ A - v.acts E Y A

def Isotropic : Prop := ∀ {t T b : ℝ}, 0 < t → t < T → (t / T) ^ 2 < b → ∃ c > 0, ∀ {R : Set Site} {Y A Y' A' : Ω.Sub Unit} {ρ : ℝ},
  v.field Y → v.field A → v.field Y' → v.field A' → On R Y → On R A → On Rᶜ Y' → On Rᶜ A' → 0 < ρ → (∃ᶠ E in plateau G t, ρ ≤ v.acts E Y A) →
    ∀ ε > 0, ∃ u : G, ∀ᶠ E in plateau G T, v.leaves E (v.act u Y ⊔ Y') (v.act u A ⊔ A') ≤
      exc ⊤ A * v.leaves E Y' A' - c * ρ * (v.leaves E Y' A' - b * exc ⊤ A') + ε

def AddsOrders : Prop := ∃ C : ℕ, ∀ {s t t' T ρ ρ' : ℝ} {R : Set Site} {Y A Y' A' : Ω.Sub Unit}, 0 < s → s ≤ t → s ≤ t' → t + t' + s ≤ T →
  v.field Y → v.field A → v.field Y' → v.field A' → On R Y → On R A → On Rᶜ Y' → On Rᶜ A' → 0 < ρ → 0 < ρ' →
    (∃ᶠ E in plateau G t, ρ ≤ v.acts E Y A) → (∃ᶠ E in plateau G t', ρ' ≤ v.acts E Y' A') →
      ∃ u : G, ∃ᶠ E in plateau G T, (s / T) ^ C * ρ * ρ' ≤ v.acts E (v.act u Y ⊓ Y') (v.act u A ⊔ A')

end SteinbergRankThree.Surface.Var
