import Gln.GaussianModel.SteinbergForms.Local.TorusColumns
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.Defs

noncomputable section
namespace SteinbergForms.Local
open Maass SteinbergRankThree SteinbergRankThree.Half Filter Set Topology
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] (σ : Scale) {n : ℕ} {H Δ : Type} [Group H] [TopologicalSpace H] [Group Δ] (A : Type) (toH : Δ →* H) (mat : Δ →* GL (Fin n) ℚ_[ℓ])

structure Sections where
  R : Type
  [fintype : Fintype R]
  dim (g : H) (w : ℝ) (k : ℕ) : σ → ℕ
  fn (g : H) (w : ℝ) (k : ℕ) (a : A) (i : σ) : Fin (dim g w k i) → Pt (Ix n R) → ℂ_[ℓ]
  [hasChart (g w k) : HasChart fun i => Fin (dim g w k i)]
  isSystem (g w k a) : IsSystem k (fn g w k a)
  cong_div : ∀ ε > 0, ∃ h > 0, ∀ {J : Type} [Finite J] (site : J → A), ∀ᶠ u in 𝓝 (1 : H), ∀ (g δ) {w w' : ℝ}, 0 < w → w ≤ (1 + h) * w' → w' ≤ (1 + h) * w →
    ∀ {k k' U U'} {C K c : ℝ} {ν ν' : J → ℝ} {ρ ρ' : J → σ → Type} {a : ∀ j i, Matrix (ρ j i) _ Cl} {a' : ∀ j i, Matrix (ρ' j i) _ Cl}, 1 ≤ C → 1 ≤ c →
    (∀ j, Reads (columns R U) C K (ν j) (fn g w k (site j)) (a j)) → (∀ j, Reads (columns R U') C K (ν' j) (fn (toH δ * g * u) w' k' (site j)) (a' j)) →
    (∀ s ∈ Icc (2 * c * C) K, Periodic k' (U' s) ∧ (∃ r < 1, ∀ x ∈ U' s, ‖x‖ ≤ r) ∧ U' s ⊆ act (mat δ).1 '' U (s / c - C)) →
    ∀ {M θ : ℝ}, 0 < θ → θ + 6 * M * C ≤ K → (∀ j, ν' j ≤ 0 ∨ ν j ≤ M ∧ ν' j ≤ M ∧ θ + 6 * M * C ≤ (ν j / c - ν' j) * K) → Cong θ (6 * M * C) ε a a'
  far (g w k a) (b : GL (Fin n) ℚ_[ℓ]) (o) {r : ℝ} (ν : ℝ) : 0 < r → (∀ i j, ‖b⁻¹.1 i j‖ ≤ ℓ ^ k) →
    ∃ (ρ : σ → ℕ) (m : ∀ i, Matrix (Fin (ρ i)) _ Cl), ∀ C ≥ 2, ∀ K, Reads (columns R (farTube b.1 o r)) C K ν (fn g w k a) m

attribute [instance] Sections.fintype Sections.hasChart

variable {σ A toH mat} in
theorem Sections.cong (S : Sections σ A toH mat) : ∀ ε > 0, ∃ h > 0, ∀ {J : Type} [Finite J] (site : J → A), ∀ᶠ u in 𝓝 (1 : H), ∀ (g δ) {w w' : ℝ}, 0 < w → w ≤ (1 + h) * w' → w' ≤ (1 + h) * w →
    ∀ {k k' U U'} {C K : ℝ} {ν ν' : J → ℝ} {ρ ρ' : J → σ → Type} {a : ∀ j i, Matrix (ρ j i) _ Cl} {a' : ∀ j i, Matrix (ρ' j i) _ Cl}, 1 ≤ C →
    (∀ j, Reads (columns S.R U) C K (ν j) (S.fn g w k (site j)) (a j)) → (∀ j, Reads (columns S.R U') C K (ν' j) (S.fn (toH δ * g * u) w' k' (site j)) (a' j)) →
    (∀ s ∈ Icc (2 * C) K, Periodic k' (U' s) ∧ (∃ r < 1, ∀ x ∈ U' s, ‖x‖ ≤ r) ∧ U' s ⊆ act (mat δ).1 '' U (s - C)) →
    ∀ {M θ : ℝ}, 0 < θ → θ + 6 * M * C ≤ K → (∀ j, ν' j ≤ 0 ∨ ν j ≤ M ∧ ν' j ≤ M ∧ θ + 6 * M * C ≤ (ν j - ν' j) * K) → Cong θ (6 * M * C) ε a a' := fun ε p =>
  (S.cong_div ε p).imp fun _ => .imp_right fun h _ _ s => (h s).mono fun _ h g δ _ _ p l l' _ _ _ _ _ _ _ _ _ _ _ _ c r r' u _ _ t k o =>
    h g δ p l l' c le_rfl r r' (by simpa only [mul_one, div_one] using u) t k (by simpa only [div_one] using o)

end SteinbergForms.Local
