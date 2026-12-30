import Gln.Reciprocity.FontaineMazur.Cover.Point

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K]

structure IsBump (D : Pt K → ℝ) : Prop where
  nonneg : 0 ≤ D
  continuous : Continuous D
  hasCompactSupport : HasCompactSupport D

variable (K) in
def thin : Filter (Pt K → ℝ) where
  sets := {s | ∃ r > 0, ∀ χ, IsBump χ → 0 < deg χ → (∀ x, χ x ≠ 0 → dist x 1 < r) → ∀ᶠ t : ℝ in 𝓝[>] 0, t • χ ∈ s}
  univ_sets := ⟨1, one_pos, by simp⟩
  sets_of_superset := fun ⟨r, pos, h⟩ le => ⟨r, pos, fun χ a b c => (h χ a b c).mono fun _ h => le h⟩
  inter_sets := fun ⟨r, pos, h⟩ ⟨r', pos', h'⟩ => ⟨min r r', lt_min pos pos', fun χ a b c =>
    (h χ a b fun x hx => (lt_min_iff.1 (c x hx)).1).and (h' χ a b fun x hx => (lt_min_iff.1 (c x hx)).2)⟩

theorem eventually_thin {p : (Pt K → ℝ) → Prop} : (∀ᶠ ψ in thin K, p ψ) ↔
    ∃ r > 0, ∀ χ, IsBump χ → 0 < deg χ → (∀ x, χ x ≠ 0 → dist x 1 < r) → ∀ᶠ t : ℝ in 𝓝[>] 0, p (t • χ) := .rfl

def LivesNear (u R : ℝ) (D : Pt K → ℝ) : Prop := ∀ x, D x ≠ 0 → |x.u - u| ≤ R

def NormLE (τ : ℝ) (D : Pt K → ℝ) : Prop :=
  ∀ x, |D x| ≤ τ ∧ ∃ ℓ : Pt.Ambient K →L[ℝ] ℝ, ‖ℓ‖ ≤ τ ∧
    ∀ y : Pt K, |D (x * y) - D x - ℓ (y.coord - Pt.coord 1)| ≤ τ * ‖y.coord - Pt.coord (1 : Pt K)‖ ^ 2

structure IsSmall (u R τ : ℝ) (D : Pt K → ℝ) : Prop extends IsTestDivisor D where
  livesNear : LivesNear u R D
  normLE : NormLE τ D

end FontaineMazurTheory.Cover
