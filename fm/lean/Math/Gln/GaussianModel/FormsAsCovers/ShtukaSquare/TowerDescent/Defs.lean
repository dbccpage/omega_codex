import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Defs

namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
open scoped Pointwise

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ}

def Tower.Widens (X : Tower K F late σ d) (Narrow : ℝ → Set F → Prop) : Prop :=
  ∃ (J : Type) (U : Ultrafilter J) (X₀ : Tower K F U σ d), X₀.Above X ∧ X₀.v = X.v ∧ X₀.scalars = X.scalars ∧
    ∀ a t ε, Pos a → Pos t → 0 < ε → ∃ δ > 0, ∀ N, Narrow δ N → ∀ C ⊆ X.scalars a, C.Finite →
      ∀ᶠ i in U, excess K (X₀.κ i) (tens (C * N) (X₀.pad t i)) (od '' X₀.pad (a + t) i) ≤ ε

theorem Tower.Widens.mono {X : Tower K F late σ d} {P Q : ℝ → Set F → Prop} (h : X.Widens P) (l : ∀ δ > 0, ∃ η > 0, ∀ N, Q η N → P δ N) : X.Widens Q :=
  let ⟨J, U, X₀, a, v, s, h⟩ := h
  ⟨J, U, X₀, a, v, s, fun a t ε p q z => let ⟨δ, z, h⟩ := h a t ε p q z; let ⟨η, z, l⟩ := l δ z; ⟨η, z, fun N n => h N (l N n)⟩⟩

end FormsAsCovers.Blur.True
