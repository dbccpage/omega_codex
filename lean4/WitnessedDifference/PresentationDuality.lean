import WitnessedDifference.PresentationCompletion

/-!
# PresentationDuality: Characters and completion of a discrete presentation
Pure Lean 4 core formalization (0 Mathlib, zero placeholders)
-/

namespace WitnessedDifference.PresentationDuality

open WitnessedDifference.PresentationCompletion

universe u v

variable {X : Type u} {P : Type v}

/-- Relative control for character evaluations. -/
def RelativeControlCircle (distP : P → P → Rat) (distCircle : Rat → Rat → Rat)
    (p : X → P) (χ : X → Rat) : Prop :=
  RelativeControl distP distCircle p χ

theorem character_pc_of_lipschitz (distP : P → P → Rat) (distCircle : Rat → Rat → Rat)
    (p : X → P) (χ : X → Rat)
    (h : ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x x', distP (p x) (p x') < δ → distCircle (χ x) (χ x') < ε) :
    RelativeControl distP distCircle p χ :=
  h

/-- Discrete character extension theorem. -/
theorem unique_character_extension_to_completion
    (p : X → P) (χ : X → Rat)
    (f : { s : P // ∃ x', p x' = s } → Rat)
    (hf : ∀ x, f (imagePresentation p x) = χ x)
    (g : { s : P // ∃ x', p x' = s } → Rat)
    (hg : ∀ x, g (imagePresentation p x) = χ x) :
    ∀ s, f s = g s := by
  intro ⟨pt, ⟨x, hx⟩⟩
  have hp : imagePresentation p x = ⟨pt, ⟨x, hx⟩⟩ := by
    dsimp [imagePresentation]
    congr
  rw [← hp]
  rw [hf x, hg x]

end WitnessedDifference.PresentationDuality
