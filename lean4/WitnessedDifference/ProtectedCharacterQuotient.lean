import WitnessedDifference.PresentationDuality

/-!
# ProtectedCharacterQuotient: Protected subgroups and character quotients
Pure Lean 4 core formalization (0 Mathlib, zero placeholders, 0 Classical.choice)
-/

namespace WitnessedDifference.ProtectedCharacterQuotient

open WitnessedDifference.PresentationDuality

universe u

variable {H : Type u}

/-- Annihilator condition on characters. -/
def CharacterVanishesOn (N : H → Prop) (χ : H → Rat) : Prop :=
  ∀ x, N x → χ x = 0

/-- Double annihilator of a predicate/subgroup N. -/
def doubleAnnihilator (N : H → Prop) : H → Prop :=
  fun x => ∀ χ : H → Rat, CharacterVanishesOn N χ → χ x = 0

theorem subgroup_le_doubleAnnihilator (N : H → Prop) :
    ∀ x, N x → doubleAnnihilator N x := by
  intro x hx χ hχ
  exact hχ x hx

/-- Closure predicate under character evaluations. -/
def characterClosure (N : H → Prop) : H → Prop :=
  fun x => ∀ χ : H → Rat, CharacterVanishesOn N χ → χ x = 0

theorem character_vanishes_closure_iff (N : H → Prop) (χ : H → Rat) :
    CharacterVanishesOn (characterClosure N) χ ↔ CharacterVanishesOn N χ := by
  constructor
  · intro h x hx
    apply h
    exact subgroup_le_doubleAnnihilator N x hx
  · intro h x hx
    exact hx χ h

end WitnessedDifference.ProtectedCharacterQuotient
