import Research.UnnamedStructure.C2.UnnamedStructure

namespace Owe200

open Aleph.Unpointed (BinarySelection)
open WitnessedDifference.PointingExtraction (UniqueChoice)

/-- Every Type 0 family of propositionally two-element fibres has a section in Prop. -/
def PairSections : Prop :=
  ∀ (I : Type) (F : I → Type),
    (∀ i, ∃ a b : F i, a ≠ b ∧ ∀ x : F i, x = a ∨ x = b) →
    Nonempty (∀ i, F i)

/-- The fixed-output-carrier formulation and the dependent family formulation
have the same strength at the stated universe level. -/
theorem binary_selection_iff_pair_sections : BinarySelection ↔ PairSections := by
  constructor
  · intro select I F pairs
    have two (i : I) : ∃ a b : Sigma F, a ≠ b ∧ ∀ x, x.1 = i ↔ x = a ∨ x = b := by
      obtain ⟨a, b, distinct, covers⟩ := pairs i
      refine ⟨⟨i, a⟩, ⟨i, b⟩, fun eq => distinct (eq_of_heq (Sigma.mk.inj eq).2), ?_⟩
      rintro ⟨j, x⟩
      constructor
      · intro eq
        change j = i at eq
        subst j
        rcases covers x with same | same
        · exact Or.inl (congrArg (Sigma.mk i) same)
        · exact Or.inr (congrArg (Sigma.mk i) same)
      · rintro (eq | eq) <;> exact congrArg Sigma.fst eq
    obtain ⟨f, hf⟩ := select I (Sigma F) (fun i x => x.1 = i) two
    exact ⟨fun i => hf i ▸ (f i).2⟩
  · intro sections I Y R two
    let F (i : I) := {y : Y // R i y}
    have pairs (i : I) : ∃ a b : F i, a ≠ b ∧ ∀ x : F i, x = a ∨ x = b := by
      obtain ⟨a, b, distinct, fibre⟩ := two i
      refine ⟨⟨a, (fibre a).mpr (Or.inl rfl)⟩, ⟨b, (fibre b).mpr (Or.inr rfl)⟩,
        fun eq => distinct (congrArg Subtype.val eq), ?_⟩
      intro x
      rcases (fibre x.val).mp x.property with same | same
      · exact Or.inl (Subtype.ext same)
      · exact Or.inr (Subtype.ext same)
    obtain ⟨f⟩ := sections I F pairs
    exact ⟨fun i => (f i).val, fun i => (f i).property⟩

/-- Positive control in the unrestricted host. UniqueChoice is unused. -/
theorem unique_choice_implies_binary_selection_with_classical_choice :
    UniqueChoice → BinarySelection := by
  intro _ I Y R two
  have inhabited (i : I) : Nonempty {y : Y // R i y} := by
    obtain ⟨a, _, _, fibre⟩ := two i
    exact ⟨⟨a, (fibre a).mpr (Or.inl rfl)⟩⟩
  exact ⟨fun i => (Classical.choice (inhabited i)).val,
    fun i => (Classical.choice (inhabited i)).property⟩

end Owe200

#print axioms Owe200.binary_selection_iff_pair_sections
#print axioms Owe200.unique_choice_implies_binary_selection_with_classical_choice
