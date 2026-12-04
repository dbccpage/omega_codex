namespace Reasoning.BooleanDiagonal

-- OWE-3459

theorem diagonal_disagrees (E : Nat → Nat → Bool) :
    ¬ ∃ e, ∀ x, E e x = !(E x x) := by
  rintro ⟨e, he⟩
  have impossible := he e
  cases h : E e e <;> simp [h] at impossible

end Reasoning.BooleanDiagonal
