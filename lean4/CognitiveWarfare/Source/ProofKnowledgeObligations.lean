import Std.Tactic

namespace ProofKnowledgeObligations

def compatible (observedB : List Int) (a : Int) : Prop :=
  0 ≤ a ∧ a ≤ 120 ∧ ∀ b ∈ observedB, b = 100 - a

def target (a : Int) : Prop := 0 ≤ a ∧ 0 ≤ 100 - a

def supported (observedB : List Int) : Prop :=
  (∃ a, compatible observedB a) ∧ ∀ a, compatible observedB a → target a

theorem empty_never_supported {seen : List Int} (empty : ∀ a, ¬ compatible seen a) :
    ¬ supported seen := by
  rintro ⟨⟨a, valid⟩, _⟩
  exact empty a valid

theorem matched_positive_supported : supported [20] := by
  refine ⟨⟨80, by simp [compatible]⟩, ?_⟩
  intro a h
  simp [compatible] at h
  unfold target
  exact ⟨by omega, by omega⟩

theorem matched_negative_refutes :
    (∃ a, compatible [-20] a) ∧ ∀ a, compatible [-20] a → ¬ target a := by
  refine ⟨⟨120, by simp [compatible]⟩, ?_⟩
  intro a h
  simp [compatible] at h
  unfold target
  omega

theorem conflicting_observations_empty (a : Int) : ¬ compatible [20, -20] a := by
  intro h
  have pos := h.2.2 20 (by simp)
  have neg := h.2.2 (-20) (by simp)
  omega

def released (evidence mandate : Bool) : Bool := evidence && mandate

theorem release_requires_mandate (evidence : Bool) : released evidence false = false := by
  cases evidence <;> rfl

#print axioms empty_never_supported
#print axioms matched_positive_supported
#print axioms matched_negative_refutes
#print axioms conflicting_observations_empty
#print axioms release_requires_mandate

end ProofKnowledgeObligations
