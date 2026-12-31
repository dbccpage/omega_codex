import Mathlib

open Cardinal

namespace Weil

theorem nonempty_algEquiv (S K L : Type) [CommRing S] [Nontrivial S] [Field K] [IsAlgClosed K]
    [Algebra S K] [FaithfulSMul S K] [Field L] [IsAlgClosed L] [Algebra S L] [FaithfulSMul S L]
    (countable : #S ≤ ℵ₀) (uncountable : ℵ₀ < #K) (card_eq : #K = #L) :
    Nonempty (K ≃ₐ[S] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis S K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis S L
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 <| by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs, card_eq,
      IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht] <;> grind
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  exact ⟨.ofRingEquiv (f := IsAlgClosed.equivOfTranscendenceBasis _ _ e hs ht) fun a ↦
    (IsAlgClosure.equivOfEquiv_algebraMap K L _ (algebraMap S _ a)).trans (by simp)⟩

end Weil
