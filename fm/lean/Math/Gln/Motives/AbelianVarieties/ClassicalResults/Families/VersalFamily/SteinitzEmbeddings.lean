import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open Cardinal
open ShtukaTheory.Abelian (Qbar)

namespace SteinitzEmbeddings

theorem exists_ringHom {R K L : Type} [Field R] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [Algebra R K] [Algebra R L]
    (hR : #R ≤ ℵ₀) (hK : ℵ₀ < #K) (h : #K = #L) : ∃ τ : K →+* L, τ.comp (algebraMap R K) = algebraMap R L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have c : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hR hK,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hR (h ▸ hK), h]
  obtain ⟨e⟩ := Cardinal.eq.1 c
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let j := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨(IsAlgClosure.equivOfEquiv K L j.toRingEquiv).toRingHom, RingHom.ext fun a => ?_⟩
  have h1 := IsAlgClosure.equivOfEquiv_algebraMap K L j.toRingEquiv (algebraMap R _ a)
  have h2 : j.toRingEquiv (algebraMap R _ a) = algebraMap R _ a := j.commutes a
  rw [h2] at h1
  exact h1

end SteinitzEmbeddings

theorem aut : EmbeddingsDifferByEndomorphism := fun e e' =>
  @SteinitzEmbeddings.exists_ringHom Qbar ℂ ℂ _ _ _ _ _ e.toAlgebra e'.toAlgebra
    (by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar) (by rw [Cardinal.mk_complex]; exact aleph0_lt_continuum) rfl

end AbelianMotives.ClassicalResults₂.VersalFamily
