import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Algebra.MvPolynomial.Equiv

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂

theorem exists_ringEquiv_of_bases {R S K L ι κ : Type} [CommRing R] [CommRing S] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [Algebra R K] [Algebra S L] {v : ι → K} {w : κ → L} (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis S w)
    (e : ι ≃ κ) (τ : R ≃+* S) : ∃ Φ : K ≃+* L, ∀ r, Φ (algebraMap R K r) = algebraMap S L (τ r) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let E : Algebra.adjoin R (Set.range v) ≃+* Algebra.adjoin S (Set.range w) :=
    ((hv.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv ι τ)).trans
      (MvPolynomial.renameEquiv S e).toRingEquiv).trans hw.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K L E, fun r => ?_⟩
  have h : E (algebraMap R _ r) = algebraMap S _ (τ r) := by
    change hw.1.aevalEquiv (MvPolynomial.renameEquiv S e (MvPolynomial.mapEquiv ι τ (hv.1.aevalEquiv.symm (algebraMap R _ r)))) = _
    rw [AlgEquiv.commutes, MvPolynomial.mapEquiv_apply, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgEquiv.commutes]
    rfl
  rw [IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range v)) K, IsAlgClosure.equivOfEquiv_algebraMap, h,
    ← IsScalarTower.algebraMap_apply]

theorem exists_ringAut_extend {R : Type} (K : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
    (τ : R ≃+* R) : ∃ Φ : K ≃+* K, ∀ r, Φ (algebraMap R K r) = algebraMap R K (τ r) :=
  let ⟨_, h⟩ := exists_isTranscendenceBasis R K
  exists_ringEquiv_of_bases h h (Equiv.refl _) τ

end AbelianMotives.ClassicalResults₂.HalfTwist₂
