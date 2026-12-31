import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open Cardinal

namespace DpExt

theorem exists_ringEquiv {R K L : Type} [Field R] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [Algebra R K] [Algebra R L]
    (hR : #R ≤ ℵ₀) (hK : ℵ₀ < #K) (h : #K = #L) : ∃ τ : K ≃+* L, ∀ a, τ (algebraMap R K a) = algebraMap R L a := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have c : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hR hK,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hR (h ▸ hK), h]
  obtain ⟨e⟩ := Cardinal.eq.1 c
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let j := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L j.toRingEquiv, fun a => ?_⟩
  have h1 := IsAlgClosure.equivOfEquiv_algebraMap K L j.toRingEquiv (algebraMap R _ a)
  have h2 : j.toRingEquiv (algebraMap R _ a) = algebraMap R _ a := j.commutes a
  rw [h2] at h1
  exact h1

theorem mem_range {L : Type} [Field L] [IsAlgClosed L] (κ : L →+* ℂ) (k : Fld) [FiniteDimensional ℚ k] {z : ℂ} (hz : z ∈ k) :
    ∃ a, κ a = z := by
  have : CharZero L := κ.charZero
  let _ := κ.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h : IsIntegral ℚ z := (IsIntegral.of_finite ℚ (⟨z, hz⟩ : k)).map k.val
  have h' : IsIntegral L z := h.tower_top
  exact minpoly.mem_range_of_degree_eq_one L z (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible h'))

end DpExt

theorem ext : NumberFieldFixingAutomorphisms := by
  intro K L _ _ _ _ _ κ
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have cK : #K ≤ ℵ₀ := by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ K
  have cL : #L ≤ ℵ₀ := (Algebra.IsAlgebraic.cardinalMk_le_max K L).trans (max_le cK le_rfl)
  have one : ∀ s : L ≃+* L, ∃ σ : Aut, ∀ a, σ (κ a) = κ (s a) := fun s =>
    @DpExt.exists_ringEquiv L ℂ ℂ _ _ _ _ _ κ.toAlgebra (κ.comp s.toRingHom).toAlgebra cL
      (by rw [Cardinal.mk_complex]; exact aleph0_lt_continuum) rfl
  refine ⟨one, ?_, fun k hk hK => ⟨fun σ hσ => ?_, ?_⟩⟩
  · have e := (κ.comp (algebraMap K L)).toRatAlgHom.equivFieldRange.toLinearEquiv
    exact ⟨_, e.finiteDimensional, e.finrank_eq.symm, fun z => ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩⟩
  · let _ := κ.toAlgebra
    let _ := (κ.comp (algebraMap K L)).toAlgebra
    have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq' rfl
    let τ : ℂ ≃ₐ[K] ℂ := AlgEquiv.ofRingEquiv (f := σ) fun a => hσ _ (hK a)
    exact ⟨τ.restrictNormal L, fun a => (τ.restrictNormal_commutes L a).symm⟩
  · let k' : IntermediateField K L := (k.toSubfield.comap κ).toIntermediateField hK
    refine ⟨k'.fixingSubgroup, ?_, fun s => ?_⟩
    · let _ : Algebra K k := ((κ.comp (algebraMap K L)).codRestrict k hK).toAlgebra
      have : IsScalarTower ℚ K k := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
      let φ : k' →ₐ[K] k :=
        { (κ.comp k'.val.toRingHom).codRestrict k fun x => x.2 with commutes' := fun _ => rfl }
      have e := (AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, fun z => by
        obtain ⟨a, ha⟩ := DpExt.mem_range κ k z.2
        exact ⟨⟨a, show κ a ∈ k from ha ▸ z.2⟩, Subtype.ext ha⟩⟩).toLinearEquiv.finrank_eq
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index, e, mul_comm, Module.finrank_mul_finrank]
    · rw [IntermediateField.mem_fixingSubgroup_iff]
      constructor
      · intro h
        obtain ⟨σ, hσ⟩ := one s.toRingEquiv
        refine ⟨σ, fun z hz => ?_, hσ⟩
        obtain ⟨a, rfl⟩ := DpExt.mem_range κ k hz
        exact (hσ a).trans (congrArg κ (h a hz))
      · rintro ⟨σ, hσ, h⟩ x hx
        exact κ.injective ((h x).symm.trans (hσ _ hx))

end AbelianMotives.ClassicalResults₂.PeriodTheorem
