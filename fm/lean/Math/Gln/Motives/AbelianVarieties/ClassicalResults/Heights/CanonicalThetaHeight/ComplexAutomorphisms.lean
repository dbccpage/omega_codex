import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open Cardinal Polynomial
open ShtukaTheory.Abelian (Qbar)

namespace SteinitzComplexAutomorphisms

theorem exists_ringEquiv {R K L : Type} [CommRing R] [Nontrivial R] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (i : R →+* K) (i' : R →+* L) (hi : Function.Injective i) (hi' : Function.Injective i')
    (hR : #R ≤ ℵ₀) (hK : ℵ₀ < #K) (h : #K = #L) : ∃ τ : K ≃+* L, ∀ a, τ (i a) = i' a := by
  let := i.toAlgebra
  let := i'.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective R K).2 hi
  have := (faithfulSMul_iff_algebraMap_injective R L).2 hi'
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

theorem mem_range {k K : Type} [Field k] [Field K] [IsAlgClosed k] [Algebra k K] {c : K} (h : IsIntegral k c) :
    ∃ a, algebraMap k K a = c :=
  minpoly.mem_range_of_degree_eq_one k c (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h))

theorem countable : #Qbar ≤ ℵ₀ := by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar

theorem uncountable : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact aleph0_lt_continuum

end SteinitzComplexAutomorphisms
open SteinitzComplexAutomorphisms

theorem complexAutomorphismExtension_holds : ComplexAutomorphismExtension := by
  refine ⟨fun e e' => exists_ringEquiv e e' e.injective e'.injective countable uncountable rfl,
    fun e c => ⟨fun h => ?_, ?_⟩, fun e c h => ?_⟩
  · let := e.toAlgebra
    have : IsScalarTower ℚ Qbar ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
    exact mem_range (k := Qbar) h.tower_top
  · rintro ⟨a, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := ℚ) a).map e.toRatAlgHom
  · let := e.toAlgebra
    by_contra n
    have inj (m : ℕ) : Function.Injective (aeval (c + m) : Qbar[X] →ₐ[Qbar] ℂ).toRingHom :=
      transcendental_iff_injective.1 fun k => by
        obtain ⟨a, ha⟩ := mem_range k.isIntegral
        exact n ⟨a - m, by rw [map_sub, map_natCast]; exact sub_eq_iff_eq_add.2 ha⟩
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => c + m)
      (fun m m' k => Nat.cast_injective (add_left_cancel k)) (fun m => ?_) h
    obtain ⟨τ, hτ⟩ := exists_ringEquiv _ _ (inj 0) (inj m)
      (Polynomial.cardinalMk_le_max.trans (max_le countable le_rfl)) uncountable rfl
    refine ⟨τ, fun a => ?_, by simpa using hτ X⟩
    have := hτ (C a)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C] at this
    exact this

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
