import Mathlib

set_option autoImplicit false

open Order

namespace MainClauses.ArithmeticGeometry.Chow.Dimension

theorem ringKrullDim_eq_of_isIntegral (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by
  have hm : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := fun P Q h =>
    Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal) (J := Q.asIdeal) h
  refine le_antisymm (krullDim_le_of_strictMono _ hm) ?_
  rw [ringKrullDim, krullDim_eq_iSup_coheight]
  refine iSup_le fun p => ?_
  obtain ⟨P, rfl⟩ := Algebra.IsIntegral.comap_surjective R S p
  rw [← coheight_eq_of_strictMono _ hm]
  · exact coheight_le_krullDim P
  · intro a b hab
    obtain ⟨Q, hQ, hp, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral b.asIdeal a.asIdeal hab.le
    refine ⟨⟨Q, hp⟩, lt_of_le_of_ne hQ fun h => hab.ne ?_, PrimeSpectrum.ext hc⟩
    rw [h]
    exact PrimeSpectrum.ext hc

theorem ringKrullDim_le_of_quasiFinite (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.QuasiFinite R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  refine krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) fun P Q h => lt_of_le_of_ne (Ideal.comap_mono h.le) fun e => h.ne ?_
  exact PrimeSpectrum.ext (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) P.asIdeal Q.asIdeal h.le (congrArg PrimeSpectrum.asIdeal e))

variable (k : Type) [Field k]

theorem ringKrullDim_mvPolynomial (n : ℕ) : ringKrullDim (MvPolynomial (Fin n) k) = n := by
  simp

variable (A : Type) [CommRing A] [Algebra k A]

theorem trdeg_eq_of_isAlgebraic (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B]
    [Algebra.IsAlgebraic A B] : Algebra.trdeg k B = Algebra.trdeg k A := by
  have := (algebraMap A B).domain_nontrivial
  rw [← trdeg_add_eq k A (A := B), trdeg_eq_zero (R := A) (A := B), add_zero]

theorem exists_ringKrullDim_eq_trdeg [IsDomain A] [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A = n ∧ Algebra.trdeg k A = n := by
  obtain ⟨n, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k A
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : Algebra.IsIntegral (MvPolynomial (Fin n) k) A := ⟨hi⟩
  have : FaithfulSMul (MvPolynomial (Fin n) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  refine ⟨n, (ringKrullDim_eq_of_isIntegral _ A).trans (ringKrullDim_mvPolynomial k n), ?_⟩
  rw [trdeg_eq_of_isAlgebraic k (MvPolynomial (Fin n) k) A]
  simp

theorem ringKrullDim_le_of_injective [IsDomain A] [Algebra.FiniteType k A] (B : Type) [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (g : A →ₐ[k] B) (hg : Function.Injective g) : ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨m, h₁, h₂⟩ := exists_ringKrullDim_eq_trdeg k A
  obtain ⟨n, h₃, h₄⟩ := exists_ringKrullDim_eq_trdeg k B
  have := trdeg_le_of_injective g hg
  rw [h₂, h₄] at this
  rw [h₁, h₃]
  exact_mod_cast this

theorem ringKrullDim_le_away [IsDomain A] [Algebra.FiniteType k A] (f : A) (hf : f ≠ 0) : ringKrullDim A ≤ ringKrullDim (Localization.Away f) := by
  have h := powers_le_nonZeroDivisors_of_noZeroDivisors hf
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization h
  have : Algebra.FiniteType k (Localization.Away f) := .trans (S := A) inferInstance inferInstance
  exact ringKrullDim_le_of_injective k A _ (IsScalarTower.toAlgHom k A _) (IsLocalization.injective _ h)

theorem ringKrullDim_of_isStandardSmooth [Nontrivial A] (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d k A] : ringKrullDim A = d := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial d k A
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k) A := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : Algebra.Etale (MvPolynomial (Fin d) k) A := hg
  have : Algebra.FiniteType k A := .trans (S := MvPolynomial (Fin d) k) inferInstance inferInstance
  rw [← ringKrullDim_mvPolynomial k d]
  refine le_antisymm (ringKrullDim_le_of_quasiFinite _ A) ?_
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal A
  obtain ⟨P, -, hP, hl⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal (MvPolynomial (Fin d) k))) (q := Q.under _) Q bot_le
  refine le_trans ?_ (ringKrullDim_quotient_le P)
  refine ringKrullDim_le_of_injective k _ _ ((Ideal.Quotient.mkₐ k P).comp g) ((injective_iff_map_eq_zero _).mpr fun a ha => ?_)
  have : a ∈ P.under (MvPolynomial (Fin d) k) := (Ideal.Quotient.eq_zero_iff_mem (I := P) (a := g a)).mp ha
  rwa [← hl.over] at this

theorem ringKrullDim_le_of_minimalPrimes (R : Type) [CommRing R] (n : WithBot ℕ∞) (h : ∀ P ∈ minimalPrimes R, ringKrullDim (R ⧸ P) ≤ n) :
    ringKrullDim R ≤ n := by
  refine iSup_le fun l : LTSeries (PrimeSpectrum R) => ?_
  obtain ⟨P, hP, hl⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := l.head.asIdeal) bot_le
  refine le_trans ?_ (h P hP)
  rw [ringKrullDim_quotient]
  exact (LTSeries.mk (α := PrimeSpectrum.zeroLocus (P : Set R)) l.length (fun i => ⟨l i, fun _ hx => l.head_le i (hl hx)⟩)
    fun _ _ hij => l.strictMono hij).length_le_krullDim

end MainClauses.ArithmeticGeometry.Chow.Dimension
