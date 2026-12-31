import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace IntegerCoefficientPolynomial

open Cardinal IntermediateField

theorem nonempty_algHom {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [IsAlgClosed L]
    (hF : #F ≤ ℵ₀) (hL : ℵ₀ < #L) (hKL : #K ≤ #L) : Nonempty (K →ₐ[F] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F L
  have h1 : #s ≤ #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hF hL]
    exact (Cardinal.mk_set_le s).trans hKL
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h1
  have hi : AlgebraicIndependent F (((↑) : t → L) ∘ e) := ht.1.comp e e.injective
  let φ : Algebra.adjoin F (Set.range ((↑) : s → K)) →ₐ[F] L :=
    (MvPolynomial.aeval (((↑) : t → L) ∘ e)).comp hs.1.aevalEquiv.symm.toAlgHom
  have hφ : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.1 hi).comp hs.1.aevalEquiv.symm.injective
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower F (Algebra.adjoin F (Set.range ((↑) : s → K))) L :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  haveI : Module.IsTorsionFree (Algebra.adjoin F (Set.range ((↑) : s → K))) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hφ
  haveI := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := Algebra.adjoin F (Set.range ((↑) : s → K))) (S := K) (M := L)).restrictScalars F⟩

theorem mk_padic_le (ℓ : ℕ) [Fact ℓ.Prime] : #ℚ_[ℓ] ≤ #ℂ := by
  have h1 : #ℚ_[ℓ] ≤ #(CauSeq ℚ (padicNorm ℓ)) := Cardinal.mk_quotient_le
  have h2 : #(CauSeq ℚ (padicNorm ℓ)) ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
  refine h1.trans (h2.trans ?_)
  simp

theorem aleph0_lt_complex : ℵ₀ < #ℂ := by
  rw [Cardinal.mk_complex]
  exact Cardinal.aleph0_lt_continuum

theorem exists_extension {ℓ : ℕ} [Fact ℓ.Prime] {F : Type} [Field F] [Algebra F ℚ_[ℓ]] (hF : #F ≤ ℵ₀) (φ : F →+* ℂ) :
    ∃ ι : ℚ_[ℓ] →+* ℂ, ∀ x, ι (algebraMap F _ x) = φ x := by
  letI := φ.toAlgebra
  obtain ⟨ι⟩ := nonempty_algHom (F := F) (K := ℚ_[ℓ]) (L := ℂ) hF aleph0_lt_complex (mk_padic_le ℓ)
  exact ⟨ι.toRingHom, fun x => ι.commutes x⟩

theorem mem_range_int {ℓ : ℕ} [Fact ℓ.Prime] {c : ℚ_[ℓ]} (hc : IsIntegral ℤ c) {z : ℂ}
    (h : ∀ ι : ℚ_[ℓ] →+* ℂ, ι c = z) : c ∈ Set.range (Int.castRingHom ℚ_[ℓ]) := by
  have hq : IsIntegral ℚ c := hc.tower_top
  haveI := IntermediateField.adjoin.finiteDimensional hq
  have hF : #ℚ⟮c⟯ ≤ ℵ₀ := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℚ⟮c⟯
  have key : ∀ φ : ℚ⟮c⟯ →ₐ[ℚ] ℂ, φ ⟨c, mem_adjoin_simple_self ℚ c⟩ = z := by
    intro φ
    obtain ⟨ι, hι⟩ := exists_extension (ℓ := ℓ) hF φ.toRingHom
    exact (hι ⟨c, mem_adjoin_simple_self ℚ c⟩).symm.trans (h ι)
  have hsub : Subsingleton (ℚ⟮c⟯ →ₐ[ℚ] ℂ) := by
    refine ⟨fun φ ψ => IntermediateField.adjoin_algHom_ext ℚ ?_⟩
    rintro x rfl
    exact (key φ).trans (key ψ).symm
  have hle : Module.finrank ℚ ℚ⟮c⟯ ≤ 1 := by
    rw [← AlgHom.card ℚ ℚ⟮c⟯ ℂ]
    exact Fintype.card_le_one_iff_subsingleton.2 hsub
  have h1 : Module.finrank ℚ ℚ⟮c⟯ = 1 := le_antisymm hle Module.finrank_pos
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.finrank_adjoin_simple_eq_one_iff.1 h1)
  have hq' : IsIntegral ℤ q := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ ℚ_[ℓ]).injective).1 hc
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq'
  exact ⟨n, by simp⟩

end IntegerCoefficientPolynomial

theorem exists_int_polynomial {ℓ : ℕ} [Fact ℓ.Prime] {P : ℚ_[ℓ][X]} (monic : P.Monic) {A : Multiset ℂ} (integral : ∀ a ∈ A, IsIntegral ℤ a)
    (roots : ∀ ι : ℚ_[ℓ] →+* ℂ, (P.map ι).roots = A) : ∃ P₀ : ℤ[X], P₀.Monic ∧ P₀.aroots ℂ = A ∧ P₀.map (Int.castRingHom _) = P := by
  obtain ⟨ι₀, -⟩ := IntegerCoefficientPolynomial.exists_extension (ℓ := ℓ) (F := ℚ) (by simp) (algebraMap ℚ ℂ)
  have hmap : ∀ ι : ℚ_[ℓ] →+* ℂ, P.map ι = P.map ι₀ := by
    intro ι
    rw [(IsAlgClosed.splits (P.map ι)).eq_prod_roots_of_monic (monic.map ι),
      (IsAlgClosed.splits (P.map ι₀)).eq_prod_roots_of_monic (monic.map ι₀), roots, roots]
  have hl : P.map ι₀ ∈ Polynomial.lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
    refine (IsAlgClosed.splits (P.map ι₀)).mem_lift_of_roots_mem_range (monic.map ι₀) _ ?_
    intro a ha
    rw [roots] at ha
    exact ⟨⟨a, integral a ha⟩, rfl⟩
  have hP : P ∈ Polynomial.lifts (Int.castRingHom ℚ_[ℓ]) := by
    rw [Polynomial.lifts_iff_coeff_lifts] at hl ⊢
    intro n
    obtain ⟨y, hy⟩ := hl n
    have hint : IsIntegral ℤ (ι₀.toIntAlgHom (P.coeff n)) := by
      have h2 : ι₀.toIntAlgHom (P.coeff n) = (y : ℂ) := by
        rw [Polynomial.coeff_map] at hy
        exact hy.symm
      rw [h2]
      exact y.2
    refine IntegerCoefficientPolynomial.mem_range_int ((isIntegral_algHom_iff _ ι₀.injective).1 hint) (z := ι₀ (P.coeff n)) ?_
    intro ι
    rw [← Polynomial.coeff_map, hmap, Polynomial.coeff_map]
  obtain ⟨P₀, h0, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hP monic
  refine ⟨P₀, hm, ?_, h0⟩
  rw [← roots ι₀, ← h0, Polynomial.map_map, Polynomial.aroots_def]
  congr 2
  exact RingHom.ext_int _ _

theorem eq_of_aroots_eq {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic) (eq : P.aroots ℂ = Q.aroots ℂ) : P = Q := by
  apply Polynomial.map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _)
  rw [Polynomial.aroots_def, Polynomial.aroots_def] at eq
  rw [(IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))).eq_prod_roots_of_monic (hP.map _),
    (IsAlgClosed.splits (Q.map (algebraMap ℤ ℂ))).eq_prod_roots_of_monic (hQ.map _), eq]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
