import Mathlib

namespace GaussianFoundations.Moduli.Matrices
open Module Submodule Cardinal
variable {k K : Type} [Field k] [Field K] {n : ℕ}

variable (k) in
theorem exists_complex [CharZero k] [Countable k] : Nonempty (k →+* ℂ) := by
  let R := FractionRing (MvPolynomial ℝ k)
  have e : #R = 𝔠 := by simpa [R, mk_real] using aleph0_le_continuum
  have e' : #(AlgebraicClosure R) = 𝔠 :=
    ((Algebra.IsAlgebraic.cardinalMk_le_max R _).trans (max_le e.le aleph0_le_continuum)).antisymm (e ▸ mk_le_of_injective (algebraMap R _).injective)
  obtain ⟨f⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := AlgebraicClosure R) (L := ℂ) (e' ▸ aleph0_lt_continuum) (Cardinal.eq.1 (e'.trans mk_complex.symm))
  exact ⟨f.toRingHom.comp (algebraMap ..)⟩

theorem finrank_extend (f : k →+* K) (s : Set (Fin n → k)) : finrank K (span K ((f ∘ ·) '' s)) = finrank k (span k s) := by
  let := f.toAlgebra
  obtain ⟨v, m, e, i⟩ := exists_fun_fin_finrank_span_eq k s
  have : span K ((f ∘ ·) '' s) = span K (Set.range fun j => algebraMap k K ∘ v j) := by
    refine le_antisymm (span_le.2 (Set.forall_mem_image.2 fun x h => ?_)) (span_mono (Set.range_subset_iff.2 fun j => ⟨_, m j, rfl⟩))
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k).1 (e.ge (subset_span h))
    exact (mem_span_range_iff_exists_fun K).2 ⟨f ∘ c, by ext; simp [RingHom.algebraMap_toAlgebra]⟩
  rw [this, finrank_span_eq_card (linearIndependent_algebraMap_comp_iff.2 i), Fintype.card_fin]

theorem exists_real [CharZero K] {I : Type} [Finite I] (B : I → Submodule K (Fin n → K)) :
    ∃ (m : ℕ) (B' : I → Submodule ℝ (EuclideanSpace ℝ (Fin m))), ∀ i j, finrank ℝ ↥(B' i ⊓ B' j) = 2 * finrank K ↥(B i ⊓ B j) := by
  choose s hs using fun i => IsNoetherian.noetherian (B i)
  let k := Subfield.closure (Set.range fun p : (Σ i, s i) × Fin n => p.1.2.1 p.2)
  have : Countable k := mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le mk_le_aleph0 le_rfl))
  obtain ⟨f⟩ := exists_complex k
  have ex (i : I) : ∃ t, B i = span K ((k.subtype ∘ ·) '' t) := ⟨(k.subtype ∘ ·) ⁻¹' (s i : Set (Fin n → K)), by
    rw [Set.image_preimage_eq_of_subset, hs]
    exact fun x h => ⟨fun a => ⟨x a, Subfield.subset_closure ⟨(⟨i, x, h⟩, a), rfl⟩⟩, rfl⟩⟩
  choose t ht using ex
  let C (i) := span ℂ ((f ∘ ·) '' t i)
  let e := (toEuclidean (E := Fin n → ℂ)).toLinearEquiv
  refine ⟨_, fun i => ((C i).restrictScalars ℝ).map e.toLinearMap, fun i j => ?_⟩
  rw [← Submodule.map_inf _ e.injective, e.finrank_map_eq]
  refine (finrank_mul_finrank ℝ ℂ ↥(C i ⊓ C j)).symm.trans ?_
  have h := finrank_sup_add_finrank_inf_eq (B i) (B j)
  have h' := finrank_sup_add_finrank_inf_eq (C i) (C j)
  rw [ht, ht] at h ⊢; unfold C at h' ⊢
  rw [← span_union, ← Set.image_union, finrank_extend, finrank_extend, finrank_extend] at h h'
  rw [Complex.finrank_real_complex]; omega

end GaussianFoundations.Moduli.Matrices
