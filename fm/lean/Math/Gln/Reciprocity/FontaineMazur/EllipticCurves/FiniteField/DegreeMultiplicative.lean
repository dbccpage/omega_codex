import Gln.Reciprocity.FontaineMazur.EllipticCurves.FiniteField.Defs

open WeierstrassCurve Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

variable {κ : Type} [Field κ] {W : WeierstrassCurve κ} {φ ψ : W.toAffine.Point →+ W.toAffine.Point} {d e : ℤ}

theorem HasDegree.degree_nonneg (h : HasDegree φ d) : 0 ≤ d := by
  obtain ⟨N, -, rfl, -⟩ := h
  positivity

theorem HasDegree.apply_eq_zero (h : HasDegree φ 0) (P : W.toAffine.Point) : φ P = 0 := by
  obtain ⟨N, D, zero, less, h⟩ := h
  obtain rfl : D = 0 := by_contra fun ne => by have := natDegree_lt_natDegree ne less; omega
  by_contra ne
  simpa [Abscissa, ne] using h P (by rintro rfl; simp at ne)

private theorem exists_substitution {A B : κ[X]} (less : B.degree < A.degree) (n : ℕ) (F : κ[X]) (le : F.natDegree ≤ n) :
    ∃ G : κ[X], G.natDegree ≤ n * A.natDegree ∧ G.coeff (n * A.natDegree) = F.coeff n * A.leadingCoeff ^ n ∧
      (∀ x, B.eval x = 0 → G.eval x = F.coeff n * A.eval x ^ n) ∧ ∀ x t, A.eval x = t * B.eval x → G.eval x = F.eval t * B.eval x ^ n := by
  induction n generalizing F with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 le)
    exact ⟨C c, by simp⟩
  | succ n ih =>
    obtain ⟨G, size, top, pole, value⟩ := ih F.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    have small := natDegree_le_natDegree less.le
    refine ⟨G * A + C (F.coeff 0) * B ^ (n + 1), natDegree_add_le_of_degree_le ?_ ?_, ?_, fun x h => ?_, fun x t h => ?_⟩
    · exact (natDegree_mul_le_of_le size le_rfl).trans (add_one_mul ..).ge
    · exact (natDegree_C_mul_le ..).trans (natDegree_pow_le_of_le _ small)
    · rw [coeff_add, coeff_C_mul, coeff_pow_of_natDegree_le small, coeff_natDegree_eq_zero_of_degree_lt less, add_one_mul,
        coeff_mul_add_eq_of_natDegree_le size le_rfl, top, coeff_divX, coeff_natDegree]
      ring
    · simp only [eval_add, eval_mul, eval_pow, pole x h, h, coeff_divX]
      ring
    · rw [← congrArg (eval t) F.divX_mul_X_add]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, value x t h, h]
      ring

theorem HasDegree.comp (hφ : HasDegree φ d) (hψ : HasDegree ψ e) : HasDegree (φ.comp ψ) (d * e) := by
  obtain ⟨N, D, rfl, less, hφ⟩ := hφ
  obtain ⟨A, B, rfl, less', hψ⟩ := hψ
  obtain ⟨N', size, top, pole, value⟩ := exists_substitution less' _ N le_rfl
  obtain ⟨D', size', top', pole', value'⟩ := exists_substitution less' _ D (natDegree_le_natDegree less.le)
  have N0 := ne_zero_of_degree_gt less
  have D0 := coeff_natDegree_eq_zero_of_degree_lt less
  have degree : N'.degree = (N.natDegree * A.natDegree : ℕ) :=
    degree_eq_of_le_of_coeff_ne_zero (degree_le_of_natDegree_le size) (by simp [top, N0, ne_zero_of_degree_gt less'])
  refine ⟨N', D', mod_cast natDegree_eq_of_degree_eq_some degree, ?_, fun P ne => ?_⟩
  · exact degree ▸ (degree_le_of_natDegree_le size').lt_of_ne fun eq => coeff_ne_zero_of_eq_degree eq (by rw [top', D0, zero_mul])
  have first := hψ P ne
  unfold Abscissa at first
  split_ifs at first with zero
  · simp [Abscissa, zero, pole _ first.2, pole' _ first.2, N0, D0, first.1]
  have second := hφ _ zero
  rw [value _ _ first.2, value' _ _ first.2, AddMonoidHom.comp_apply]
  unfold Abscissa at second ⊢
  split_ifs at second ⊢ <;> simp [first.1, second.1, second.2, mul_assoc]

theorem HasDegree.card_le [IsAlgClosed κ] [W.IsElliptic] (h : HasDegree φ d) (ne : d ≠ 0) {S : Finset W.toAffine.Point}
    (kernel : ∀ P ∈ S, φ P = 0) : S.card ≤ 2 * d := by
  obtain ⟨N, D, rfl, less, h⟩ := h
  have D0 : D ≠ 0 := by
    rintro rfl
    exact ne (mod_cast natDegree_eq_zero_of_isUnit (isCoprime_zero_right.1 (isCoprime_of_abscissa h)))
  have roots : ((S.erase 0).image xc).card ≤ D.natDegree := card_le_degree_of_subset_roots fun x mem => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 mem
    have value := h P (Finset.ne_of_mem_erase hP)
    rw [Abscissa, if_pos (kernel P (Finset.mem_of_mem_erase hP))] at value
    exact (mem_roots D0).2 value.2
  have fibres : (S.erase 0).card ≤ 2 * ((S.erase 0).image xc).card := Finset.card_le_mul_card_image _ _ fun x mem => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 mem
    refine (Finset.card_le_card (t := {P, -P}) fun Q hQ => ?_).trans Finset.card_le_two
    rw [Finset.mem_filter] at hQ
    simpa using eq_or_eq_neg (Finset.ne_of_mem_erase hQ.1) (Finset.ne_of_mem_erase hP) hQ.2
  have := natDegree_lt_natDegree D0 less
  have := Finset.pred_card_le_card_erase (s := S) (a := 0)
  omega

end FontaineMazurTheory.Elliptic
