import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
section

open Polynomial

noncomputable section
namespace FramedDeformation.PowerSumInjectivity

theorem psum_inj {K : Type} [Field K] [CharZero K] {M M' : Multiset K}
    (h : ∀ k : ℕ, (M.map (· ^ k)).sum = (M'.map (· ^ k)).sum) : M = M' := by
  classical
  have p : ∀ p : Polynomial K, (M.map p.eval).sum = (M'.map p.eval).sum := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [Polynomial.eval_add, Multiset.sum_map_add, a, b]
    | monomial k c => simp only [Polynomial.eval_monomial, Multiset.sum_map_mul_left, h]
  ext a
  let q : Polynomial K := ∏ b ∈ (M + M').toFinset.erase a, (Polynomial.X - Polynomial.C b)
  have e : ∀ N : Multiset K, N ≤ M + M' → (N.map q.eval).sum = N.count a * q.eval a := fun N le => by
    rw [Finset.sum_multiset_map_count, Finset.sum_eq_single a, nsmul_eq_mul]
    · intro b hb ne
      rw [Polynomial.eval_prod, Finset.prod_eq_zero (i := b) (Finset.mem_erase.2 ⟨ne, Multiset.mem_toFinset.2
        (Multiset.mem_of_le le (Multiset.mem_toFinset.1 hb))⟩) (by simp), smul_zero]
    · intro h; rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 h), zero_smul]
  have q0 : q.eval a ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun b hb => by simpa [sub_eq_zero] using (Finset.mem_erase.1 hb).1.symm
  have := p q
  rw [e _ le_self_add, e _ le_add_self] at this
  exact_mod_cast mul_right_cancel₀ q0 this

theorem sep_of_discr {F : Type} [Field F] {f : F[X]} (hm : f.Monic) (hd : f.discr ≠ 0) : f.Separable := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
  · rw [hm.natDegree_eq_zero] at h0
    rw [h0]; exact Polynomial.separable_one
  have hdeg : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.1 h0
  have hr := Polynomial.resultant_deriv hdeg
  have hr0 : f.resultant (Polynomial.derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
    rw [hr, hm.leadingCoeff, mul_one]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hd
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f (Polynomial.derivative f)
    (m := f.natDegree) (n := f.natDegree - 1) le_rfl (Polynomial.natDegree_derivative_le f) (Or.inl h0.ne')
  refine ⟨C (f.resultant (Polynomial.derivative f) f.natDegree (f.natDegree - 1))⁻¹ * p,
    C (f.resultant (Polynomial.derivative f) f.natDegree (f.natDegree - 1))⁻¹ * q, ?_⟩
  calc _ = C (f.resultant (Polynomial.derivative f) f.natDegree (f.natDegree - 1))⁻¹ *
        (f * p + Polynomial.derivative f * q) := by ring
    _ = 1 := by rw [e, ← C_mul, inv_mul_cancel₀ hr0, C_1]

end FramedDeformation.PowerSumInjectivity

namespace FramedDeformation.PowerSumInjectivity
section Mat
variable {F : Type} [Field F] {m : ℕ} (M : Matrix (Fin m) (Fin m) F)

theorem tr_map (K : Type) [Field K] [Algebra F K] (k : ℕ) :
    ((M.map (algebraMap F K)) ^ k).trace = algebraMap F K (M ^ k).trace := by
  show (((algebraMap F K).mapMatrix M) ^ k).trace = _
  rw [← map_pow]
  simp [Matrix.trace, map_sum]

theorem card_roots_alg (K : Type) [Field K] [IsAlgClosed K] [Algebra F K] :
    Multiset.card (M.map (algebraMap F K)).charpoly.roots = m := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem sum_eval (K : Type) [Field K] [IsAlgClosed K] [Algebra F K] (p : F[X]) :
    algebraMap F K (p.sum fun k c => c * (M ^ k).trace) =
      ((M.map (algebraMap F K)).charpoly.roots.map fun b => (p.map (algebraMap F K)).eval b).sum := by
  rw [Polynomial.sum_def, map_sum]
  simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_eq_multiset_sum]
  rw [Multiset.sum_map_sum_map]
  congr 1
  refine Multiset.map_congr rfl fun k _ => ?_
  rw [map_mul, ← tr_map, DworkFamily.G.JacobiEigenspaceCharacter.tr_pow_roots, Multiset.sum_map_mul_left]

theorem roots_alg (K : Type) [Field K] [IsAlgClosed K] [Algebra F K] :
    (M.map (algebraMap F K)).charpoly = ((M.map (algebraMap F K)).charpoly.roots.map fun b => X - C b).prod :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
    IsAlgClosed.card_roots_eq_natDegree).symm

theorem psum_fin {K : Type} [Field K] [Algebra F K] (a : Fin m → F) (k : ℕ) :
    ((Multiset.map (fun i => algebraMap F K (a i)) Finset.univ.val).map (· ^ k)).sum =
      algebraMap F K (∑ i, a i ^ k) := by
  rw [Multiset.map_map, map_sum, Finset.sum_eq_multiset_sum]
  simp

end Mat
end FramedDeformation.PowerSumInjectivity
end
end
section

open Polynomial

noncomputable section
namespace FramedDeformation.PowerTracesOfDiscriminant
open FramedDeformation.PowerSumInjectivity

variable {F : Type} [Field F] {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (a : Fin m → F)

theorem prod_map_alg (K : Type) [Field K] [Algebra F K] :
    (∏ i, (X - C (a i))).map (algebraMap F K) =
      ((Multiset.map (fun i => algebraMap F K (a i)) Finset.univ.val).map fun b => X - C b).prod := by
  rw [Polynomial.map_prod, Multiset.map_map, Finset.prod_eq_multiset_prod]
  simp

theorem charpoly_of_traces [CharZero F] (h : ∀ k, 0 < k → (M ^ k).trace = ∑ i, a i ^ k) :
    M.charpoly = ∏ i, (X - C (a i)) := by
  classical
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hs : (M.map (algebraMap F (AlgebraicClosure F))).charpoly.roots =
      Multiset.map (fun i => algebraMap F (AlgebraicClosure F) (a i)) Finset.univ.val := by
    apply psum_inj
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [psum_fin]; simp [card_roots_alg]
    · rw [← DworkFamily.G.JacobiEigenspaceCharacter.tr_pow_roots, tr_map, h k hk, psum_fin]
  apply Polynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  rw [← Matrix.charpoly_map, roots_alg, hs, prod_map_alg]

theorem traces_of_discr [CharZero F] (hd : M.charpoly.discr ≠ 0)
    (h : ∀ j, 0 < j → (((∏ i, (X - C (a i))) ^ j).sum fun k c => c * (M ^ k).trace) = 0) (k : ℕ) :
    (M ^ k).trace = ∑ i, a i ^ k := by
  classical
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  set φ := algebraMap F (AlgebraicClosure F)
  set s := (M.map φ).charpoly.roots with hsdef
  set t := Multiset.map (fun i => φ (a i)) Finset.univ.val with htdef
  set g := (∏ i, (X - C (a i))).map φ with hg
  have hcs : Multiset.card s = m := card_roots_alg M (AlgebraicClosure F)
  have hnd : s.Nodup := by
    apply Polynomial.nodup_roots
    rw [Matrix.charpoly_map]
    exact (sep_of_discr (Matrix.charpoly_monic M) hd).map
  have hu : s.map (fun b => g.eval b) = Multiset.replicate m 0 := by
    apply psum_inj
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hcs]
    · have e := sum_eval M (AlgebraicClosure F) ((∏ i, (X - C (a i))) ^ j)
      rw [h j hj, map_zero, Polynomial.map_pow] at e
      simp only [Polynomial.eval_pow] at e
      rw [Multiset.map_map]
      simp only [Function.comp_def, Multiset.map_replicate, Multiset.sum_replicate, zero_pow hj.ne', smul_zero]
      exact e.symm
  have hsub : s ⊆ t := by
    intro b hb
    have h0 : g.eval b = 0 :=
      Multiset.eq_of_mem_replicate (hu ▸ Multiset.mem_map_of_mem (fun b => g.eval b) hb)
    rw [hg, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, -, hi⟩ := h0
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hi
    exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, hi.symm⟩
  have hst : s = t := Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).2 hsub)
    (by simp [htdef, hcs])
  apply φ.injective
  rw [← tr_map, DworkFamily.G.JacobiEigenspaceCharacter.tr_pow_roots, ← hsdef, hst, htdef, psum_fin]

theorem alg_all : ∀ (m : ℕ) (F : Type) [Field F] [CharZero F] (M : Matrix (Fin m) (Fin m) F) (a : Fin m → F),
    ((∀ k, 0 < k → (M ^ k).trace = ∑ i, a i ^ k) → M.charpoly = ∏ i, (X - C (a i))) ∧
    (M.charpoly.discr ≠ 0 →
      (∀ j, 0 < j → (((∏ i, (X - C (a i))) ^ j).sum fun k c => c * (M ^ k).trace) = 0) →
      ∀ k, (M ^ k).trace = ∑ i, a i ^ k) :=
  fun _ _ _ _ M a => ⟨charpoly_of_traces M a, traces_of_discr M a⟩

end FramedDeformation.PowerTracesOfDiscriminant
end
end
