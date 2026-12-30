import Mathlib

namespace RamanujanBound.Average.Poles

open MvPolynomial Submodule

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem aeval_scale {ι S : Type*} [CommRing S] [Algebra K S] {q : MvPolynomial ι K} {e : ℕ} (h : q.IsHomogeneous e) (x : ι → S) (c : S) :
    aeval (fun i => x i * c) q = aeval x q * c ^ e := by
  simp only [aeval_def, eval₂_eq, Finset.sum_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
  exact Finset.sum_congr rfl fun d m => by rw [← h.degree_eq_sum_deg_support m]

variable (K F) in
theorem exists_relation [FinTrdeg K F] : ∃ n : ℕ, ∀ (ι : Type) [Fintype ι] (x : ι → F), n < Fintype.card ι →
    ∃ (e : ℕ) (q : MvPolynomial ι K), q ≠ 0 ∧ q.IsHomogeneous e ∧ aeval x q = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg K (Polynomial F) = n := Cardinal.lt_aleph0.1 <| by
    rw [← trdeg_add_eq K F]; exact Cardinal.add_lt_aleph0 (trdeg_lt_aleph0 K F) trdeg_lt_aleph0_of_finiteType
  refine ⟨n, fun ι _ x l => ?_⟩
  by_contra! H
  have : AlgebraicIndependent K fun i => Polynomial.C (x i) * .X := algebraicIndependent_iff.2 fun q z => by
    rw [← q.sum_homogeneousComponent] at z ⊢
    refine Finset.sum_eq_zero fun e m => not_not.1 fun ne => H e _ ne (homogeneousComponent_isHomogeneous ..) ?_
    have c (r : MvPolynomial ι K) : aeval (fun i => Polynomial.C (x i)) r = .C (aeval x r) := (comp_aeval_apply x (Polynomial.CAlgHom (R := K)) r).symm
    simpa only [map_sum, aeval_scale (homogeneousComponent_isHomogeneous ..), c, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, m, ite_true, Polynomial.coeff_zero] using congr(Polynomial.coeff $z e)
  exact l.not_ge (by simpa [hn] using this.cardinalMk_le_trdeg)

def Reduces (W V : Submodule K F) : Prop := W ≤ V ∧ ∃ e : ℕ, V * V ^ e ≤ W * V ^ e

variable {U V W : Submodule K F}

theorem pow_mul_le (h : V * U ≤ W * U) : ∀ r : ℕ, V ^ r * U ≤ W ^ r * U
  | 0 => le_rfl
  | r + 1 => by grw [pow_succ, mul_assoc, h, mul_left_comm, pow_mul_le h r, ← mul_assoc, ← pow_succ']

theorem Reduces.trans : Reduces U W → Reduces W V → Reduces U V := fun ⟨l, d, a⟩ ⟨l', e, b⟩ => ⟨l.trans l', d + e, by
  grw [pow_add, ← mul_assoc, ← pow_succ', pow_mul_le b, pow_succ', a, l', mul_assoc]⟩

theorem reduces_of_relation {ι : Type} {x : ι → F} {a : ι → K} {y : F} (hV : V = span K (.range x)) (hy : y ∈ V) (l : W ≤ V)
    (hW : ∀ i, x i - a i • y ∈ W) {q : MvPolynomial ι K} {e : ℕ} (hq : q.IsHomogeneous (e + 1)) (z : aeval x q = 0) (n : aeval a q ≠ 0) :
    Reduces W V := by
  have im (d : ℕ) : V ^ d = (homogeneousSubmodule ι K 1 ^ d).map (aeval x).toLinearMap := by
    rw [Submodule.map_pow, homogeneousSubmodule_one_eq_span_X, map_span, ← Set.range_comp, hV]; simp [Function.comp_def]
  have one r (h : r ∈ homogeneousSubmodule ι K 1) : aeval x r - aeval a r • y ∈ W := by
    rw [homogeneousSubmodule_one_eq_span_X] at h
    exact (span_le (p := W.comap ((aeval x).toLinearMap - (aeval (R := K) a).toLinearMap.smulRight y))).2 (by rintro _ ⟨i, rfl⟩; simpa using hW i) h
  have key (d : ℕ) : ∀ r ∈ homogeneousSubmodule ι K 1 ^ (d + 1), aeval x r - aeval a r • y ^ (d + 1) ∈ W * V ^ d := by
    induction d with
    | zero => simpa only [zero_add, pow_one, pow_zero, mul_one] using one
    | succ d ih =>
      refine fun r h => Submodule.mul_induction_on h (fun u hu v hv => ?_) fun u v hu hv => ?_
      · have m : aeval x u ∈ V ^ (d + 1) := im _ ▸ ⟨u, hu, rfl⟩
        have m' := mul_mem_mul (ih u hu) (V.smul_mem (aeval a v) hy)
        rw [mul_assoc, ← _root_.pow_succ] at m'
        convert add_mem (mul_mem_mul (one v hv) m) m' using 1
        simp only [map_mul, Algebra.smul_def]; ring
      · convert add_mem hu hv using 1
        simp only [map_add]; module
  refine ⟨l, e, ?_⟩
  have p := key e q (by rwa [homogeneousSubmodule_one_pow])
  rw [z, zero_sub, neg_mem_iff, smul_mem_iff _ n] at p
  rw [← _root_.pow_succ', im]
  rintro _ ⟨r, h, rfl⟩
  exact (sub_mem_iff_left _ (smul_mem _ _ p)).1 (key e r h)

variable (K F) in
theorem exists_reduces [Infinite K] [FinTrdeg K F] : ∃ n : ℕ, ∀ V : Submodule K F, V.FG → ∃ x : Fin n → F, Reduces (span K (.range x)) V := by
  obtain ⟨n, H⟩ := exists_relation K F
  refine ⟨n, fun V fg => ?_⟩
  obtain ⟨r, x, rfl⟩ : ∃ (r : ℕ) (x : Fin (n + r) → F), span K (.range x) = V := by
    obtain ⟨r, x, rfl⟩ := fg_iff_exists_fin_generating_family.1 fg
    refine ⟨r, Fin.append 0 x, le_antisymm (span_le.2 (Set.range_subset_iff.2 fun i => ?_)) (span_mono ?_)⟩
    · cases i using Fin.addCases
      exacts [by simp, subset_span (by simp)]
    · exact Set.range_subset_iff.2 fun i => ⟨Fin.natAdd n i, by simp⟩
  clear fg
  induction r with
  | zero => exact ⟨x, le_rfl, 0, le_rfl⟩
  | succ r ih =>
    obtain ⟨e, q, ne, hq, z⟩ := H _ x (by simp)
    let o := Fin.last (n + r)
    obtain ⟨a, ha⟩ : ∃ a, eval a (q * X o) ≠ 0 := not_forall.1 fun h => mul_ne_zero ne (X_ne_zero o) (MvPolynomial.funext h)
    have ao : a o ≠ 0 := fun h => ha (by simp [h])
    have m i : x i ∈ span K (.range x) := subset_span ⟨i, rfl⟩
    refine (ih fun i => x i.castSucc - a i.castSucc • (a o)⁻¹ • x o).imp fun _ h => h.trans <|
      reduces_of_relation (a := a) rfl (smul_mem _ (a o)⁻¹ (m o)) ?_ (Fin.lastCases ?_ fun i => subset_span ⟨i, rfl⟩)
        (hq.mul (isHomogeneous_X K o)) (by simp [z]) ha
    · exact span_le.2 (Set.range_subset_iff.2 fun i => sub_mem (m _) (smul_mem _ _ (smul_mem _ _ (m _))))
    · exact (sub_eq_zero.2 (smul_inv_smul₀ ao (x o)).symm).symm ▸ zero_mem _

end RamanujanBound.Average.Poles
