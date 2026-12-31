import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.Tactic.Ring
import Mathlib
section

open Polynomial

namespace FramedDeformation.PolynomialPseudoDivision

theorem pdiv {S : Type} [CommRing S] (m : ℕ) (hm : 1 ≤ m) (χ : S[X]) (hχ : χ.natDegree ≤ m) :
    ∀ (n : ℕ) (F : S[X]), F.natDegree ≤ n →
      ∃ Q R : S[X], C (χ.coeff m) ^ (n + 1) * F = Q * χ + R ∧ R.natDegree < m := by
  intro n
  induction n with
  | zero =>
    intro F hF
    refine ⟨0, C (χ.coeff m) ^ 1 * F, by ring, ?_⟩
    exact lt_of_le_of_lt ((natDegree_mul_le).trans (by simp [hF])) hm
  | succ n ih =>
    intro F hF
    by_cases hnm : n + 1 < m
    · refine ⟨0, C (χ.coeff m) ^ (n + 1 + 1) * F, by ring, ?_⟩
      refine lt_of_le_of_lt ((natDegree_mul_le).trans ?_) hnm
      rw [← C_pow, natDegree_C]; simpa using hF
    · have hnm : m ≤ n + 1 := by omega
      set a := F.coeff (n + 1)
      set F' := C (χ.coeff m) * F - C a * (X ^ (n + 1 - m) * χ) with hF'
      have hdeg : F'.natDegree ≤ n := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        have hk' : n + 1 ≤ k := by exact_mod_cast hk
        rw [hF', coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
        rcases hk'.lt_or_eq with h | h
        · have h1 : F.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          have h2 : χ.coeff (k - (n + 1 - m)) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          simp [h1, h2]
        · subst h
          have : n + 1 - (n + 1 - m) = m := by omega
          rw [if_pos (by omega), this]; ring
      obtain ⟨Q, R, hQR, hR⟩ := ih F' hdeg
      refine ⟨Q + C (χ.coeff m) ^ (n + 1) * C a * X ^ (n + 1 - m), R, ?_, hR⟩
      have e : C (χ.coeff m) ^ (n + 1 + 1) * F =
          C (χ.coeff m) ^ (n + 1) * F' + C (χ.coeff m) ^ (n + 1) * (C a * (X ^ (n + 1 - m) * χ)) := by
        rw [hF']; ring
      rw [e, hQR]; ring

end FramedDeformation.PolynomialPseudoDivision
end
section

open Polynomial Finset

namespace FramedDeformation.DiscriminantRootProduct

variable {K : Type} [Field K]

theorem der_root (m : ℕ) (t : Fin m → K) (i : Fin m) :
    (∏ j, (X - C (t j))).derivative.eval (t i) = ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
  have h := Lagrange.eval_nodal_derivative_eval_node_eq (s := (Finset.univ : Finset (Fin m)))
    (v := t) (Finset.mem_univ i)
  rw [Lagrange.eval_nodal] at h
  exact h

theorem erase_split {m : ℕ} (g : Fin m → K) (i : Fin m) :
    ∏ j ∈ Finset.univ.erase i, g j = (∏ j ∈ Ioi i, g j) * ∏ j ∈ Iio i, g j := by
  rw [← Finset.prod_union]
  · congr 1
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
    exact ne_iff_lt_or_gt.trans (or_comm)
  · exact Finset.disjoint_left.2 fun j h1 h2 => by
      simp only [mem_Ioi, mem_Iio] at h1 h2; exact absurd (h1.trans h2) (lt_irrefl _)

theorem swap_prod {m : ℕ} (t : Fin m → K) :
    ∏ i, ∏ j ∈ Iio i, (t i - t j) = (Matrix.vandermonde t).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_comm' (by intro x y; simp only [mem_univ, true_and, mem_Iio, mem_Ioi, and_true])

theorem prod_sq {m : ℕ} (t : Fin m → K) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, (t i - t j)) ^ 2 = (Matrix.vandermonde t).det ^ 4 := by
  simp_rw [erase_split]
  rw [Finset.prod_mul_distrib, swap_prod, mul_pow]
  have h2 : (∏ i, ∏ j ∈ Ioi i, (t i - t j)) ^ 2 = (Matrix.vandermonde t).det ^ 2 := by
    rw [Matrix.det_vandermonde, ← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by ring
  rw [h2]; ring

end FramedDeformation.DiscriminantRootProduct

namespace FramedDeformation.DiscriminantRootProduct
variable {K : Type} [Field K]

theorem sign_sq (k : ℕ) (a b : K) (h : a = (-1) ^ k * 1 * b) : b ^ 2 = a ^ 2 := by
  rw [h, mul_one, mul_pow, ← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]

theorem disc_v (m : ℕ) (t : Fin m → K) :
    (∏ i, (X - C (t i))).discr ^ 2 = (Matrix.vandermonde t).det ^ 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.univ_eq_empty, Finset.prod_empty, ← C_1, discr_C, Matrix.det_fin_zero]; simp
  obtain ⟨f, hf⟩ : ∃ f : K[X], f = ∏ i, (X - C (t i)) := ⟨_, rfl⟩
  rw [← hf]
  have hmon : f.Monic := hf ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (t i)
  have hdeg : f.natDegree = m := by
    rw [hf, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (t i)]; simp
  have hpos : 0 < f.degree := by rw [← natDegree_pos_iff_degree_pos, hdeg]; exact hm
  have hres := resultant_deriv hpos
  rw [hmon.leadingCoeff] at hres
  have hn : f.derivative.natDegree ≤ m - 1 := hdeg ▸ natDegree_derivative_le f
  have hprod : f.resultant f.derivative f.natDegree (f.natDegree - 1) = ∏ i, eval (t i) f.derivative := by
    have := resultant_prod_left (Finset.univ) (fun i => X - C (t i)) f.derivative (m - 1) (by simp) hn
    rw [← hf, hdeg] at this
    rw [hdeg, this]
    refine prod_congr rfl fun i _ => ?_
    rw [natDegree_X_sub_C, resultant_X_sub_C_left (r := t i) (hg := hn)]
  rw [hprod] at hres
  rw [sign_sq _ _ _ hres]
  subst hf
  simp only [der_root m t]
  exact prod_sq t

end FramedDeformation.DiscriminantRootProduct
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.GramSpanDeterminant
variable {K : Type} [NormedField K] [IsUltrametricDist K]

def closedUnitBallSubring₇ (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a‖ ≤ 1 at ha; change ‖b‖ ≤ 1 at hb; change ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem det_le {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  let M' : Matrix n n (closedUnitBallSubring₇ K) := fun i j => ⟨M i j, h i j⟩
  have hM : (closedUnitBallSubring₇ K).subtype.mapMatrix M' = M := by ext i j; rfl
  rw [← hM, ← RingHom.map_det]
  exact (M'.det).2

theorem adj_le {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (h : ∀ i j, ‖M i j‖ ≤ 1) (i j : n) : ‖M.adjugate i j‖ ≤ 1 := by
  let M' : Matrix n n (closedUnitBallSubring₇ K) := fun i j => ⟨M i j, h i j⟩
  have hM : (closedUnitBallSubring₇ K).subtype.mapMatrix M' = M := by ext i j; rfl
  rw [← hM, ← RingHom.map_adjugate]
  exact (M'.adjugate i j).2

theorem trace_mul_le {n : Type} [Fintype n] (P Q : Matrix n n K) (hP : ∀ i j, ‖P i j‖ ≤ 1)
    (hQ : ∀ i j, ‖Q i j‖ ≤ 1) : ‖(P * Q).trace‖ ≤ 1 := by
  unfold Matrix.trace
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hP _ _) (norm_nonneg _) (hQ _ _)

def gram {ι n : Type} [Fintype n] (B : ι → Matrix n n K) : Matrix ι ι K :=
  Matrix.of fun i i' => (B i * B i').trace

omit [IsUltrametricDist K] in
theorem gram_mulVec {ι n : Type} [Fintype ι] [Fintype n] (B : ι → Matrix n n K) (c : ι → K) :
    gram B *ᵥ c = fun i => (B i * ∑ j, c j • B j).trace := by
  ext i
  simp only [gram, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_comm]

omit [IsUltrametricDist K] in
theorem span_top {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n K) (hcard : Fintype.card ι = Fintype.card n * Fintype.card n)
    (hG : (gram B).det ≠ 0) : Submodule.span K (Set.range B) = ⊤ := by
  have hli : LinearIndependent K B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hG (v := c) (by rw [gram_mulVec, hc]; ext i; simp)
    exact fun i => congrFun h0 i
  refine hli.span_eq_top_of_card_eq_finrank' ?_
  rw [Module.finrank_matrix, Module.finrank_self, hcard]; ring

end FramedDeformation.GramSpanDeterminant
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.DeterminantExpansionCoeff
open FramedDeformation.GramSpanDeterminant
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem coeff {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n K) (hB : ∀ i p q, ‖B i p q‖ ≤ 1)
    (hsp : Submodule.span K (Set.range B) = ⊤) (Y : Matrix n n K) (hY : ∀ p q, ‖Y p q‖ ≤ 1) :
    ∃ c : ι → K, ∑ i, c i • B i = Y ∧ ∀ i, ‖(gram B).det * c i‖ ≤ 1 := by
  have hmem : Y ∈ Submodule.span K (Set.range B) := by rw [hsp]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  refine ⟨c, hc, fun i => ?_⟩
  have hv : gram B *ᵥ c = fun i => (B i * Y).trace := by rw [gram_mulVec, hc]
  have hd : (gram B).det • c = (gram B).adjugate *ᵥ (fun i => (B i * Y).trace) := by
    rw [← hv, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun hd i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  rw [hi, Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  have hG : ∀ a b, ‖gram B a b‖ ≤ 1 := fun a b => trace_mul_le _ _ (hB a) (hB b)
  rw [norm_mul]
  exact mul_le_one₀ (adj_le _ hG i j) (norm_nonneg _) (trace_mul_le _ _ (hB j) hY)

omit [IsUltrametricDist K] in
theorem det_expand {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (C : n → ι → K) (v : ι → n → K) :
    (Matrix.of fun q => ∑ i, C q i • v i).det =
      ∑ σ : n → ι, (∏ q, C q (σ q)) * (Matrix.of fun q => v (σ q)).det := by
  change Matrix.detRowAlternating (fun q => ∑ i, C q i • v i) = _
  have h1 := (Matrix.detRowAlternating (n := n) (R := K)).toMultilinearMap.map_sum
    (fun q i => C q i • v i)
  rw [AlternatingMap.coe_multilinearMap] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [AlternatingMap.map_smul_univ, smul_eq_mul]
  rfl

end FramedDeformation.DeterminantExpansionCoeff
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.GramBasisSelection
open FramedDeformation.GramSpanDeterminant FramedDeformation.DeterminantExpansionCoeff
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem gen {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Nonempty ι]
    (B : ι → Matrix n n K) (x : n → K) (hB : ∀ i p q, ‖B i p q‖ ≤ 1)
    (hcard : Fintype.card ι = Fintype.card n * Fintype.card n) (p0 : n) :
    ∃ σ : n → ι, ‖(gram B).det * x p0‖ ^ Fintype.card n ≤
      ‖(Matrix.of fun p q => (B (σ q) *ᵥ x) p).det‖ := by
  by_cases hd : (gram B).det = 0
  · refine ⟨fun _ => Classical.arbitrary ι, ?_⟩
    rw [hd, zero_mul, norm_zero]
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
    · have : IsEmpty n := Fintype.card_eq_zero_iff.1 h
      rw [h, pow_zero, Matrix.det_isEmpty, norm_one]
    · rw [zero_pow h.ne']; exact norm_nonneg _
  have hsp := span_top B hcard hd
  have hc : ∀ q : n, ∃ c : ι → K, ∑ i, c i • B i = Matrix.single q p0 1 ∧
      ∀ i, ‖(gram B).det * c i‖ ≤ 1 := fun q => coeff B hB hsp _ (fun a b => by
        rw [Matrix.single_apply]; split_ifs <;> simp)
  choose c hc1 hc2 using hc
  set d := (gram B).det with hdd
  have hrow : ∀ q, ∑ i, (d * c q i) • (B i *ᵥ x) = Pi.single q (d * x p0) := by
    intro q
    have : ∑ i, (d * c q i) • (B i *ᵥ x) = (d • ∑ i, c q i • B i) *ᵥ x := by
      rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mulVec, mul_smul]
    rw [this, hc1, Matrix.smul_mulVec, Matrix.single_mulVec]
    ext p
    by_cases hp : p = q
    · subst hp; simp
    · simp [hp]
  have hdiag : (Matrix.of fun q => ∑ i, (d * c q i) • (B i *ᵥ x)) =
      Matrix.diagonal fun _ => d * x p0 := by
    ext q p
    rw [Matrix.of_apply, hrow, Matrix.diagonal_apply]
    by_cases hp : p = q
    · subst hp; simp
    · simp [hp, Ne.symm hp]
  have hexp := det_expand (fun q i => d * c q i) (fun i => B i *ᵥ x)
  rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hexp
  obtain ⟨σ, -, hσ⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset (n → ι))
    (fun σ => (∏ q, d * c q (σ q)) * (Matrix.of fun q => B (σ q) *ᵥ x).det)
  refine ⟨σ, ?_⟩
  have ht : (Matrix.of fun p q => (B (σ q) *ᵥ x) p).det = (Matrix.of fun q => B (σ q) *ᵥ x).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [← norm_pow, hexp, ht]
  refine hσ.trans ?_
  rw [norm_mul]
  have hp : ‖∏ q, d * c q (σ q)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun q _ => hc2 q (σ q))
  calc _ ≤ 1 * ‖(Matrix.of fun q => B (σ q) *ᵥ x).det‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = _ := one_mul _

end FramedDeformation.GramBasisSelection
end
end
