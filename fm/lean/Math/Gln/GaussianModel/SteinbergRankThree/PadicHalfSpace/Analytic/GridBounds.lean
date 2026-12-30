import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finsupp.Weight

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Finset IsUltrametricDist

variable [Datum] {x : ℕ → Cl} {k : ℕ} {B W : ℝ≥0} {a b : Cl}

theorem nnnorm_add_le_of_le (h : ‖a‖₊ ≤ B) (k : ‖b‖₊ ≤ B) : ‖a + b‖₊ ≤ B := (nnnorm_add_le_max ..).trans (max_le h k)
theorem nnnorm_sub_le_of_le (h : ‖a‖₊ ≤ B) (k : ‖b‖₊ ≤ B) : ‖a - b‖₊ ≤ B := sub_eq_add_neg a b ▸ nnnorm_add_le_of_le h (by simpa)

theorem nnnorm_eq_of_sub_lt (h : ‖a - b‖₊ < ‖b‖₊) : ‖a‖₊ = ‖b‖₊ := by
  simpa [h.le] using nnnorm_add_eq_max_of_nnnorm_ne_nnnorm h.ne

theorem nnnorm_le_of_hasSum {ι : Type*} {f : ι → Cl} (h : HasSum f a) (k : ∀ i, ‖f i‖₊ ≤ B) : ‖a‖₊ ≤ B :=
  h.tsum_eq ▸ nnnorm_tsum_le_of_forall_le k

theorem exists_nnnorm_between {a b : ℝ≥0} (h : a < b) : ∃ t : Cl, a < ‖t‖₊ ∧ ‖t‖₊ < b := by
  obtain ⟨c, l, h⟩ := exists_between h
  have p := l.pos
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt (ℓ : ℝ≥0) ((one_lt_div p).2 h)
  obtain ⟨m, u, v⟩ := exists_mem_Ico_zpow (pow_pos p n) one_lt_ell
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq ((ℓ : Cl)⁻¹ ^ (m + 1)) (n := n)
    (Nat.pos_of_ne_zero fun e => one_lt_ell.not_gt (by rwa [e, pow_zero] at k))
  have e : ‖t‖₊ ^ n = (ℓ : ℝ≥0) ^ (m + 1) := by rw [← nnnorm_pow, e, nnnorm_zpow, nnnorm_inv, nnnorm_ell, inv_inv]
  refine ⟨t, l.trans (lt_of_pow_lt_pow_left' n (e ▸ v)), lt_of_pow_lt_pow_left' n ?_⟩
  rw [div_pow, lt_div_iff₀' (pow_pos p n)] at k
  rw [e, zpow_add_one₀ ell_pos.ne']; exact (mul_le_mul_left u _).trans_lt k

open Polynomial in
theorem exists_weights (inj : Injective x) (int : ∀ j, ‖x j‖₊ ≤ 1) (h : ∀ i < k, ∏ j ∈ (range k).erase i, ‖x i - x j‖₊⁻¹ ≤ W) (m : ℕ) :
    ∃ w : ℕ → Cl, (∀ j < k, ‖w j‖₊ ≤ W) ∧ ∀ n < k, ∑ j ∈ range k, w j * x j ^ n = if m = n then 1 else 0 := by
  refine ⟨fun j => (Lagrange.basis (range k) x j).coeff m, fun i l => le_trans ?_ (h i l), fun n l => ?_⟩
  · simp only [Lagrange.basis]
    induction (range k).erase i using Finset.induction generalizing m with
    | empty => rw [prod_empty, coeff_one]; split <;> simp
    | insert j s n ih =>
      rw [prod_insert n, prod_insert n, Lagrange.basisDivisor, mul_assoc, coeff_C_mul, nnnorm_mul, nnnorm_inv, sub_mul, coeff_sub, coeff_C_mul]
      refine mul_le_mul_right (nnnorm_sub_le_of_le ?_ ((nnnorm_mul ..).trans_le (mul_le_of_le_one_of_le (int j) (ih m)))) _
      cases m <;> simp only [coeff_X_mul, coeff_X_mul_zero, ih, nnnorm_zero, zero_le]
  · have e := Lagrange.eq_interpolate (s := range k) (f := X ^ n) inj.injOn (by simpa)
    rw [← coeff_X_pow, e]; simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X]; simp only [mul_comm]

theorem coeff_le_of_nodes (inj : Injective x) (int : ∀ j, ‖x j‖₊ ≤ 1) (h : ∀ i < k, ∏ j ∈ (range k).erase i, ‖x i - x j‖₊⁻¹ ≤ W)
    {σ : Type*} [Fintype σ] {c : (σ →₀ ℕ) → Cl} (val : ∀ a : σ → ℕ, ∃ v, HasSum (fun β => c β * ∏ i, x (a i) ^ β i) v ∧ ‖v‖₊ ≤ B)
    (tail : ∀ β, k ≤ β.degree → ‖c β‖₊ ≤ B) {α : σ →₀ ℕ} (l : α.degree < k) : ‖c α‖₊ ≤ W ^ Fintype.card σ * B := by
  classical
  choose w b e using exists_weights inj int h
  choose v s val using val
  let A := Fintype.piFinset fun _ : σ => range k
  have u (v : (σ → ℕ) → Cl) (h : ∀ a, ‖v a‖₊ ≤ B) : ‖∑ a ∈ A, (∏ i, w (α i) (a i)) * v a‖₊ ≤ W ^ Fintype.card σ * B :=
    nnnorm_sum_le_of_forall_le fun a m => by
      rw [nnnorm_mul, nnnorm_prod]
      exact mul_le_mul' (prod_le_pow_card _ _ _ fun i _ => b _ _ (mem_range.1 (Fintype.mem_piFinset.1 m i))) (h a)
  have t := (hasSum_sum (s := A) fun a _ => (s a).mul_left (∏ i, w (α i) (a i))).sub (hasSum_ite_eq α (c α))
  refine le_of_eq_of_le (by simp) (nnnorm_sub_le_of_le (u v val) (nnnorm_le_of_hasSum t fun β => ?_))
  obtain n | n := le_or_gt k β.degree
  · rw [ite_eq_right (by rintro rfl; omega), sub_zero]
    refine u _ fun a => ?_
    rw [nnnorm_mul, nnnorm_prod]
    exact mul_le_of_le_of_le_one (tail β n) (prod_le_one fun i _ => (nnnorm_pow ..).trans_le (pow_le_one' (int _) _))
  · simp only [mul_left_comm _ (c β), ← mul_sum, ← prod_mul_distrib, A]
    rw [← prod_univ_sum (fun _ => range k) fun i j => w (α i) j * x j ^ β i]
    simp only [fun i => e (α i) _ ((β.le_degree i).trans_lt n), Fintype.prod_boole, ← Finsupp.ext_iff, eq_comm (a := α)]
    split <;> simp [*]

theorem exists_nodes : ∃ x : ℕ → Cl, (∀ j, ‖x j‖₊ ≤ 1) ∧ ∀ i j, i ≠ j → ‖x i - x j‖₊ = 1 := by
  obtain ⟨x, a, b⟩ := exists_seq_of_forall_finset_exists (fun a : Cl => ‖a‖₊ ≤ 1) (fun a b => ‖b - a‖₊ = 1) fun s h => by
    obtain rfl | n := s.eq_empty_or_nonempty
    · exact ⟨0, by simp⟩
    have d : 0 < (Lagrange.nodal s id).degree := by rw [Lagrange.degree_nodal]; exact_mod_cast n.card_pos
    obtain ⟨t, e⟩ := IsAlgClosed.exists_root (Lagrange.nodal s id - .C 1) (by rw [Polynomial.degree_sub_C d]; exact d.ne')
    have e : ∏ a ∈ s, ‖t - a‖₊ = 1 := by
      rw [← nnnorm_prod, show ∏ a ∈ s, (t - a) = 1 by simpa [sub_eq_zero, Lagrange.eval_nodal] using e, nnnorm_one]
    obtain ⟨a, m, l⟩ : ∃ a ∈ s, ‖t - a‖₊ ≤ 1 := by
      by_contra! k
      exact (prod_lt_prod_of_nonempty₀ (fun _ _ => one_pos) k n).ne (by simp [e])
    have l : ‖t‖₊ ≤ 1 := by simpa using nnnorm_add_le_of_le l (h a m)
    exact ⟨t, l, (prod_eq_one_iff_of_le_one fun a m => nnnorm_sub_le_of_le l (h a m)).1 e⟩
  exact ⟨x, a, fun i j n => n.lt_or_gt.elim (fun l => by rw [← neg_sub, nnnorm_neg, b _ _ l]) (b _ _)⟩

theorem nnnorm_natCast_inv {n : ℕ} (h : n ≠ 0) : ‖(n : Cl)‖₊⁻¹ = ℓ ^ padicValNat ℓ n := by
  ext
  rw [← map_natCast (algebraMap ℚ_[ℓ] Cl), nnnorm_algebraMap']
  simp [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h : (n : ℚ_[ℓ]) ≠ 0)]

theorem prod_nat_nodes (i : ℕ) (h : i < k) : ∏ j ∈ (range k).erase i, ‖(i : Cl) - j‖₊⁻¹ ≤ ℓ ^ k := by
  have f (n : ℕ) : ∏ j ∈ range n, ‖((j + 1 : ℕ) : Cl)‖₊⁻¹ ≤ ℓ ^ n := by
    rw [prod_inv_distrib, ← nnnorm_prod, ← Nat.cast_prod, prod_range_add_one_eq_factorial, nnnorm_natCast_inv n.factorial_ne_zero]
    exact pow_le_pow_right' one_lt_ell.le (padicValNat_factorial_le _ _)
  rw [show (range k).erase i = range i ∪ Ico (i + 1) k by grind, prod_union (by simp [disjoint_left]; omega), prod_Ico_eq_prod_range,
    ← prod_range_reflect]
  refine le_trans (le_of_eq ?_) ((mul_le_mul' (f i) (f (k - (i + 1)))).trans ((pow_add ..).ge.trans (pow_le_pow_right' one_lt_ell.le (by omega))))
  congr 1 <;> refine prod_congr rfl fun j m => ?_
  · rw [← Nat.cast_sub (by omega), show i - (i - 1 - j) = j + 1 by grind]
  · rw [← nnnorm_neg]; push_cast; ring_nf

end SteinbergRankThree.Half
