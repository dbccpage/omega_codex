import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.GaussSeminorm

noncomputable section

namespace SteinbergRankThree.Coordinates
open Finset Polynomial

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F]

def lagrange (z : Fin 3 → F) (m s k : ℕ) : Polynomial F := Lagrange.basis (Finset.range (ℓ ^ (3 * (m + s)))) (fun i => dot z (node m i)) k

def lagrangeInterpolant (z : Fin 3 → F) (m : ℕ) (j : Fin 3) : Polynomial F := ∑ k ∈ Finset.range (ℓ ^ (3 * m)), node m k j • lagrange z m 0 k

theorem natDegree_lagrange_lt (z : Fin 3 → F) {m s k} (l : k < ℓ ^ (3 * (m + s))) : (lagrange z m s k).natDegree < ℓ ^ (3 * (m + s)) := by
  have (x y : F) : (Lagrange.basisDivisor x y).natDegree ≤ 1 := by grw [Lagrange.basisDivisor, natDegree_C_mul_le, natDegree_X_sub_C]
  grw [lagrange, Lagrange.basis, natDegree_prod_le, this]
  simpa using card_erase_lt_of_mem (mem_range.2 l)

theorem natDegree_lagrangeInterpolant_lt (z : Fin 3 → F) (m j) : (lagrangeInterpolant z m j).natDegree < ℓ ^ (3 * m) := by
  refine (natDegree_sum_le_of_forall_le _ _ fun k c => (natDegree_smul_le ..).trans (Nat.le_sub_one_of_lt ?_)).trans_lt (Nat.sub_one_lt (NeZero.ne _))
  exact natDegree_lagrange_lt z (s := 0) (mem_range.1 c)

theorem map_lagrangeInterpolant {F' : Type} [NontriviallyNormedField F'] [NormedAlgebra ℚ_[ℓ] F'] (φ : F →ₐ[ℚ_[ℓ]] F') (z : Fin 3 → F) (m j) :
    (lagrangeInterpolant z m j).map (φ : F →+* F') = lagrangeInterpolant (fun j => φ (z j)) m j := by
  simp [lagrangeInterpolant, lagrange, Lagrange.basis, Lagrange.basisDivisor, Algebra.smul_def, Polynomial.map_sum, Polynomial.map_prod, dot_apply]

private theorem one_lt_ell : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 Datum.prime.out.one_lt

section
variable [IsUltrametricDist F] {z : Fin 3 → F} {B ρ : ℝ} {m s k : ℕ}

omit [Datum] [NormedAlgebra ℚ_[ℓ] F] in
theorem coeff_taylor_basis_le (p : 0 ≤ ρ) (x y : F) (v : ℕ → F) (S : Finset ℕ) (n : ℕ) :
    ‖((∏ i ∈ S, Lagrange.basisDivisor y (v i)).taylor x).coeff n‖ * ρ ^ n ≤ ∏ i ∈ S, max ρ ‖x - v i‖ / ‖y - v i‖ := by
  induction S using Finset.induction_on generalizing n with
  | empty => cases n <;> simp [coeff_one]
  | insert i S c H =>
    rw [prod_insert c, prod_insert c, taylor_mul]
    generalize (∏ i ∈ S, Lagrange.basisDivisor y (v i)).taylor x = q at H ⊢
    have e : (Lagrange.basisDivisor y (v i)).taylor x * q = C (y - v i)⁻¹ * (X * q + C (x - v i) * q) := by
      simp only [Lagrange.basisDivisor, taylor_mul, map_sub, taylor_C, taylor_X]; ring
    rw [e, coeff_C_mul, norm_mul, norm_inv, div_eq_inv_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    grw [coeff_add, IsUltrametricDist.norm_add_le_max, max_mul_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · cases n with
      | zero => simp only [coeff_X_mul_zero, norm_zero, zero_mul]; positivity
      | succ n => grw [coeff_X_mul, pow_succ, ← mul_assoc, H, ← le_max_left ρ ‖x - v i‖, mul_comm]
    · grw [coeff_C_mul, norm_mul, mul_assoc, H, ← le_max_right ρ ‖x - v i‖]

theorem HasBoundedDistortion.prod_run_eq (h : HasBoundedDistortion z B) (l : B / ℓ ^ s ≤ ρ) {x y : Row} (a : x ∈ levelSubgroup₈ m) (b : y ∈ levelSubgroup₈ m) :
    ∏ i ∈ range (ℓ ^ (3 * (m + s))), max ρ ‖dot z (x - node m i)‖ = ∏ i ∈ range (ℓ ^ (3 * (m + s))), max ρ ‖dot z (y - node m i)‖ := by
  have := h.pos; have := one_lt_ell
  choose g c e using fun i => exists_node (add_mem (sub_mem b a) (node_mem m i)) (m + s)
  have I : Set.InjOn g (range (ℓ ^ (3 * (m + s)))) := fun i u j v q => by
    refine (norm_node_sub_le (m := m).1 ?_).eq_of_lt_of_lt (mem_range.1 u) (mem_range.1 v)
    convert (IsUltrametricDist.norm_add_le_max ..).trans (max_le (e i) ((norm_neg _).trans_le (e j))) using 2
    rw [q]; abel
  have M : Set.MapsTo g (range (ℓ ^ (3 * (m + s)))) (range (ℓ ^ (3 * (m + s)))) := fun i _ => mem_range.2 (c i)
  refine prod_nbij g M I (surjOn_of_injOn_of_card_le g M I le_rfl) fun i _ => ?_
  have K {u v : F} (k : ‖u - v‖ ≤ ρ) : max ρ ‖u‖ ≤ max ρ ‖v‖ :=
    max_le (le_max_left ..) (by grw [← k, ← IsUltrametricDist.norm_add_le_max, sub_add_cancel])
  have : ‖dot z (y - node m (g i)) - dot z (x - node m i)‖ ≤ ρ := by
    grw [← map_sub, (h _).1, show y - node m (g i) - (x - node m i) = y - x + node m i - node m (g i) by abel, e, ← l, pow_add]
    exact le_of_eq (by field_simp)
  exact (K (by rwa [norm_sub_rev])).antisymm (K this)

omit [IsUltrametricDist F] in
theorem HasBoundedDistortion.prod_run_le (h : HasBoundedDistortion z B) {t : ℕ} (l : B * ρ ≤ ℓ ^ t / ℓ ^ s) (c : k < ℓ ^ (3 * (m + s))) :
    ∏ i ∈ (range (ℓ ^ (3 * (m + s)))).erase k, max ρ ‖dot z (node m k - node m i)‖ / ‖dot z (node m k - node m i)‖ ≤ (ℓ ^ t : ℝ) ^ ℓ ^ (3 * t) := by
  have b := h.pos; have L := one_lt_ell
  have T : (1 : ℝ) ≤ ℓ ^ t := one_le_pow₀ L.le
  trans ∏ i ∈ (range (ℓ ^ (3 * (m + s)))).erase k, if k ≡ i [MOD ℓ ^ (3 * (m + s - t))] then (ℓ ^ t : ℝ) else 1
  · gcongr with i u
    refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
    split_ifs with e
    · refine max_le (le_of_mul_le_mul_left ?_ b) (le_mul_of_one_le_left (norm_nonneg _) T)
      have := le_of_not_ge fun q => ne_of_mem_erase u (((norm_node_sub_le (m := m)).1 q).eq_of_lt_of_lt c (mem_range.1 (mem_of_mem_erase u))).symm
      grw [l, mul_left_comm, ← (h _).2, ← this, pow_add]; exact le_of_eq (by field_simp)
    · rw [one_mul]; refine max_le (le_of_mul_le_mul_left ?_ b) le_rfl
      have : m + s - t ≠ 0 := fun q => e (by simp [q, Nat.modEq_one])
      grw [l, ← (h _).2, ← le_of_not_ge (mt (norm_node_sub_le (m := m)).1 e), div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ L.le (by omega)
  · rw [← prod_filter, prod_const]
    refine pow_le_pow_right₀ T ((card_le_card_of_injOn (· / ℓ ^ (3 * (m + s - t))) (fun i u => ?_) fun i u j v e => ?_).trans (card_range _).le)
    · refine mem_range.2 (Nat.div_lt_of_lt_mul ((mem_range.1 (mem_of_mem_erase (mem_filter.1 u).1)).trans_le ?_))
      rw [← pow_add]; exact Nat.pow_le_pow_right (NeZero.pos _) (by omega)
    · exact Nat.ext_div_modEq e ((mem_filter.1 u).2.symm.trans (mem_filter.1 v).2)

end

theorem exists_lagrange_le {B K : ℝ} (l : B ≤ K) : ∃ C ≥ (1 : ℝ),
    ∀ (F : Type) [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] (z : Fin 3 → F), HasBoundedDistortion z B →
    ∀ m s, ∀ k < ℓ ^ (3 * (m + s)), ∀ x ∈ levelSubgroup₈ m, ∀ n,
      max (K / ℓ ^ s) ‖dot z (x - node m k)‖ * (‖((lagrange z m s k).taylor (dot z x)).coeff n‖ * (K / ℓ ^ s) ^ n) ≤ C * (K / ℓ ^ s) := by
  obtain ⟨t, T⟩ := pow_unbounded_of_one_lt (B * K) one_lt_ell
  refine ⟨(ℓ ^ t) ^ ℓ ^ (3 * t), one_le_pow₀ (one_le_pow₀ one_lt_ell.le), fun F _ _ _ z h m s k c x a n => ?_⟩
  have := h.pos.trans_le l
  have p : 0 ≤ K / ℓ ^ s := by positivity
  have e := h.prod_run_eq (s := s) (ρ := K / ℓ ^ s) (by gcongr) a (node_mem m k)
  rw [← mul_prod_erase _ _ (mem_range.2 c), ← mul_prod_erase _ _ (mem_range.2 c), sub_self, map_zero, norm_zero, max_eq_left p] at e
  grw [lagrange, Lagrange.basis, coeff_taylor_basis_le p, ← h.prod_run_le (ρ := K / ℓ ^ s) (t := t) (by grw [← mul_div_assoc, T]) c]
  simp only [← map_sub, prod_div_distrib]
  rw [← mul_div_assoc, e, mul_div_assoc, mul_comm]

theorem exists_lagrangeInterpolant_le (B : ℝ) {r : ℝ} (p : 0 ≤ r) : ∃ C ≥ (1 : ℝ),
    ∀ (F : Type) [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] (z : Fin 3 → F), HasBoundedDistortion z B →
    ∀ m, ∀ x ∈ levelSubgroup₈ m, ∀ j n, ‖((lagrangeInterpolant z m j).taylor (dot z x) - .C (algebraMap _ F (x j))).coeff n‖ * r ^ n ≤ C := by
  obtain ⟨C, c, H⟩ := exists_lagrange_le (le_max_left B r)
  refine ⟨max 1 (B * (C * max B r)), le_max_left .., fun F _ _ _ z h m x hx j n => le_max_of_le_right ?_⟩
  have b := h.pos
  have S : (range (ℓ ^ (3 * m))).Nonempty := nonempty_range_iff.2 (NeZero.ne _)
  have one : ∑ k ∈ range (ℓ ^ (3 * m)), lagrange z m 0 k = 1 := Lagrange.sum_basis (h.injective.comp (node_injective m)).injOn S
  have e : (lagrangeInterpolant z m j).taylor (dot z x) - .C (algebraMap _ F (x j)) =
      ∑ k ∈ range (ℓ ^ (3 * m)), (node m k j - x j) • (lagrange z m 0 k).taylor (dot z x) := by
    simp only [sub_smul, sum_sub_distrib, ← smul_sum, ← map_sum, one]
    simp [lagrangeInterpolant, Algebra.smul_def]
  obtain ⟨k, l, u⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty S
    fun k => ((node m k j - x j) • (lagrange z m 0 k).taylor (dot z x)).coeff n
  have := H F z h m 0 k (mem_range.1 l) x hx n
  simp only [pow_zero, div_one] at this
  grw [e, finsetSum_coeff, u, coeff_smul, norm_smul, ← this, mul_assoc, ← mul_assoc B, norm_sub_rev]
  gcongr
  · grw [← le_max_right, ← (h _).2]; exact norm_le_pi_norm (x - node m k) j
  · exact le_max_right ..

end SteinbergRankThree.Coordinates
