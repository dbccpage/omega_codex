import Mathlib

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial Matrix Finset

variable {K L : Type*} [Field K] [Field L] {n : ℕ} {A B : Matrix (Fin 2) (Fin 2) K}

def sym (n : ℕ) (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  .of fun i j => ((C (A 0 0) + C (A 0 1) * X) ^ (n - i) * (C (A 1 0) + C (A 1 1) * X) ^ i.1).coeff j

theorem sym_map (f : K →+* L) : (sym n A).map f = sym n (A.map f) := by
  ext i j; simp [sym, ← coeff_map]

theorem continuous_sym [TopologicalSpace K] [IsTopologicalRing K] : Continuous (sym (K := K) n) := by
  let S : Submonoid (Matrix (Fin 2) (Fin 2) K → K[X]) := ⟨⟨{P | ∀ j, Continuous fun A => (P A).coeff j}, fun h h' j => by
    simp only [Pi.mul_apply, coeff_mul]; exact continuous_finsetSum _ fun _ _ => (h _).mul (h' _)⟩, fun _ => continuous_const (y := coeff 1 _)⟩
  have l (i : Fin 2) : (fun A : Matrix _ _ K => C (A i 0) + C (A i 1) * X) ∈ S := fun j => by
    simp only [coeff_add, coeff_C_mul, coeff_C]; split_ifs <;> fun_prop
  exact continuous_matrix fun i j => mul_mem (pow_mem (l 0) (n - i)) (pow_mem (l 1) i) j

def monomials (n : ℕ) (v : Fin 2 → K) (i : Fin (n + 1)) : K := v 0 ^ (n - i) * v 1 ^ i.1

theorem sym_last (i) : sym n A i (.last n) = A 0 1 ^ (n - i) * A 1 1 ^ i.1 := by
  have d (a b : K) : (C a + C b * X).natDegree ≤ 1 := by compute_degree
  have := coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le (n - i) (d (A 0 0) (A 0 1))) (natDegree_pow_le_of_le i (d (A 1 0) (A 1 1)))
  rw [coeff_pow_of_natDegree_le (d ..), coeff_pow_of_natDegree_le (d ..)] at this
  simpa [sym, Nat.sub_add_cancel i.is_le] using this

theorem sym_first (i) : sym n A i 0 = A 0 0 ^ (n - i) * A 1 0 ^ i.1 := by simp [sym, coeff_zero_eq_eval_zero]

theorem sym_top (j) : sym n A 0 j = n.choose j * A 0 0 ^ (n - j) * A 0 1 ^ j.1 := by
  have := comp_C_mul_X_coeff (p := (X + C (A 0 0)) ^ n) (r := A 0 1) (n := j)
  rw [coeff_X_add_C_pow, mul_comm (A 0 0 ^ _)] at this
  simpa [sym, add_comm] using this

theorem sym_monomials (v) : sym n A *ᵥ monomials n v = monomials n (A *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, monomials, Fin.sum_univ_two]
  have p (x : K) : x ^ n = x ^ (n - i) * x ^ i.1 := (pow_sub_mul_pow _ i.is_le).symm
  by_cases h : v 0 = 0
  · rw [Fin.sum_univ_castSucc, sum_eq_zero fun j _ => by simp [h, Nat.sub_eq_zero_iff_le], sym_last]
    simp [h, p (v 1)]; ring
  obtain ⟨t, e⟩ := (Ne.isUnit h).dvd (a := v 1)
  have := eval_eq_sum_range' (p := (C (A 0 0) + C (A 0 1) * X) ^ (n - i) * (C (A 1 0) + C (A 1 1) * X) ^ i.1) (n := n + 1)
    (Nat.lt_succ_of_le (by compute_degree; omega)) t
  trans v 0 ^ n * ((A 0 0 + A 0 1 * t) ^ (n - i) * (A 1 0 + A 1 1 * t) ^ i.1)
  · simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X] at this
    rw [this, sum_range, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [e, ← pow_sub_mul_pow (v 0) j.is_le, sym, of_apply]; ring
  · rw [p, mul_mul_mul_comm, ← mul_pow, ← mul_pow, e]; ring

theorem ext_monomials [CharZero K] {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h : ∀ v, M *ᵥ monomials n v = N *ᵥ monomials n v) : M = N := by
  refine funext fun i => sub_eq_zero.1 <| eq_zero_of_forall_index_sum_mul_pow_eq_zero (Nat.cast_injective.comp Fin.val_injective) fun j => ?_
  simpa [mulVec, dotProduct, monomials, sub_mul, sub_eq_zero] using congrFun (h ![1, j.1]) i

def symHom [CharZero K] (n : ℕ) : Matrix (Fin 2) (Fin 2) K →* Matrix (Fin (n + 1)) (Fin (n + 1)) K where
  toFun := sym n
  map_one' := ext_monomials (by simp [sym_monomials])
  map_mul' _ _ := ext_monomials (by simp only [← mulVec_mulVec, sym_monomials, implies_true])

theorem sym_of_upper (h : A 1 0 = 0) : (sym n A).BlockTriangular id ∧ ∀ i, sym n A i i = A 0 0 ^ (n - i) * A 1 1 ^ i.1 := by
  simp only [BlockTriangular, sym, of_apply, h, C_0, zero_add, mul_pow, ← mul_assoc, coeff_mul_X_pow']
  exact ⟨fun i j l => ite_eq_right (not_le.2 l), by simp [coeff_zero_eq_eval_zero]⟩

theorem coeff_top (a b : K) (n : ℕ) : ((C a + C b * X) ^ n : K[X]).coeff n = b ^ n := by
  have d : (C a + C b * X).natDegree ≤ 1 := by compute_degree
  simpa using coeff_pow_of_natDegree_le (m := n) d

theorem sym_of_lower (h : A 0 1 = 0) (i) : sym n A i i = A 0 0 ^ (n - i) * A 1 1 ^ i.1 := by
  simp only [sym, of_apply, h, C_0, zero_mul, add_zero, ← C_pow, coeff_C_mul, coeff_top]

theorem sym_diagonal (v : Fin 2 → K) : sym n (diagonal v) = diagonal (monomials n v) := by
  ext i j
  simp [sym, mul_pow, ← C_pow, -map_pow, diagonal_apply, monomials, Fin.val_inj, eq_comm]

theorem exists_upper {α β : K} (t : A.trace = α + β) (d : A.det = α * β) :
    ∃ (P : (Matrix (Fin 2) (Fin 2) K)ˣ) (b : K), (P⁻¹).1 * A * P = !![α, b; 0, β] := by
  suffices ∃ (P : Matrix (Fin 2) (Fin 2) K) (b : K), P.det ≠ 0 ∧ A * P = P * !![α, b; 0, β] by
    obtain ⟨P, b, h, e⟩ := this
    obtain ⟨P, rfl⟩ := P.isUnit_iff_isUnit_det.2 h.isUnit
    exact ⟨P, b, by rw [mul_assoc, e, Units.inv_mul_cancel_left]⟩
  rw [trace_fin_two] at t
  rw [det_fin_two] at d
  rw [A.eta_fin_two]
  by_cases c : A 1 0 = 0
  · by_cases a : A 0 0 = α
    · exact ⟨1, A 0 1, by simp, by simp; grind⟩
    · exact ⟨!![A 0 1, 1; α - A 0 0, 0], 0, by simp; grind, by simp; grind⟩
  · exact ⟨!![α - A 1 1, 1; A 1 0, 0], 1, by simpa, by simp; grind⟩

theorem exists_diagonal {α β : K} (t : A.trace = α + β) (d : A.det = α * β) (ne : α ≠ β) :
    ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ, (P⁻¹).1 * A * P = diagonal ![α, β] := by
  obtain ⟨P, b, e⟩ := exists_upper t d
  obtain ⟨c, rfl⟩ := (sub_ne_zero.2 ne).isUnit.dvd (a := b)
  let Q : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨!![1, -c; 0, 1], !![1, c; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
  refine ⟨P * Q, Eq.trans (b := (Q⁻¹).1 * ((P⁻¹).1 * A * P) * Q) (by simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]) ?_⟩
  rw [e, diagonal_vec2]
  simp [Q]; ring

theorem charpoly_sym [CharZero K] {α β : K} (t : A.trace = α + β) (d : A.det = α * β) :
    (sym n A).charpoly = ∏ i : Fin (n + 1), (X - C (α ^ (n - i) * β ^ i.1)) := by
  obtain ⟨P, b, e⟩ := exists_upper t d
  obtain ⟨u, v⟩ := sym_of_upper (n := n) (A := !![α, b; 0, β]) rfl
  have := charpoly_of_isUpperTriangular _ u
  simp only [v] at this
  refine .trans ?_ this
  change (symHom n A).charpoly = (symHom n _).charpoly
  rw [← e, map_mul, charpoly_mul_comm, ← map_mul, Units.mul_inv_cancel_left]

theorem trace_sym [CharZero K] {α β : K} (t : A.trace = α + β) (d : A.det = α * β) : (sym n A).trace = ∑ i : Fin (n + 1), α ^ (n - i) * β ^ i.1 := by
  rw [trace_eq_neg_charpoly_nextCoeff, charpoly_sym t d, prod_X_sub_C_nextCoeff, neg_neg]

end GaussianFoundations.SlidingFunctions.Elliptic
