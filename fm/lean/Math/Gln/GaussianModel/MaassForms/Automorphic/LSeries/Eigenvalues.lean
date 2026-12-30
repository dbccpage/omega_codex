import Gln.GaussianModel.MaassForms.Automorphic.LSeries.CuspDecay

noncomputable section
namespace Maass.Statement
open Automorphic.Series
open UpperHalfPlane hiding I
variable {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ} {y : ℝ}

theorem IsCuspForm.coeff_zero (h : IsCuspForm N f) (z : N ≠ 0) (y : ℝ) : coeff f 0 y = 0 := by
  have := h.isPeriodic.continuous
  have e := (h.isPeriodic.periodic y).intervalIntegral_add_zsmul_eq N 0 fun _ _ => Continuous.intervalIntegrable (by fun_prop) ..
  have k := h.cuspidal 1 (pt 0 y)
  simp only [one_smul, vadd_pt, add_zero] at k
  simpa [k, z, coeff, co] using e

theorem IsCuspForm.coeff_le (h : IsCuspForm N f) (z : N ≠ 0) (k : ℕ) : ∃ C ≥ 0, ∀ n, ∀ y > 0, ‖coeff f n y‖ ≤ C / y ^ k :=
  (h.rapid z 1 k).imp fun C b => ⟨b.1, fun n y p => norm_coeff_le (fun x => by simpa only [one_smul, im_pt p] using b.2 (pt x y)) n⟩

namespace IsEigenform
variable (h : IsEigenform N f a) (z : N ≠ 0)
include h z

theorem coeff_mul {n : ℕ} {m : ℤ} (c : n.Coprime m.natAbs) (p : 0 < y) : coeff f (m * n) y = a n / √n * coeff f m (n * y) := by
  obtain rfl | k := n.eq_zero_or_pos
  · simp [h.coeff_zero z]
  have e := h.isPeriodic.coeff_hecke_coprime N k.ne' c (y := n * y) (by positivity)
  rw [h.eigen n k, coeff_smul, mul_div_cancel_left₀ _ (by positivity)] at e
  rw [div_mul_eq_mul_div, e, mul_div_cancel_left₀]; simpa using k.ne'

theorem coeff_unit (ε : ℤˣ) (n : ℕ) (p : 0 < y) : coeff f (ε * n) y = a n / √n * coeff f ε (n * y) := h.coeff_mul z (by simp) p

theorem exists_unit : ∃ ε : ℤˣ, ∃ y > 0, coeff f ε y ≠ 0 := by
  by_contra! k
  refine h.ne_zero (h.isPeriodic.eq_zero fun m y p => ?_)
  have e (ε : ℤˣ) (n : ℕ) : coeff f (ε * n) y = 0 := by
    rw [h.coeff_unit z ε n p]
    obtain rfl | o := n.eq_zero_or_pos
    exacts [by simp, by rw [k _ _ (by positivity), mul_zero]]
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  exacts [by simpa using e 1 n, by simpa using e (-1) n]

theorem map_one : a 1 = 1 := by
  obtain ⟨ε, y, p, w⟩ := h.exists_unit z
  simpa [w] using h.coeff_unit z ε 1 p

theorem map_mul {m n : ℕ} (c : m.Coprime n) : a (m * n) = a m * a n := by
  obtain rfl | u := m.eq_zero_or_pos
  · simp [n.coprime_zero_left.1 c, h.map_one z]
  obtain rfl | v := n.eq_zero_or_pos
  · simp [m.coprime_zero_right.1 c, h.map_one z]
  obtain ⟨ε, y, p, w⟩ := h.exists_unit z
  obtain ⟨x, q, rfl⟩ : ∃ x > 0, n * (m * x) = y := ⟨y / m / n, by positivity, by field_simp⟩
  have e := h.coeff_mul z (n := m) (m := ε * n) (by simpa [Int.natAbs_mul]) q
  rw [mul_assoc, ← Nat.cast_mul, h.coeff_unit z _ _ q, h.coeff_unit z _ _ (by positivity), Nat.cast_mul, mul_assoc, ← mul_assoc (a m / _),
    mul_left_inj' w, Real.sqrt_mul n.cast_nonneg, div_mul_div_comm, mul_comm √n, Complex.ofReal_mul, mul_comm n] at e
  exact (div_left_inj' (by simp [u.ne', v.ne'])).1 e

theorem prime_mul {p : ℕ} (P : p.Prime) (k : ℕ) : a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - (if p ∣ N then 0 else 1) * a (p ^ k) := by
  have u := P.pos
  have v := pow_pos u k
  rw [pow_succ, pow_succ]; generalize p ^ k = n at v
  obtain ⟨ε, y, o, w⟩ := h.exists_unit z
  have e := h.isPeriodic.coeff_hecke_prime N P (ε * n * p) (y := y / n / p) (by positivity)
  have k (n : ℕ) (x : ℝ) (i : n * x = y) := i ▸ h.coeff_unit z ε n (y := x) (pos_of_mul_pos_right (i ▸ o) n.cast_nonneg)
  simp only [dvd_mul_left, and_true] at e
  rw [h.eigen p u, coeff_smul, Int.mul_ediv_cancel _ (by positivity), mul_assoc, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    k _ _ (by push_cast; field_simp), k _ _ (by push_cast; field_simp), k _ _ (by field_simp),
    show (p : ℂ) = (√p : ℂ) ^ 2 by rw [← Complex.ofReal_pow]; simp] at e
  have : (√p : ℂ) ≠ 0 := by simpa using u.ne'
  have : (√n : ℂ) ≠ 0 := by simpa using v.ne'
  simp only [Nat.cast_mul, Real.sqrt_mul' _ p.cast_nonneg, Complex.ofReal_mul] at e
  by_cases d : p ∣ N <;> simp only [d, not_true, not_false_iff, ite_true, ite_false, add_zero] at e ⊢ <;> field_simp at e <;> linear_combination -e

theorem norm_le : ∃ C, ∀ n : ℕ, ‖a n / √n‖ ≤ C := by
  obtain ⟨ε, y, p, w⟩ := h.exists_unit z
  obtain ⟨C, c, b⟩ := h.coeff_le z 0
  refine ⟨C / ‖coeff f ε y‖, fun n => (le_div_iff₀ (by positivity)).2 ?_⟩
  obtain rfl | o := n.eq_zero_or_pos
  · simpa
  have e := b (ε * n) (y / n) (by positivity)
  rwa [h.coeff_unit z _ _ (by positivity), mul_div_cancel₀ _ (by positivity), norm_mul, pow_zero, div_one] at e

theorem summable_coeff (p : 0 < y) : Summable (coeff f · y) := by
  obtain ⟨A, u⟩ := h.norm_le z
  obtain ⟨C, -, v⟩ := h.coeff_le z 2
  have e (ε : ℤˣ) : Summable fun n : ℕ => coeff f (ε * n) y := by
    refine ((Real.summable_nat_pow_inv.2 one_lt_two).mul_left (A * C / y ^ 2)).of_norm_bounded fun n => ?_
    rw [h.coeff_unit z _ _ p]
    obtain rfl | o := n.eq_zero_or_pos
    exacts [by simp, (norm_mul_le_of_le (u n) (v _ _ (by positivity))).trans_eq (by ring)]
  exact .of_nat_of_neg (by simpa using e 1) (by simpa using e (-1))

end IsEigenform
end Maass.Statement
