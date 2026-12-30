import Mathlib

namespace AutomorphicGLn.Density
open Finset Metric Real
open Complex (I)

variable {ι : Type} (s : Finset ι) {z : ι → ℂ}

open Polynomial in
theorem exists_large (a : ι → ℝ) : ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ ∏ i ∈ s, |4 * (x - a i)| := by
  obtain rfl | ne := s.eq_empty_or_nonempty
  · exact ⟨0, by simp, by simp⟩
  by_contra! h
  have := Chebyshev.leadingCoeff_le_of_forall_abs_le_one (n := #s) (P := ∏ i ∈ s, C 4 * (X - C (a i)))
    (by simp [degree_prod]) fun x hx => by simpa [eval_prod, abs_prod] using (h x hx).le
  simp only [leadingCoeff_prod, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one, prod_const] at this
  exact this.not_gt ((pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)).trans_lt (pow_lt_pow_left₀ (by norm_num) two_pos.le ne.card_ne_zero))

variable (z) in
theorem exists_circle : ∃ r ∈ Set.Ioc (2 : ℝ) 5, ∀ w : ℂ, ‖w‖ = r → 1 ≤ 40 ^ #s * ‖∏ i ∈ s, (1 - z i * w)‖ := by
  obtain ⟨x, ⟨lo, hi⟩, h⟩ := exists_large s fun i => 10 * ‖z i‖ - 3
  have x0 : 0 < x + 3 := by linarith
  have two : 2 < 10 / (x + 3) := by rw [lt_div_iff₀ x0]; linarith
  refine ⟨10 / (x + 3), ⟨two, by rw [div_le_iff₀ x0]; linarith⟩, fun w hw => h.trans ?_⟩
  rw [norm_prod, ← prod_const, ← prod_mul_distrib]
  gcongr with i
  grw [← abs_norm_sub_norm_le, norm_one, norm_mul, hw]
  rw [show 1 - ‖z i‖ * (10 / (x + 3)) = 4 * (x - (10 * ‖z i‖ - 3)) * (10 / (x + 3) / 40) by field_simp; ring, abs_mul (4 * _),
    abs_of_pos (a := _ / 40) (by positivity)]
  nlinarith [abs_nonneg (4 * (x - (10 * ‖z i‖ - 3)))]

theorem numerator_le {w : ℂ} (hw : ‖w‖ ≤ 5) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1 ∧ 1 - z i * w ≠ 0) {b : ι → ℂ} {η : ℝ} (η0 : 0 ≤ η)
    (h : ∀ l < #s, ‖∑ i ∈ s, b i * z i ^ l‖ ≤ η) : ‖(∏ i ∈ s, (1 - z i * w)) * ∑ i ∈ s, b i / (1 - z i * w)‖ ≤ 11 ^ #s * η := by
  induction s using Finset.cons_induction generalizing b η with
  | empty => simpa
  | cons a s ha ih =>
    rw [card_cons] at h
    have rest := ih (fun i hi => hz i (mem_cons_of_mem hi)) (b := fun i => b i * (z i - z a)) (η := η + 1 * η) (by positivity) fun l hl => by
      refine le_trans (le_of_eq (congrArg _ ?_))
        (norm_sub_le_of_le (h (l + 1) (by omega)) (norm_mul_le_of_le (hz a (mem_cons_self _ _)).1 (h l (by omega))))
      rw [mul_sum, ← sum_sub_distrib, sum_cons, show b a * z a ^ (l + 1) - z a * (b a * z a ^ l) = 0 by ring, zero_add]
      exact sum_congr rfl fun _ _ => by ring
    have e : (1 - z a * w) * ∑ i ∈ cons a s ha, b i / (1 - z i * w) =
        ∑ i ∈ cons a s ha, b i * z i ^ 0 + w * ∑ i ∈ cons a s ha, b i * (z i - z a) / (1 - z i * w) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i hi => by linear_combination b i * mul_inv_cancel₀ (hz i hi).2
    have top : ‖∏ i ∈ s, (1 - z i * w)‖ ≤ 11 ^ #s := by
      rw [norm_prod, ← prod_const]
      gcongr with i hi
      grw [norm_sub_le, norm_mul, (hz i (mem_cons_of_mem hi)).1, hw]; norm_num
    rw [sum_cons (f := fun i => b i * (z i - z a) / _), sub_self, mul_zero, zero_div, zero_add] at e
    rw [prod_cons, mul_assoc, mul_left_comm, e, mul_add, mul_left_comm _ w, card_cons]
    exact (norm_add_le_of_le (norm_mul_le_of_le top (h 0 (by omega))) (norm_mul_le_of_le hw rest)).trans (le_of_eq (by ring))

theorem integral_tail {z : ℂ} {r : ℝ} (r0 : 0 < r) (h : ∀ w : ℂ, ‖w‖ = r → 1 - z * w ≠ 0) (M : ℕ) :
    ∮ w in C(0, r), w ^ M * (z ^ (M + 1) / (1 - z * w)) = -(2 * π * I) * if 1 < ‖z‖ * r then 1 else 0 := by
  split_ifs with lt
  · have z0 : z ≠ 0 := by rintro rfl; norm_num at lt
    have := DifferentiableOn.circleIntegral_sub_inv_smul (f := fun w : ℂ => -(w * z) ^ M) (c := 0) (R := r) (w := z⁻¹) (by fun_prop)
      (by rwa [mem_ball_zero_iff, norm_inv, inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 z0)])
    refine Eq.trans (circleIntegral.integral_congr r0.le fun w _ => ?_) (this.trans (by simp [z0]))
    simp only [show 1 - z * w = -z * (w - z⁻¹) by field_simp; ring, smul_eq_mul]
    generalize w - z⁻¹ = u
    field_simp; ring
  · rw [mul_zero]
    refine DiffContOnCl.circleIntegral_eq_zero r0.le (DifferentiableOn.diffContOnCl_ball (fun w hw => ?_) subset_rfl)
    have : 1 - z * w ≠ 0 := fun e => by
      have one : 1 = ‖z‖ * ‖w‖ := by simpa using congrArg norm (sub_eq_zero.1 e)
      exact h w (le_antisymm (mem_closedBall_zero_iff.1 hw) (by nlinarith [norm_nonneg w])) e
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))

theorem turan (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) {a : ι} (ha : a ∈ s) (big : 1 / 2 ≤ ‖z a‖) (M : ℕ) {η : ℝ}
    (h : ∀ l < #s, ‖∑ i ∈ s, z i ^ (M + l + 1)‖ ≤ η) : 1 ≤ 5 ^ (M + 1) * 440 ^ #s * η := by
  have η0 := (norm_nonneg _).trans (h 0 (card_pos.2 ⟨a, ha⟩))
  obtain ⟨r, ⟨two, five⟩, hr⟩ := exists_circle s z
  have r0 := two_pos.trans two
  have ne (i) (hi : i ∈ s) (w : ℂ) (hw : ‖w‖ = r) : 1 - z i * w ≠ 0 := fun e => by
    have := hr w hw
    rw [prod_eq_zero hi e] at this; norm_num at this
  have := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c := 0) (C := 5 ^ M * (40 ^ #s * (11 ^ #s * η)))
    (f := fun w => ∑ i ∈ s, w ^ M * (z i ^ (M + 1) / (1 - z i * w))) r0.le fun w hw => by
      rw [mem_sphere_zero_iff_norm] at hw
      rw [← mul_sum]
      refine norm_mul_le_of_le (by grw [norm_pow, hw, five]) ?_
      grw [← numerator_le s (hw.trans_le five) (fun i hi => ⟨hz i hi, ne i hi w hw⟩) η0 (b := fun i => z i ^ (M + 1))
        fun l hl => by simpa only [← pow_add, add_right_comm M 1] using h l hl]
      grw [norm_mul, ← mul_assoc, ← hr w hw, one_mul]
  rw [circleIntegral.integral_fun_sum fun i hi => ContinuousOn.circleIntegrable r0.le fun w hw =>
      have := ne i hi w (mem_sphere_zero_iff_norm.1 hw); ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption)),
    sum_congr rfl fun i hi => integral_tail r0 (ne i hi) M, ← mul_sum, neg_mul, smul_neg, norm_neg, smul_eq_mul,
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero, sum_boole, Complex.norm_natCast] at this
  refine le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨a, mem_filter.2 ⟨ha, by nlinarith⟩⟩)) (this.trans ?_)
  grw [five, show (440 : ℝ) = 40 * 11 by norm_num, mul_pow]
  exact le_of_eq (by ring)

end AutomorphicGLn.Density
