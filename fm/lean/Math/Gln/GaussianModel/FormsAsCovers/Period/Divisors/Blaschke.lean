import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Averaging

namespace FormsAsCovers.Period.Delay

open Polynomial Finset
open Complex (I)

noncomputable section

theorem blaschke {R : ℝ} {v : ℂ} (r : 1 < R) (l : ‖v‖ ≤ 1) :
    R + v ≠ 0 ∧ ‖(1 + R * v) / (R + v)‖ ≤ 1 ∧ ‖(1 + R * v) / (R + v) - 1‖ ≤ (R - 1) * ‖v - 1‖ + 2 * ‖v - 1‖ ^ 2 := by
  have pos : 0 < R := by linarith
  have ne : R + v ≠ 0 := fun e => by rw [eq_neg_of_add_eq_zero_right e] at l; simp [abs_of_pos pos] at l; linarith
  have one : ‖(1 + R * v) / (R + v)‖ ≤ 1 := by
    rw [norm_div]
    refine div_le_one_of_le₀ (le_of_sq_le_sq ?_ (norm_nonneg _)) (norm_nonneg _)
    have := mul_nonneg (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg v) l)) (sub_nonneg.2 (one_le_pow₀ (n := 2) r.le))
    simp [Complex.sq_norm, Complex.normSq_apply] at this ⊢; linarith
  refine ⟨ne, one, ?_⟩
  have := mul_nonneg (sub_pos.2 r).le (norm_nonneg (v - 1))
  obtain far | near := le_total 1 ‖v - 1‖
  · grw [norm_sub_le _ (1 : ℂ), one, norm_one]; nlinarith
  have big : 1 ≤ ‖R + v‖ := le_trans (by have := (abs_le.1 ((v - 1).abs_re_le_norm.trans near)).1; simp at this ⊢; linarith) (Complex.re_le_norm _)
  rw [div_sub_one ne, show 1 + R * v - (R + v) = (R - 1 : ℝ) * (v - 1) by push_cast; ring, norm_div, norm_mul, Complex.norm_of_nonneg (sub_pos.2 r).le]
  exact (div_le_self this big).trans (le_add_of_nonneg_right (by positivity))

theorem exists_polynomial {R η : ℝ} (r : 1 < R) (e : 0 < η) : ∃ p : ℝ[X], (∀ v : ℂ, 1 + R * v = 0 → aeval v p = 0) ∧
    ∀ v : ℂ, ‖v‖ ≤ 1 → ‖aeval v p‖ ≤ 1 ∧ ‖aeval v p - 1‖ ≤ 2 * η + ((R - 1) * ‖v - 1‖ + 2 * ‖v - 1‖ ^ 2) := by
  have pos : 0 < R := by linarith
  obtain ⟨J, small⟩ := exists_pow_lt_of_lt_one e (inv_lt_one_of_one_lt₀ r)
  refine ⟨(1 + C R * X) * (C R⁻¹ * ∑ j ∈ range J, (-(C R⁻¹ * X)) ^ j) * C (1 + η)⁻¹, fun v z => by simp [z], fun v l => ?_⟩
  obtain ⟨ne, one, near⟩ := blaschke r l
  have sum : (R : ℂ)⁻¹ * ∑ j ∈ range J, (-((R : ℂ)⁻¹ * v)) ^ j = (1 - (-((R : ℂ)⁻¹ * v)) ^ J) / (R + v) := by
    rw [eq_div_iff ne, ← geom_sum_mul_neg, mul_comm _ (∑ _ ∈ _, _), mul_assoc, mul_add, inv_mul_cancel₀ (mod_cast pos.ne'), sub_neg_eq_add]
  have tail : ‖(-((R : ℂ)⁻¹ * v)) ^ J‖ ≤ η := by grw [norm_pow, norm_neg, norm_mul, l]; simpa [abs_of_pos pos] using small.le
  simp only [map_mul, map_add, map_one, map_sum, map_pow, map_neg, aeval_C, aeval_X, Complex.coe_algebraMap, Complex.ofReal_inv, sum]
  generalize (-((R : ℂ)⁻¹ * v)) ^ J = w at tail
  rw [← mul_div_assoc, mul_div_right_comm, mul_assoc, ← div_eq_mul_inv]
  generalize (1 + R * v) / (R + v) = b at one near
  have n : ‖((1 + η : ℝ) : ℂ)‖ = 1 + η := Complex.norm_of_nonneg (by positivity)
  constructor
  · grw [norm_mul, one, one_mul, norm_div, n, norm_sub_le, tail, norm_one, div_self_le_one]
  refine (norm_sub_le_norm_sub_add_norm_sub _ b _).trans (add_le_add ?_ near)
  grw [← mul_sub_one, norm_mul, one, one_mul, div_sub_one (Complex.ofReal_ne_zero.2 (by positivity)), norm_div, n, div_le_self (norm_nonneg _) (by linarith),
    show 1 - w - (1 + η : ℝ) = -(w + η) by push_cast; ring, norm_neg, norm_add_le, tail, Complex.norm_of_nonneg e.le, two_mul]

abbrev Kernel := AddMonoidAlgebra ℝ ℝ

def laplace (s : ℂ) : Kernel →ₐ[ℝ] ℂ :=
  AddMonoidAlgebra.lift ℝ ℂ ℝ ⟨⟨fun x => .exp (-(s * x.toAdd)), by simp⟩, fun _ _ => by simp [mul_add, Complex.exp_add, -neg_add_rev, neg_add]⟩

@[simp] theorem laplace_single (s x c) : laplace s (.single x c) = c * Complex.exp (-(s * x)) := by simp [laplace]

def delays : Subalgebra ℝ Kernel := Algebra.adjoin ℝ {μ | ∃ x ≥ 0, ∃ c, .single x c = μ}

theorem exists_factor {K h : ℝ} (k : 0 < K) (small : K * |h| ≤ 1 / 2) : ∃ μ ∈ delays, (∀ t : ℝ, Real.cos (t * h) = 0 → laplace (-(t * I)) μ = 0) ∧
    ∀ s : ℂ, -K ≤ s.re → ‖laplace s μ‖ ≤ 1 ∧ ‖laplace s μ - 1‖ ≤ h ^ 2 * (2 + 8 * K ^ 2 + 40 * ‖s + K‖ ^ 2) := by
  wlog p : 0 ≤ h generalizing h
  · simpa using this (h := -h) (by rwa [abs_neg]) (by linarith)
  obtain rfl | p := p.eq_or_lt
  · exact ⟨1, one_mem _, by simp, by simp⟩
  rw [abs_of_pos p] at small
  have kh : 0 < K * (2 * h) := by positivity
  obtain ⟨q, zero, near⟩ := exists_polynomial (Real.one_lt_exp_iff.2 kh) (pow_pos p 2)
  refine ⟨aeval (.single (2 * h) (Real.exp (-(K * (2 * h)))) : Kernel) q,
    Algebra.adjoin_mono (by rintro _ rfl; exact ⟨2 * h, by positivity, _, rfl⟩) (aeval_mem_adjoin_singleton ℝ (.single (2 * h) (Real.exp (-(K * (2 * h)))) : Kernel)),
    fun t z => ?_, fun s l => ?_⟩ <;>
    rw [← aeval_algHom_apply, laplace_single]
  · refine zero _ ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show -(-(t * I) * (2 * h : ℝ)) = (2 * (t * h) : ℝ) * I by push_cast; ring, Complex.exp_ofReal_mul_I,
      Real.cos_two_mul, Real.sin_two_mul, z]
    simp
  rw [Complex.ofReal_exp, ← Complex.exp_add, show (-(K * (2 * h)) : ℝ) + -(s * (2 * h : ℝ)) = -((2 * h : ℝ) * (s + K)) by push_cast; ring]
  have one : ‖Complex.exp (-((2 * h : ℝ) * (s + K)))‖ ≤ 1 := by simpa [Complex.norm_exp, p] using neg_le_iff_add_nonneg.1 l
  have close : ‖Complex.exp (-((2 * h : ℝ) * (s + K))) - 1‖ ≤ 2 * ‖-((2 * h : ℝ) * (s + K))‖ :=
    (le_total _ 1).elim Complex.norm_exp_sub_one_le fun b => by grw [norm_sub_le, one, ← b]; norm_num
  rw [norm_neg, norm_mul, Complex.norm_of_nonneg (by positivity)] at close
  have r := le_of_abs_le (Real.abs_exp_sub_one_le ((abs_of_pos kh).trans_le (by linarith)))
  refine (near _ one).imp_right (·.trans ?_)
  grw [r, close, abs_of_pos kh]
  linarith [sq_nonneg (h * (K - ‖s + K‖))]

end

end FormsAsCovers.Period.Delay
