import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Mellin.InfinityType
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Mellin.ContourShift
import Gln.GaussianModel.RankTwo.Automorphic.Twists.StripGrowth

noncomputable section
namespace Automorphic.Fourth.Mellin
open NumberField Complex Set MeasureTheory GaussianFoundations.HeckeCharacters₂ Twists Filter Topology Module
open scoped Real ContDiff
variable {F : Type} [Field F] [NumberField F] {a : Ideal (𝓞 F) → ℂ} (h : Cubic a) {ψ : Hecke F} {φ g : ℝ → ℂ} {ε : ℝ}

def kernel (φ : ℝ → ℂ) (ψ : Hecke F) (s : ℂ) : ℂ := h.Λ ψ (s + drift ψ * I) * lap φ (s + drift ψ * I)

theorem holomorphic_shift (p : ψ.Primitive) (τ : ℝ) : DifferentiableOn ℂ (fun s => h.Λ ψ (s + τ * I)) {s | 0 < s.re} :=
  (h.holomorphic (isPrimitive p)).comp (by fun_prop) fun s => by simp

theorem Λ_raise (p : ψ.Primitive) (τ : ℝ) : EqOn (h.Λ (raise ψ τ)) (fun s => h.Λ ψ (s + τ * I)) {s | 0 < s.re} := by
  have o (x) : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const continuous_re
  have q := isPrimitive (primitive_raise τ p)
  refine ((h.holomorphic q).analyticOnNhd (o 0)).eqOn_of_preconnected_of_eventuallyEq ((holomorphic_shift h p τ).analyticOnNhd (o 0))
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) ?_
  filter_upwards [(o 1).mem_nhds (x := 2) (by simp)] with s l
  rw [h.eq q l, h.eq (isPrimitive p) (by simpa)]
  simp only [twisted, raise_term, drift_raise]; push_cast; ring

section
variable (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ)
include d c

theorem holomorphic_kernel (p : ψ.Primitive) : DifferentiableOn ℂ (kernel h φ ψ) {s | 0 < s.re} :=
  (holomorphic_shift h p _).mul ((differentiable_lap (fast d.continuous c)).comp (differentiable_id.add_const _)).differentiableOn

theorem kernel_le (z : 0 < ε) (l : ε ≤ 1 / 2) (k : ℕ) : ∃ C ≥ 0, ∀ ψ : Hecke F, ψ.Primitive → ∀ s : ℂ, s.re ∈ Icc ε 2 →
    ∀ e ≥ 3 / 2 * max (1 - s.re) 0 + ε, ‖kernel h φ ψ s‖ ≤ C * cond ψ ^ e * ((1 + |s.im|) ^ 3 / (1 + |s.im + drift ψ|) ^ k) := by
  obtain ⟨C, le⟩ := h.convexity ε z
  obtain ⟨D, q, w⟩ := lap_strip d c (finrank ℚ F * 2 + k)
  refine ⟨|C| * D, by positivity, fun ψ p s m e ge => ?_⟩
  have one := one_le_cond ψ
  have := one_le_archSize ψ (s.im + drift ψ)
  have b : (ψ.𝔪.absNorm * archSize ψ (s.im + drift ψ)) ^ (3 / 2 * max (1 - s.re) 0 + ε) ≤ cond ψ ^ e * ((1 + |s.im + drift ψ|) ^ finrank ℚ F) ^ 2 := by
    grw [archSize_le, ← mul_assoc, ← cond, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_two]
    gcongr
    exacts [one_le_pow₀ (by simp), by grind]
  refine (norm_mul_le_of_le (le ψ (isPrimitive p) _ (by simpa using m)) (w _ (by simpa using ⟨z.le.trans m.1, m.2⟩))).trans ?_
  simp only [add_im, mul_I_im, ofReal_re, add_sub_cancel_right, add_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  nth_grw 1 [le_abs_self C, b]
  rw [pow_add, pow_mul]
  exact le_of_eq (by field_simp)

theorem hsum_eq (m : Moment a 1) (p : ψ.Primitive) (y : ℝ) :
    hsum a ψ (fun x => φ (x - y)) = cexp ((drift ψ * y : ℝ) * I) * vert (fun s => kernel h φ ψ s / poles s) 2 y := by
  have f := fast d.continuous c
  obtain ⟨D, q, w⟩ := lap_strip d c 2
  have i := Thin.integrable (f := lap φ) (σ := 2) (a := 0) (b := 2) ⟨(differentiable_lap f).differentiableOn, D, 0, fun s m _ => by
    grw [← (le_div_iff₀ (by positivity)).1 (w s m), ← Real.rpow_two]; gcongr <;> norm_num⟩ (by simp)
  have : Countable (Ideal (𝓞 F)) := countable_univ_iff.1 <|
    (countable_iUnion fun n => (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n).countable).mono fun _ _ => by simp
  have := hasSum_line (G := twisted a ψ) (c := fun 𝔫 => a 𝔫 * ψ.χ 𝔫) (l := fun 𝔫 => Real.log 𝔫.absNorm) (fun s e =>
    ((m.twist ψ).summable le_rfl (s := s) (by simp [e])).hasSum.congr_fun fun 𝔫 => by
      obtain rfl | n := eq_or_ne 𝔫 ⊥
      · simp
      rw [← ofReal_natCast, GaussianFoundations.Statement.Hecke.ofReal_cpow_eq (absNorm_pos n), neg_mul, exp_neg, mul_comm s]; rfl) i y
  simp only [vert_lap d.continuous (f.exp_mul' _).integrable i, neg_sub] at this
  rw [hsum, this.tsum_eq, vert, vert, ← mul_div_assoc, ← integral_const_mul, ← integral_add_right_eq_self _ (drift ψ)]
  congr 2 with t
  rw [← mul_assoc (cexp (_ * I)), ← exp_add]
  congr 1
  · push_cast; ring_nf
  rw [eq_div_iff (poles_ne_zero (by simp)), kernel, h.eq (isPrimitive p) (by simp), poles, ofReal_add, add_mul, ← add_assoc]; ring

theorem polar (m : Moment a 1) (z : 0 < ε) (l : ε ≤ 1 / 4) (h : Cubic a) : ∃ C, ∀ ψ : Hecke F, ψ.Primitive → ∃ (P : ℂ) (P' : ℂ × ℂ),
    ‖P‖ ≤ C * cond ψ ^ ε ∧ ‖P'‖ ≤ C * cond ψ ^ (3 / 4 + ε) ∧ (P ≠ 0 → ψ.fin ^ 3 = ψ.fin) ∧ ∀ y : ℝ, ‖hsum a ψ (fun x => φ (x - y)) -
      cexp ((drift ψ * y : ℝ) * I) * (P * rexp y + (P'.1 + P'.2 * y) * rexp (y / 2))‖ ≤ C * cond ψ ^ (3 / 2 + ε) * rexp (ε * y) := by
  obtain ⟨α, β, γ, e⟩ := exists_residues z (by linarith)
  obtain ⟨C, q, le⟩ := kernel_le h d c (ε := ε / 3) (by positivity) (by linarith) 3
  obtain ⟨D, d₁, d₂, d₃, d₄⟩ := ((eventually_ge_atTop (‖α‖ * (8 * C))).and <| (eventually_ge_atTop ((‖β‖ + ‖γ‖ / (ε / 3)) * (8 * C))).and <|
    (eventually_ge_atTop (‖γ‖ * (8 * C))).and (eventually_ge_atTop (125 * C * π))).exists
  refine ⟨D, fun ψ p => ?_⟩
  have := one_le_cond ψ
  have hol := holomorphic_kernel h d c p
  specialize le ψ p
  have near (s : ℂ) (m : s.re ∈ Icc (ε / 3) 2) (e) (ge : 3 / 2 * max (1 - s.re) 0 + ε / 3 ≤ e) (i : |s.im| ≤ 1) :
      ‖kernel h φ ψ s‖ ≤ C * cond ψ ^ e * 8 := by
    grw [le s m e ge, div_le_self (by positivity) (one_le_pow₀ (by simp)), i]; norm_num
  have disc (s) (b : ‖s - 1 / 2‖ ≤ ε / 3) : ‖kernel h φ ψ s‖ ≤ C * cond ψ ^ (3 / 4 + ε) * 8 := by
    have r : |s.re - 1 / 2| ≤ ε / 3 := by simpa using (abs_re_le_norm _).trans b
    have i : |s.im| ≤ ε / 3 := by simpa using (abs_im_le_norm _).trans b
    apply near <;> clear * - r i z l <;> grind
  have half := disc (1 / 2) (by simp; positivity)
  have der := norm_deriv_le_of_forall_mem_sphere_norm_le (c := 1 / 2) (R := ε / 3) (by positivity) (hol.diffContOnCl_ball fun s b => by
    have r : |s.re - 1 / 2| ≤ ε / 3 := by simpa using (abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 b)
    clear * - r l; grind) fun s b => disc s (mem_sphere_iff_norm.1 b).le
  refine ⟨α * kernel h φ ψ 1, (β * kernel h φ ψ (1 / 2) + γ * deriv (kernel h φ ψ) (1 / 2), γ * kernel h φ ψ (1 / 2)), ?_, norm_prod_le_iff.2 ⟨?_, ?_⟩,
    fun n => fin_cube (τ := 2 * drift ψ) (by simpa using h.quadratic (isPrimitive p) (left_ne_zero_of_mul (right_ne_zero_of_mul n))), fun y => ?_⟩
  · grw [norm_mul, near 1 (by simp; linarith) ε (by simp; linarith) (by simp), ← d₁]; exact le_of_eq (by ring)
  · grw [norm_add_le, norm_mul, norm_mul, half, der, ← d₂]; exact le_of_eq (by ring)
  · grw [norm_mul, half, ← d₃]; exact le_of_eq (by ring)
  rw [hsum_eq h d c m p, ← mul_sub, norm_mul, norm_exp_ofReal_mul_I, one_mul, e _ ⟨hol, C * cond ψ ^ (2 : ℝ) * (1 + |drift ψ|) ^ 3, fun s m => ?_⟩]
  · grw [vert_le (C := 125 * (C * cond ψ ^ (3 / 2 + ε))) (integrable_inv_one_add_sq.comp_add_right (drift ψ)) fun t => ?_,
      integral_add_right_eq_self fun t : ℝ => (1 + t ^ 2)⁻¹, integral_univ_inv_one_add_sq, ← d₄]
    · exact le_of_eq (by ring)
    have low (u : ℂ) (i : u.im = 0) (r : 1 / 2 ≤ u.re) : (1 + |t|) / 5 ≤ ‖ε + t * I - u‖ := by
      have x := (neg_le_abs _).trans (abs_re_le_norm (ε + t * I - u))
      have y := abs_im_le_norm (ε + t * I - u)
      simp [i] at x y; linarith
    have big : 1 + (t + drift ψ) ^ 2 ≤ (1 + |t + drift ψ|) ^ 3 := by
      have := abs_nonneg (t + drift ψ)
      linarith [sq_abs (t + drift ψ), pow_nonneg this 2, pow_nonneg this 3]
    grw [norm_div, le _ (by simp; constructor <;> linarith) (3 / 2 + ε) (by simp; clear * - z l; grind), poles, norm_mul, norm_pow]
    simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
    calc _ ≤ C * cond ψ ^ (3 / 2 + ε) * ((1 + |t|) ^ 3 / (1 + (t + drift ψ) ^ 2)) / ((1 + |t|) / 5 * ((1 + |t|) / 5) ^ 2) := by
          gcongr <;> apply low <;> norm_num
      _ = _ := by field_simp; ring
  grw [le s (by clear * - m z; grind) 2 (by clear * - m z l; grind)]
  gcongr
  rw [div_le_iff₀' (by positivity), ← mul_pow]
  gcongr
  simpa using one_add_abs_le (s.im + drift ψ) (-drift ψ)

end

variable (a) in
def partialMean (ψ : Hecke F) (Z : ℝ) : ℝ := ∫ t : ℝ, ‖∑ 𝔫 ∈ ideals F Z, a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)‖ ^ 2 / (1 + t ^ 2)

theorem partialMean_nonneg (Z) : 0 ≤ partialMean a ψ Z := integral_nonneg fun _ => by positivity

theorem gauss_raise (Z x : ℝ) : ∫ t : ℝ, ‖∑ 𝔫 ∈ ideals F Z, a 𝔫 * (raise ψ x).χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)‖ ^ 2 * rexp (-t ^ 2) ≤
    2 * (1 + |x|) ^ 2 * partialMean a ψ Z := by
  rw [partialMean, ← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) (.comp_add_right (.const_mul ?_ _) x) (.of_forall fun t => ?_)).trans_eq
    (integral_add_right_eq_self _ x)
  · refine integrable_inv_one_add_sq.bdd_mul (c := (∑ 𝔫 ∈ ideals F Z, ‖a 𝔫 * ψ.χ 𝔫‖ / (𝔫.absNorm : ℝ) ^ (1 / 2 : ℝ)) ^ 2)
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)
    grw [norm_pow, norm_norm, norm_sum_le]
    simp [norm_natCast_cpow_of_re_ne_zero]
  simp only [raise_term, ofReal_add, add_mul _ _ I, add_assoc]
  rw [mul_div_left_comm]
  gcongr
  grw [Real.exp_neg, ← Real.add_one_le_exp, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (t - x), sq_abs x, abs_nonneg x, sq_nonneg (t * |x|), mul_nonneg (abs_nonneg x) (sq_nonneg t)]

theorem continuous_line {G : ℂ → ℂ} (d : DifferentiableOn ℂ G {s | 0 < s.re}) : Continuous fun t : ℝ => G (1 / 2 + t * I) :=
  d.continuousOn.comp_continuous (by fun_prop) (by simp)

theorem window (z : 0 < ε) : ∃ C ≥ 0, ∃ N k : ℕ, ∀ ψ : Hecke F, ψ.Primitive → ∀ Z ≥ (ψ.𝔪.absNorm : ℝ) ^ (3 / 2 + ε), ∀ x : ℝ,
    ∫ t in x..x + 1, ‖h.Λ ψ (1 / 2 + t * I)‖ ^ 2 ≤ C * archSize ψ 0 ^ N * (1 + partialMean a ψ Z) * (1 + |x|) ^ k := by
  obtain ⟨C, N, le⟩ := h.second ε z
  refine ⟨2 * |C|, by positivity, N, finrank ℚ F * N + 2, fun ψ p Z ge x => ?_⟩
  have q := isPrimitive (primitive_raise x p)
  have := one_le_archSize ψ x
  have := one_le_archSize ψ 0
  have := partialMean_nonneg (a := a) (ψ := ψ) Z
  calc _ = ∫ t : ℝ in 0..1, ‖h.Λ (raise ψ x) (1 / 2 + t * I)‖ ^ 2 := by
        nth_rw 1 [← add_zero x, ← intervalIntegral.integral_comp_add_left]
        congr with t; rw [Λ_raise h p x (by simp)]; push_cast; ring_nf
    _ ≤ _ := intervalIntegral.integral_mono_interval (c := -1) (by simp) zero_le_one le_rfl (.of_forall fun _ => sq_nonneg _)
        (((continuous_line (h.holomorphic q)).norm.fun_pow 2).intervalIntegrable ..)
    _ ≤ |C| * (archSize ψ 0 * (1 + |x|) ^ finrank ℚ F) ^ N * (2 * (1 + |x|) ^ 2 + 2 * (1 + |x|) ^ 2 * partialMean a ψ Z) := by
        grw [le _ q Z (by simpa using ge), archSize_raise]
        gcongr ?_ * ?_ ^ N * (?_ + ?_)
        exacts [le_abs_self C, archSize_le .., by nlinarith [abs_nonneg x], gauss_raise ..]
    _ = _ := by rw [mul_pow, pow_add, pow_mul]; generalize 1 + |x| = u; ring

theorem window_kernel (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) (z : 0 < ε) : ∃ (C : ℝ) (N : ℕ), ∀ ψ : Hecke F, ψ.Primitive → drift ψ = 0 →
    ∀ Z ≥ (ψ.𝔪.absNorm : ℝ) ^ (3 / 2 + ε), ∀ x : ℝ,
      ∫ t in x..x + 1, ‖kernel h φ ψ (1 / 2 + t * I)‖ ^ 2 ≤ C * archSize ψ 0 ^ N * (1 + partialMean a ψ Z) / (1 + |x|) ^ 4 := by
  obtain ⟨C, _, N, k, le⟩ := window h z
  obtain ⟨A, _, u⟩ := lap_strip d c 0
  obtain ⟨B, _, w⟩ := lap_strip d c (k + 4)
  refine ⟨C * A * B * 2 ^ (k + 4), N, fun ψ p e Z ge x => ?_⟩
  refine (intervalIntegral.integral_mono_on (by simp) (((continuous_line (holomorphic_kernel h d c p)).norm.fun_pow 2).intervalIntegrable ..)
    ((((continuous_line (h.holomorphic (isPrimitive p))).norm.fun_pow 2).intervalIntegrable ..).mul_const (A * (B / ((1 + |x|) / 2) ^ (k + 4))))
      fun t m => ?_).trans ?_
  · simp only [kernel, e, ofReal_zero, zero_mul, add_zero, norm_mul, mul_pow]
    gcongr
    rw [sq]
    gcongr
    · simpa using u (1 / 2 + t * I) (by norm_num)
    grw [w _ (by norm_num)]
    gcongr
    simp; clear * - m; grind
  grw [intervalIntegral.integral_mul_const, le ψ p Z ge, div_pow, pow_add (1 + |x|)]
  exact le_of_eq (by field_simp)

include h in
theorem _root_.Automorphic.Fourth.exists_weight (m : Moment a 1) : ∃ g, Weight a g := by
  obtain ⟨g, φ, k, d, c, e⟩ := exists_plateau
  refine ⟨g, k.smooth.continuous, k.compact, fun x i => k.one (by simp; grind), fun ε z l => polar k.smooth k.compact m z l h, fun ε z => ?_⟩
  obtain ⟨C, N, le⟩ := window_kernel h d c z
  obtain ⟨B, bes⟩ := exists_bessel
  obtain ⟨D, _, far⟩ := kernel_le h d c one_half_pos le_rfl 5
  refine ⟨B * C, N, fun ψ p zero Z ge K ℓ => ?_⟩
  have hol := holomorphic_kernel h d c p
  have := one_le_cond ψ
  have thin : Thin (kernel h φ ψ) (1 / 2) 2 := ⟨hol.mono fun _ m => one_half_pos.trans_le m.1, D * cond ψ ^ (2 : ℝ), 0, fun s m _ => by
    grw [far ψ p s m 2 (by clear * - m; grind), Real.rpow_le_rpow_of_exponent_le (x := 1 + |s.im|) (by simp) (by norm_num : (3 / 2 : ℝ) ≤ 2),
      Real.rpow_two (1 + _), zero, add_zero]
    exact le_of_eq (by field_simp)⟩
  have := bes (fun t => cexp ((-t * ℓ : ℝ) * I) * kernel h φ ψ (1 / 2 + t * I)) _ (.mul (by fun_prop) (continuous_line hol))
    (.bdd_mul (by simpa using thin.integrable (σ := 1 / 2) (by norm_num)) (by fun_prop) (.of_forall fun _ => (norm_exp_ofReal_mul_I _).le))
    (by simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul]; exact le ψ p zero Z ge) K
  refine ((Finset.sum_le_sum fun j _ => ?_).trans this).trans_eq (by rw [partialMean]; ring)
  simp only [← sub_sub_eq_add_sub]
  rw [hsum_eq h k.smooth k.compact m p, norm_mul, norm_exp_ofReal_mul_I, one_mul, vert_congr (g := kernel h φ ψ) fun s r => by
    rw [div_eq_iff (poles_ne_zero (by simp [r]))]; simp [kernel, zero, e]; ring, ← thin.shift (by norm_num), vert]
  have f (t : ℝ) : cexp (((1 / 2 : ℝ) + t * I) * (j - ℓ : ℝ)) = rexp ((j - ℓ) / 2) * (cexp (t * I * j) * cexp ((-t * ℓ : ℝ) * I)) := by
    push_cast; simp only [← exp_add]; ring_nf
  simp only [f, mul_assoc (rexp _ : ℂ), mul_assoc (cexp _), integral_const_mul]
  grw [norm_div, div_le_self (norm_nonneg _) (by simp; grind [Real.two_le_pi]), norm_mul, mul_pow, mul_right_comm, norm_real, Real.norm_eq_abs, sq_abs,
    sq (rexp _), ← Real.exp_add, ← Real.exp_add]
  simp

end Automorphic.Fourth.Mellin
