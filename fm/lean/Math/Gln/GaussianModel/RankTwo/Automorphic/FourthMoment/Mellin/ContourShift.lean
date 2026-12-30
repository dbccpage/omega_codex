import Gln.GaussianModel.RankTwo.Automorphic.Twists.MellinIntegrals

noncomputable section
namespace Automorphic.Fourth.Mellin
open Complex Set MeasureTheory GaussianFoundations.HeckeCharacters₂ Twists Filter Topology
open scoped Real ContDiff
variable {G H : ℂ → ℂ} {ε σ : ℝ} {φ : ℝ → ℂ} {s : ℂ}

def poles (s : ℂ) : ℂ := (s - 1) * (s - 1 / 2) ^ 2

theorem poles_ne_zero (h : s.re < 1 / 2 ∨ 1 < s.re) : poles s ≠ 0 := by
  simp only [poles, ne_eq, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff two_ne_zero]
  rintro (rfl | rfl) <;> norm_num at h

theorem lap_strip (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) (k : ℕ) :
    ∃ C ≥ 0, ∀ s : ℂ, s.re ∈ Icc 0 2 → ‖lap φ s‖ ≤ C / (1 + |s.im|) ^ k := by
  obtain ⟨C, p, h⟩ := lap_le (φ := fun x : ℝ => cexp x * φ x) (ofRealCLM.contDiff.cexp.mul d) c.mul_left k
  refine ⟨C, p, fun s m => ?_⟩
  simpa [lap, ← mul_assoc, ← exp_add, sub_mul] using h (s - 1) (by simp only [sub_re, one_re]; grind)

structure IsPlateauFunction (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  one : EqOn φ 1 (Metric.ball 0 2)

theorem IsPlateauFunction.step (h : IsPlateauFunction φ) (c : ℂ) : ∃ g, IsPlateauFunction g ∧ ∀ s, lap g s = (1 - c * s) * lap φ s := by
  obtain ⟨d, e⟩ := contDiff_infty_iff_deriv.1 h.smooth
  refine ⟨fun x => φ x + c * deriv φ x, ⟨h.smooth.add (contDiff_const.mul e), h.compact.add h.compact.deriv.mul_left,
    fun x m => by simp [h.one m, h.one.deriv Metric.isOpen_ball m]⟩, fun s => ?_⟩
  have i := ((fast d.continuous h.compact).exp_mul' s).integrable (μ := volume)
  have j := ((fast e.continuous h.compact.deriv).exp_mul' s).integrable (μ := volume)
  have z := integral_eq_zero_of_hasDerivAt_of_integrable (f' := fun y : ℝ => s * (cexp (s * y) * φ y) + cexp (s * y) * deriv φ y)
    (fun y => ((((hasDerivAt_id y).ofReal_comp.const_mul s).cexp).fun_mul (d y).hasDerivAt).congr_deriv (by simp; ring)) ((i.const_mul s).add j) i
  rw [integral_add (i.const_mul s) j, integral_const_mul] at z
  simp only [lap, mul_add, mul_left_comm _ c]
  rw [integral_add i (j.const_mul c), integral_const_mul]
  linear_combination c * z

theorem exists_plateau : ∃ g φ, IsPlateauFunction g ∧ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ s, lap g s = poles s * lap φ s := by
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, two_pos, by norm_num⟩
  have h : IsPlateauFunction fun x => b x := ⟨ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.comp_left ofReal_zero,
    fun x m => by simp [b.one_of_mem_closedBall (Metric.ball_subset_closedBall m)]⟩
  obtain ⟨_, k, e₁⟩ := h.step 1
  obtain ⟨_, k, e₂⟩ := k.step 2
  obtain ⟨g, k, e₃⟩ := k.step 2
  refine ⟨g, fun x => -4 * b x, k, contDiff_const.mul h.smooth, h.compact.mul_left, fun s => ?_⟩
  rw [e₃, e₂, e₁]
  simp only [lap, mul_left_comm _ (-4 : ℂ), integral_const_mul, poles]; ring

structure Bounded (ε : ℝ) (G : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ G {s | 0 < s.re}
  le : ∃ M, ∀ s : ℂ, s.re ∈ Icc ε 2 → ‖G s‖ ≤ M

theorem Bounded.const (c : ℂ) : Bounded ε fun _ => c := ⟨differentiableOn_const c, _, fun _ _ => le_rfl⟩

theorem Bounded.mul : Bounded ε G → Bounded ε H → Bounded ε fun s => G s * H s
  | ⟨d, _, a⟩, ⟨e, _, b⟩ => ⟨d.mul e, _, fun s m => norm_mul_le_of_le (a s m) (b s m)⟩

theorem Bounded.sub : Bounded ε G → Bounded ε H → Bounded ε fun s => G s - H s
  | ⟨d, _, a⟩, ⟨e, _, b⟩ => ⟨d.sub e, _, fun s m => norm_sub_le_of_le (a s m) (b s m)⟩

theorem Bounded.exp (p : 0 < ε) (y : ℝ) : Bounded ε fun s => cexp (s * y) := ⟨by fun_prop, rexp (2 * |y|), fun s m => by
  have := p.trans_le m.1
  grw [norm_exp, re_mul_ofReal, ← m.2, ← le_abs_self]⟩

theorem Bounded.far (h : Bounded ε G) : ∃ C, ∀ s : ℂ, s.re ∈ Icc ε 2 → 1 ≤ |s.im| → ‖G s / poles s‖ * (1 + |s.im|) ^ (3 / 2 : ℝ) ≤ C := by
  obtain ⟨M, le⟩ := h.le
  refine ⟨8 * M, fun s m l => ?_⟩
  have a : |s.im| ≤ ‖s - 1‖ := by simpa using abs_im_le_norm (s - 1)
  have b : |s.im| ≤ ‖s - 1 / 2‖ := by simpa using abs_im_le_norm (s - 1 / 2)
  have c : (1 + |s.im|) ^ (3 / 2 : ℝ) ≤ (2 * |s.im|) ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (z := (3 : ℕ)) (by simp) (by norm_num)).trans (by rw [Real.rpow_natCast]; gcongr; linarith)
  generalize |s.im| = t at *
  grw [norm_div, poles, norm_mul, norm_pow, c, ← le s m]
  calc _ ≤ ‖G s‖ / (t * t ^ 2) * (2 * t) ^ 3 := by gcongr
    _ = _ := by field_simp; ring

theorem Bounded.integrable (h : Bounded ε G) (p : 0 < ε) (m : σ ∈ Icc ε 2) (o : σ < 1 / 2 ∨ 1 < σ) :
    Integrable fun t : ℝ => G (σ + t * I) / poles (σ + t * I) :=
  have ⟨C, le⟩ := h.far
  Thin.integrable (f := fun s => G s / poles s) ⟨(h.holomorphic.mono fun _ k => p.trans_le (m.1.trans k.1)).div (by unfold poles; fun_prop)
    fun s k => poles_ne_zero (k.1.antisymm k.2 ▸ o), C, 1, fun s k => le s ⟨m.1.trans k.1, k.2.trans m.2⟩⟩ (left_mem_Icc.2 le_rfl)

def jump (ε : ℝ) (G : ℂ → ℂ) : ℂ := vert (fun s => G s / poles s) 2 0 - vert (fun s => G s / poles s) ε 0

theorem half_mem : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 / 2) := (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)

variable (p : 0 < ε) (l : ε < 1 / 2)
include p l

theorem Bounded.jump_sub (h : Bounded ε G) (k : Bounded ε H) (c : ℂ) : jump ε (fun s => G s - c * H s) = jump ε G - c * jump ε H := by
  have e (σ) (m : σ ∈ Icc ε 2) (o) := integral_sub (h.integrable p m o) ((k.integrable p m o).const_mul c)
  simp only [jump, vert, ofReal_zero, mul_zero, exp_zero, one_mul, sub_div, mul_div_assoc]
  rw [e 2 (by grind) (.inr one_lt_two), e ε (by grind) (.inl l), integral_const_mul, integral_const_mul]; ring

theorem Bounded.jump_zero (h : Bounded ε G) (a : G 1 = 0) (b : G (1 / 2) = 0) (c : deriv G (1 / 2) = 0) : jump ε G = 0 := by
  let H := dslope (dslope G (1 / 2)) (1 / 2)
  have e (s) : G s = (s - 1 / 2) ^ 2 * H s := by
    rw [sq, mul_assoc, ← smul_eq_mul _ (H s), sub_smul_dslope, dslope_same, c, sub_zero, ← smul_eq_mul, sub_smul_dslope, b, sub_zero]
  have z : H 1 = 0 := by norm_num [e] at a; exact a
  have f (s) (n : poles s ≠ 0) : G s / poles s = dslope H 1 s := by
    have := sub_smul_dslope H 1 s
    rw [z, sub_zero, smul_eq_mul] at this
    rw [div_eq_iff n, e, ← this, poles]; ring
  have d : DifferentiableOn ℂ (dslope H 1) {s | 0 < s.re} := (differentiableOn_dslope ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))).2
    ((differentiableOn_dslope half_mem).2 ((differentiableOn_dslope half_mem).2 h.holomorphic))
  obtain ⟨C, le⟩ := h.far
  rw [jump, sub_eq_zero, vert_congr fun s e => f s (poles_ne_zero (by grind)), vert_congr (σ := ε) fun s e => f s (poles_ne_zero (by grind))]
  refine (Thin.shift ⟨d.mono fun _ k => p.trans_le k.1, C, 1, fun s m t => f s ?_ ▸ le s m t⟩ (by linarith) 0).symm
  simp only [poles, ne_eq, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff two_ne_zero]
  rintro (rfl | rfl) <;> norm_num at t

theorem exists_jump : ∃ a b c : ℂ, ∀ G, Bounded ε G → jump ε G = a * G 1 + b * G (1 / 2) + c * deriv G (1 / 2) := by
  obtain ⟨E, k, z, n, d⟩ : ∃ E, Bounded ε E ∧ E (1 / 2) = 0 ∧ E 1 ≠ 0 ∧ HasDerivAt E 1 (1 / 2) := by
    refine ⟨fun s => cexp (s - 1 / 2) - 1, .sub ?_ (.const 1), by simp, sub_ne_zero.2 fun e => ?_, ?_⟩
    · simpa [sub_eq_add_neg, exp_add] using (Bounded.exp p 1).mul (.const (cexp (-(1 / 2))))
    · have := congrArg norm e; norm_num [norm_exp] at this
    · simpa using ((hasDerivAt_id (2⁻¹ : ℂ)).sub_const 2⁻¹).cexp
  let a := jump ε (fun s => E s * E s) / E 1 ^ 2
  refine ⟨a, jump ε (fun _ => 1) - a, jump ε E - a * E 1, fun G h => ?_⟩
  let c := (G 1 - G (1 / 2) - deriv G (1 / 2) * E 1) / E 1 ^ 2
  have h₁ := h.sub ((Bounded.const (G (1 / 2))).mul (.const 1))
  have h₂ := h₁.sub ((Bounded.const (deriv G (1 / 2))).mul k)
  have := (h₂.sub ((Bounded.const c).mul (k.mul k))).jump_zero p l (by simp only [c]; field_simp; ring) (by rw [z]; simp)
    (((((h.holomorphic.hasDerivAt half_mem).sub_const _).fun_sub (d.const_mul _)).fun_sub ((d.fun_mul d).const_mul c)).deriv.trans (by rw [z]; simp))
  rw [h₂.jump_sub p l (k.mul k), h₁.jump_sub p l k, h.jump_sub p l (.const 1)] at this
  simp only [a, c] at this ⊢
  linear_combination this

theorem exists_residues : ∃ a b c : ℂ, ∀ G, Bounded ε G → ∀ y : ℝ, vert (fun s => G s / poles s) 2 y -
    (a * G 1 * rexp y + (b * G (1 / 2) + c * deriv G (1 / 2) + c * G (1 / 2) * y) * rexp (y / 2)) = vert (fun s => G s / poles s) ε y := by
  obtain ⟨a, b, c, e⟩ := exists_jump p l
  refine ⟨a, b, c, fun G h y => ?_⟩
  have := e _ ((Bounded.exp p y).mul h)
  rw [(((hasDerivAt_id' _).mul_const (y : ℂ)).cexp.fun_mul (h.holomorphic.hasDerivAt half_mem)).deriv] at this
  simp only [jump, vert, ofReal_zero, mul_zero, exp_zero, one_mul, mul_div_assoc, one_div_mul_eq_div] at this ⊢
  push_cast at this ⊢
  linear_combination this

omit p l

theorem bessel (c : Continuous φ) (K : Finset ℕ) (x : ℝ) :
    ∑ k ∈ K, ‖∫ t in x..x + 1, cexp (t * I * k) * φ t‖ ^ 2 ≤ 2 * π * ∫ t in x..x + 1, ‖φ t‖ ^ 2 := by
  have lt : x < x + 2 * π := by simp [Real.pi_pos]
  have m : x + 1 ∈ Icc x (x + 2 * π) := by grind [Real.two_le_pi]
  have h := hasSum_sq_fourierCoeffOn lt (f := {t | t ≤ x + 1}.indicator φ) (.indicator measurableSet_Iic
    ((memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).2 (c.norm.fun_pow 2).integrableOn_Ioc))
  have le := sum_le_hasSum (K.image fun k : ℕ => (-k : ℤ)) (fun _ _ => sq_nonneg _) h
  have e (k : ℕ) : fourierCoeffOn lt ({t | t ≤ x + 1}.indicator φ) (-k) = (2 * π)⁻¹ • ∫ t in x..x + 1, cexp (t * I * k) * φ t := by
    rw [fourierCoeffOn_eq_integral, ← intervalIntegral.integral_indicator m]
    simp only [fourier_coe_apply, indicator_mul_right, smul_eq_mul]
    simp only [add_sub_cancel_left, one_div]
    congr! 5 with t; push_cast; field_simp
  have f : ∫ t in x..x + 2 * π, ‖{t | t ≤ x + 1}.indicator φ t‖ ^ 2 = ∫ t in x..x + 1, ‖φ t‖ ^ 2 := by
    rw [← intervalIntegral.integral_indicator m]; congr with t; by_cases h : t ≤ x + 1 <;> simp [h]
  rw [Finset.sum_image (by simp [InjOn]), f, add_sub_cancel_left] at le
  simp only [e, norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs, smul_eq_mul] at le
  rwa [sq, mul_assoc, mul_le_mul_iff_right₀ (by positivity), inv_mul_le_iff₀ (by positivity)] at le

theorem exists_bessel : ∃ C, ∀ (φ : ℝ → ℂ) (M : ℝ), Continuous φ → Integrable φ → (∀ x : ℝ, ∫ t in x..x + 1, ‖φ t‖ ^ 2 ≤ M / (1 + |x|) ^ 4) →
    ∀ K : Finset ℕ, ∑ k ∈ K, ‖∫ t : ℝ, cexp (t * I * k) * φ t‖ ^ 2 ≤ C * M := by
  obtain ⟨S, sum⟩ : Summable fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    apply Summable.of_nat_of_neg <;> simpa [add_comm] using this
  refine ⟨2 * π * S ^ 2, fun φ M c i h K => ?_⟩
  have p : 0 ≤ M := by simpa using (intervalIntegral.integral_nonneg (by simp) fun _ _ => sq_nonneg _).trans (h 0)
  have a := (Pi.hasSum.2 fun k : K => (i.bdd_mul (f := fun t : ℝ => cexp (t * I * k.1)) (c := 1) (by fun_prop)
    (by simp [norm_exp])).hasSum_intervalIntegral 0).mapL (EuclideanSpace.equiv K ℂ).symm.toContinuousLinearMap
  have n (f : ℕ → ℂ) : ‖(EuclideanSpace.equiv K ℂ).symm.toContinuousLinearMap fun k => f k‖ ^ 2 = ∑ k ∈ K, ‖f k‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq _).trans (K.sum_coe_sort fun k => ‖f k‖ ^ 2)
  have le := a.norm_le_of_bounded (sum.mul_left √(2 * π * M)) fun m => le_of_sq_le_sq (by
    grw [n fun k => ∫ t in 0 + (m : ℝ)..0 + m + 1, cexp (t * I * k) * φ t, bessel c, h, zero_add, mul_pow, Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)) (by positivity)
  grw [← n, le, mul_pow, Real.sq_sqrt (by positivity), mul_right_comm]

end Automorphic.Fourth.Mellin
