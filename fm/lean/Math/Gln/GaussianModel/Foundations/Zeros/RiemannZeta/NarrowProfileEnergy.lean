import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.ExplicitFormula

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun ComplexConjugate
open scoped ContDiff
variable {A : ℝ → ℝ} {g S : ℝ → ℂ} {s z : ℂ} {n : ℝ → ℕ} {x : ℝ}

theorem norm_archimedean_k2_one_sub_le (p : 0 < x) : ‖arch k2 1 x - (x⁻¹ / 2 : ℝ)‖ ≤ (x ^ 2)⁻¹ := by
  have l : (-x : ℂ).re < 0 := by simpa
  rw [show ((x⁻¹ / 2 : ℝ) : ℂ) = ∫ ξ : ℝ in Ioi 0, exp (-x * ξ) / 2 by rw [integral_div, integral_exp_mul_complex_Ioi l]; simp,
    arch, ← integral_sub (dom_k2.integrable_mul (d := 1) measurable_one (by simp) p) ((integrableOn_exp_mul_complex_Ioi l 0).div_const 2),
    ← integral_indicator measurableSet_Ioi]
  refine (norm_integral_le_of_norm_le (integrable_rampExponential (s := x) p).re (.of_forall fun ξ => ?_)).trans_eq ?_
  · rw [rampExponential_eq_indicator]
    by_cases m : ξ ∈ Ioi 0
    swap; · simp [m]
    have q := primeDensity_pos m
    have a := Real.add_one_le_exp (-2 * ξ)
    have b : (2 * ξ + 1) * Real.exp (-2 * ξ) ≤ 1 := by grw [Real.add_one_le_exp]; rw [← Real.exp_add]; simp
    simp only [indicator_of_mem m, k2, Pi.one_apply, one_mul, RCLike.re_to_complex]
    convert_to ‖(((ξ / (1 - Real.exp (-2 * ξ)) - 1 / 2) * Real.exp (-x * ξ) : ℝ) : ℂ)‖ ≤ ((ξ * Real.exp (-x * ξ) : ℝ) : ℂ).re using 2
    · push_cast; ring
    · simp
    rw [Complex.norm_of_nonneg (mul_nonneg (by rw [sub_nonneg, le_div_iff₀ q]; linarith) (Real.exp_nonneg _)), ofReal_re]
    gcongr
    rw [sub_le_iff_le_add, div_le_iff₀ q]; linarith
  · rw [integral_re (integrable_rampExponential (s := x) p), integral_expTestFunction p, one_div, ← ofReal_pow, ← ofReal_inv]; rfl

theorem norm_archimedean_k1_one_sub_le (l : 1 ≤ x) : ‖arch k1 1 x - (Real.log x / 2 : ℝ)‖ ≤ 1 - x⁻¹ := by
  have d {x : ℝ} (l : 1 ≤ x) := (hasDerivAt_archimedean_k1 (s := x) (d := 1) measurable_one (by simp) (one_pos.trans_le l)).comp_ofReal.fun_sub
    ((Real.hasDerivAt_log (x := x) (by positivity)).div_const 2).ofReal_comp
  have e {x : ℝ} (l : 1 ≤ x) := (hasDerivAt_inv (x := x) (by positivity)).const_sub 1
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1) (b := x) (fun x m => (d m.1).continuousAt.continuousWithinAt)
    (fun x m => (d m.1).hasDerivWithinAt) (by simp [arch, k1]) (fun x m => (e m.1).continuousAt.continuousWithinAt)
    (fun x m => (e m.1).hasDerivWithinAt) (fun x m => (norm_archimedean_k2_one_sub_le (one_pos.trans_le m.1)).trans (by simp)) ⟨l, le_rfl⟩

theorem poles_near (F : LFun.Formula 1 1 1 fun t => n t) :
    ∃ C ≥ 0, ∀ s : ℂ, 2 ≤ s.re → ‖poles (fun t => n t) (up s) * -I - (Real.log s.re / 2 : ℝ)‖ ≤ C + 4 * (‖s‖ / s.re) := by
  obtain ⟨B, e⟩ := F.first
  obtain ⟨L, sum⟩ := (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (logCoeff 1)) (s := (2 : ℝ))
    (by rw [LSeries.abscissaOfAbsConv_logMul]; exact abscissa_lt F.bound (by simp))).norm
  refine ⟨1 + 1 + |L| + 1 + ‖B‖, by positivity, fun s l => ?_⟩
  have inv {s : ℂ} (l : 1 ≤ s.re) : ‖s⁻¹‖ ≤ 1 := norm_inv s ▸ inv_le_one_of_one_le₀ (l.trans (re_le_norm s))
  have := (convex_halfSpace_re_ge s.re).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / (s.re / 2)) (x := (s.re : ℂ)) (y := s)
    (fun z (m : s.re ≤ z.re) => (hasDerivAt_archimedean_k1 F.measurable F.bound (by linarith)).hasDerivWithinAt)
    (fun z (m : s.re ≤ z.re) => (norm_archimedean_k2_le F.bound (by linarith)).trans (by gcongr; linarith)) (le_refl s.re) (le_refl s.re)
  grw [norm_sub_le s, norm_real, Real.norm_eq_abs, abs_re_le_norm] at this
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le
    (inv (s := s) (by linarith)) (inv (s := s - 1) (by simp; linarith)))
    ((tsum_of_norm_bounded sum (LSeries.norm_term_le_of_re_le_re _ l)).trans (le_abs_self L)))
    ((norm_archimedean_k1_one_sub_le (x := s.re) (by linarith)).trans (sub_le_self _ (by positivity)))) le_rfl) (this.trans_eq (by ring)))
  rw [e s (by linarith), LSeries]; ring

theorem pole_eq (t : ℝ) (s : ℂ) : pole t (up s) * -I = (s - (1 / 2 + t * I))⁻¹ - (t⁻¹ : ℝ) * I := by
  rw [pole, show up s - t = -I * (s - (1 / 2 + t * I)) by unfold up; linear_combination -t * I_sq, add_mul, mul_inv_rev,
    inv_mul_cancel_right₀ (by simp)]
  simp [sub_eq_add_neg]

theorem pole_le (h : Sparse fun t => n t) : ∃ u : ℝ → ℝ, Summable u ∧ ∀ s : ℂ, 2 ≤ s.re → ∀ t, ‖n t * (pole t (up s) * -I)‖ ≤ u t * ‖s‖ ^ 2 := by
  refine ⟨_, ((h.summable_mul small_pole (up 2)).mul_right (-I)).norm.add ((summable_of_sparse h).mul_right 16), fun s l t => ?_⟩
  have two := l.trans (re_le_norm s)
  rw [show n t * (pole t (up s) * -I) = n t * pole t (up 2) * -I + n t * ((s - (1 / 2 + t * I))⁻¹ - (2 - (1 / 2 + t * I))⁻¹) by
    rw [mul_assoc, pole_eq, pole_eq]; ring, inv_sub_inv' (ne_zero_of_re_pos (by simp; linarith)) (ne_zero_of_re_pos (by norm_num)),
    sub_sub_sub_cancel_right, add_mul]
  refine norm_add_le_of_le (le_mul_of_one_le_right (norm_nonneg _) (by nlinarith)) ((norm_mul_le_of_le (Complex.norm_natCast _).le
    (norm_mul_le_of_le (norm_mul_le_of_le (norm_inv_sub_rho l t) (norm_sub_le_of_le (r₁ := ‖s‖) (by simpa) le_rfl))
    (norm_inv_sub_rho le_rfl t))).trans_eq (by rw [Complex.norm_two]; ring))

def lap (A : ℝ → ℝ) (z : ℂ) : ℂ := ∫ ξ : ℝ, A ξ * exp (z * ξ)

theorem integrable_lap (a : Continuous A) (c : HasCompactSupport A) (z : ℂ) : Integrable fun ξ : ℝ => A ξ * exp (z * ξ) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (c.comp_left ofReal_zero).mul_right

theorem continuous_lap (a : Continuous A) (c : HasCompactSupport A) : Continuous (lap A) :=
  continuousOn_univ.1 <| continuousOn_integral_of_compact_support c (by fun_prop) fun _ _ _ m => by simp [image_eq_zero_of_notMem_tsupport m]

theorem lap_bound (a : Continuous A) (c : HasCompactSupport A) (b : ℝ) : ∃ K ≥ 0, ∀ z : ℂ, |z.re| ≤ b → ‖lap A z‖ ≤ K := by
  refine ⟨∫ ξ, ‖A ξ‖ * Real.exp (b * |ξ|), by positivity, fun z l => norm_integral_le_of_norm_le
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) c.norm.mul_right) (.of_forall fun ξ => norm_mul_le_of_le (by simp) ?_)⟩
  grw [← l, ← abs_mul, ← le_abs_self]; simp [norm_exp]

theorem lap_ofReal (x : ℝ) : lap A x = (∫ ξ, A ξ * Real.exp (x * ξ) : ℝ) := by simp [lap, ← integral_complex_ofReal]

theorem lap_div {r : ℝ} (p : 0 < r) : lap (fun ξ => A (ξ / r)) z = r * lap A (r * z) := by
  have : (r : ℂ) ≠ 0 := by simpa using p.ne'
  convert Measure.integral_comp_div (fun ξ : ℝ => A ξ * exp (r * z * ξ)) r using 1
  · unfold lap; congr 1; ext ξ; push_cast; field_simp
  · simp [abs_of_pos p, lap]

theorem norm_integral_sq {f : ℝ → ℂ} (i : Integrable f) : ‖∫ ξ, f ξ‖ ^ 2 = 2 * (∫ σ, conj (f σ) * ∫ ξ in Ioi σ, f ξ).re := by
  let k (p : ℝ × ℝ) := conj (f p.1) * f p.2
  have j : Integrable k (volume.prod volume) := (conjCLE.toContinuousLinearMap.integrable_comp i).mul_prod i
  have m : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have a : ∫ p in {p | p.1 < p.2}, k p ∂volume.prod volume = ∫ σ, conj (f σ) * ∫ ξ in Ioi σ, f ξ := by
    rw [← integral_indicator m, integral_prod _ (j.indicator m)]
    congr 1; ext σ; rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]; rfl
  have b : ∫ p in {p | p.1 < p.2}ᶜ, k p ∂volume.prod volume = conj (∫ σ, conj (f σ) * ∫ ξ in Ioi σ, f ξ) := by
    rw [← integral_indicator m.compl, integral_prod_symm _ (j.indicator m.compl), ← integral_conj]
    congr 1; ext σ
    rw [← integral_Ici_eq_integral_Ioi, ← integral_const_mul, ← integral_conj, ← integral_indicator measurableSet_Ici]
    simp [indicator_apply, k, mul_comm]
  have := integral_add_compl m j
  rw [a, b, integral_prod_mul (fun σ => conj (f σ)) f, integral_conj, conj_mul', add_conj] at this
  exact mod_cast this.symm

theorem Waves.norm_sq (h : Waves A g S) (a : Continuous A) (c : HasCompactSupport A) (l : z.re < 2) :
    Integrable (fun y => g y * lap A ((2 * z.re : ℝ) - S y) * (S y - z)⁻¹) ∧
    ‖lap A z‖ ^ 2 = 2 * (∫ y, g y * lap A ((2 * z.re : ℝ) - S y) * (S y - z)⁻¹).re := by
  have := h.path
  have j : Integrable (Function.uncurry fun (y σ : ℝ) => g y * (A σ * exp (((2 * z.re : ℝ) - S y) * σ)) * (S y - z)⁻¹) (volume.prod volume) := by
    refine (((h.integrable.mul_prod (integrable_lap a c ((2 * z.re : ℝ) - 2))).mul_bdd (g := fun p => exp ((2 - S p.1) * p.2)) (c := 1) (by fun_prop)
      (by simp [norm_exp, h.re])).mul_bdd (g := fun p => (S p.1 - z)⁻¹) (c := (2 - z.re)⁻¹) (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p => ?_)).congr (.of_forall fun p => congrArg (· * _) ?_)
    · rw [norm_inv]; exact inv_anti₀ (by linarith) (by simpa [h.re] using re_le_norm (S p.1 - z))
    · simp only [mul_assoc, ← exp_add]; congr 3; ring
  simp only [lap, ← integral_const_mul, ← integral_mul_const]
  refine ⟨j.integral_prod_left, ?_⟩
  rw [norm_integral_sq (integrable_lap a c z), integral_integral_swap j]
  congr 3; ext σ
  have := h.swap (μ := volume.restrict (Ioi σ)) (w := fun ξ => exp (z * ξ))
  simp only [← exp_add, ← add_mul, mul_comm (exp _) (A _ : ℂ)] at this
  rw [(this (integrableOn_exp_mul_complex_Ioi (by simpa) σ)).2, ← integral_const_mul]
  congr 1; ext y
  rw [integral_exp_mul_complex_Ioi (by simpa [h.re]), ← add_conj, ← neg_sub z, inv_neg]
  simp only [map_mul, ← exp_conj, conj_ofReal, sub_eq_add_neg, add_mul, exp_add]; ring

theorem narrow_le (F : LFun.Formula 1 1 1 fun t => n t) (d : ContDiff ℝ ∞ A) (c : HasCompactSupport A) : ∃ C, ∀ r ∈ Ioo (0 : ℝ) 1,
    ∑' t, n t * ‖tilde (fun ξ => A (ξ / r)) t‖ ^ 2 ≤ r * ((lap (A * A) r).re * Real.log (2 / r) + C) := by
  obtain ⟨g, S, h⟩ := exists_waves d c
  obtain ⟨K, K₀, bound⟩ := lap_bound d.continuous c 2
  obtain ⟨C, C₀, near⟩ := poles_near F
  obtain ⟨u, sum, le⟩ := pole_le F.sparse
  refine ⟨2 * ∫ y, K * (C + 1) * (‖g y‖ * ‖S y‖ ^ 2), fun r ⟨p, l⟩ => ?_⟩
  have r₀ : (r : ℂ) ≠ 0 := by simpa using p.ne'
  let k (y) := g y * lap A (r - S y)
  have small (y) : ‖k y‖ ≤ ‖g y‖ * K := norm_mul_le_of_le le_rfl (bound _ (by simp [h.re, abs_le]; constructor <;> linarith))
  have far (y) : 2 ≤ (S y / r).re := by rw [div_ofReal_re, h.re]; exact le_div_self zero_le_two p l.le
  obtain ⟨i, total⟩ : Integrable k ∧ lap (A * A) r = ∫ y, k y := by
    have := h.swap (μ := volume) (w := fun ξ => A ξ * exp (r * ξ))
    simp only [mul_assoc, ← exp_add, ← add_mul, mul_comm (exp _) (A _ : ℂ)] at this
    simpa only [lap, k, Pi.mul_apply, ofReal_mul, mul_assoc, sub_eq_add_neg] using this (integrable_lap d.continuous c _)
  have term (t : ℝ) : Integrable (fun y => k y * (pole t (up (S y / r)) * -I)) ∧
      ‖tilde (fun ξ => A (ξ / r)) t‖ ^ 2 = 2 * r * (∫ y, k y * (pole t (up (S y / r)) * -I)).re := by
    have := h.norm_sq d.continuous c (z := r * (1 / 2 + t * I)) (by simp; linarith)
    rw [show 2 * (r * (1 / 2 + t * I)).re = r by simp; ring] at this
    have e (y) : k y * (pole t (up (S y / r)) * -I) = r * (k y * (S y - r * (1 / 2 + t * I))⁻¹) - k y * ((t⁻¹ : ℝ) * I) := by
      rw [pole_eq, div_sub' r₀, inv_div]; ring
    simp only [e]
    refine ⟨(this.1.const_mul _).sub (i.mul_const _), ?_⟩
    rw [integral_sub (this.1.const_mul _) (i.mul_const _), integral_const_mul, integral_mul_const, ← total, lap_ofReal,
      show tilde _ t = _ from lap_div p, norm_mul, mul_pow, this.2]
    simp; ring
  have H : HasSum (fun t => ∫ y, k y * (n t * (pole t (up (S y / r)) * -I))) (∫ y, k y * (poles (fun t => n t) (up (S y / r)) * -I)) := by
    refine hasSum_integral sum (h.decay.const_mul (K / ‖(r : ℂ)‖ ^ 2))
      (fun t => by simpa only [mul_left_comm (k _) (n t : ℂ)] using ((term t).1.const_mul (n t)).1)
      (fun t y => (norm_mul_le_of_le (small y) (le _ (far y) t)).trans_eq (by rw [norm_div]; ring)) fun y => .mul_left _ ?_
    simpa only [mul_assoc, poles] using (F.sparse.summable_mul small_pole (up (S y / r))).hasSum.mul_right (-I)
  let E (y) := k y * (poles (fun t => n t) (up (S y / r)) * -I - (Real.log (2 / r) / 2 : ℝ))
  have b (y) : ‖E y‖ ≤ K * (C + 1) * (‖g y‖ * ‖S y‖ ^ 2) := by
    have := near _ (far y)
    rw [div_ofReal_re, h.re, norm_div, Complex.norm_of_nonneg p.le, div_div_div_cancel_right₀ p.ne'] at this
    have two := h.two_le y
    exact (norm_mul_le_of_le (small y) (this.trans (show _ ≤ (C + 1) * ‖S y‖ ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ ‖S y‖ ^ 2 by nlinarith) C₀]))).trans_eq (by ring)
  have cont : Continuous fun y => poles (fun t => n t) (up (S y / r)) := continuous_iff_continuousAt.2 fun y =>
    (F.sparse.hasDerivAt_poles (up_im' (one_lt_two.trans_le (far y)))).continuousAt.comp (f := fun y => up (S y / r)) (by
      have := h.path; unfold up; fun_prop)
  have j : Integrable E := (h.decay.const_mul _).mono' (i.1.mul ((cont.mul_const _).sub continuous_const).aestronglyMeasurable) (.of_forall b)
  rw [show (fun y => k y * (poles (fun t => n t) (up (S y / r)) * -I)) = fun y => k y * (Real.log (2 / r) / 2 : ℝ) + E y by ext; simp only [E]; ring,
    integral_add (i.mul_const _) j, integral_mul_const, ← total] at H
  rw [(((hasSum_re H).mul_left (2 * r)).congr_fun fun t => ?_).tsum_eq]
  · grw [add_re, re_mul_ofReal, re_le_norm (integral _ _), norm_integral_le_of_norm_le (h.decay.const_mul _) (.of_forall b)]
    exact le_of_eq (by ring)
  · simp only [mul_left_comm (k _) (n t : ℂ), integral_const_mul, (term t).2]
    rw [← ofReal_natCast, re_ofReal_mul]; ring

theorem narrow (F : LFun.Formula 1 1 1 fun t => n t) (d : ContDiff ℝ ∞ A) (c : HasCompactSupport A) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∑' t, n t * ‖tilde (fun ξ => A (ξ / r)) t‖ ^ 2 ≤ Real.log r⁻¹ * r * ((∫ ξ, A ξ ^ 2) + ε) := by
  obtain ⟨C, le⟩ := narrow_le F d c
  have L := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have J : Tendsto (fun r : ℝ => (lap (A * A) r).re) (𝓝[>] 0) (𝓝 (∫ ξ, A ξ ^ 2)) := tendsto_nhdsWithin_of_tendsto_nhds <|
    (continuous_re.comp ((continuous_lap (d.continuous.mul d.continuous) c.mul_right).comp continuous_ofReal)).tendsto' _ _ (by
      simp only [Function.comp, lap_ofReal]; simp [sq])
  filter_upwards [Ioo_mem_nhdsGT one_pos, L.eventually_gt_atTop 0,
    (J.add (((J.mul_const (Real.log 2)).add_const C).div_atTop L)).eventually_le_const (add_lt_add_right p _)] with r m q l
  have := m.1
  simp only [Function.comp] at q l
  grw [le r m, ← l, div_eq_mul_inv 2, Real.log_mul two_ne_zero (by positivity)]
  generalize Real.log r⁻¹ = x at q
  exact le_of_eq (by field_simp; ring)

end GaussianFoundations.Zeros.Zeta
