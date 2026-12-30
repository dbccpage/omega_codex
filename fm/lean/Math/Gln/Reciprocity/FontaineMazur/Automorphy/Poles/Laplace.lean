import Mathlib

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped FourierTransform Convolution Nat

namespace FontaineMazurTheory.Automorphy.Poles

def laplace (g : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t : ℝ, Complex.exp (-z * t) * g t

def convolve (f g : ℝ → ℂ) (t : ℝ) : ℂ := ∫ y, f y * g (t - y)

structure HalfLineExponentialBound (r M σ : ℝ) (g : ℝ → ℂ) : Prop where
  continuous : Continuous g
  zero : ∀ t < r, g t = 0
  le : ∀ t, ‖g t‖ ≤ exp (M + σ * t)

variable {r r' M M' σ σ' : ℝ} {f g : ℝ → ℂ} {z : ℂ}

theorem norm_kernel (z : ℂ) (t : ℝ) : ‖Complex.exp (-z * t)‖ = exp (-z.re * t) := by simp [Complex.norm_exp]

theorem laplace_shift (c : ℂ) (a : ℝ) (g : ℝ → ℂ) (z : ℂ) :
    laplace (fun t => c * g (t - a)) z = c * Complex.exp (-z * a) * laplace g z := by
  rw [laplace, laplace, ← integral_const_mul, ← integral_add_right_eq_self _ a]
  congr 1; ext t
  rw [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

theorem laplace_line (g : ℝ → ℂ) (c y : ℝ) :
    𝓕 (fun t : ℝ => Complex.exp (-c * t) * g t) y = laplace g (c + (2 * π * y : ℝ) * Complex.I) := by
  rw [fourier_real_eq_integral_exp_smul, laplace]
  congr 1; ext t
  rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]; push_cast; ring_nf

namespace HalfLineExponentialBound

theorem of_le (cont : Continuous g) (zero : ∀ t < r, g t = 0) (le : ∀ t ≥ r, ‖g t‖ ≤ exp (M + σ * t)) :
    HalfLineExponentialBound r M σ g :=
  ⟨cont, zero, fun t => (lt_or_ge t r).elim (fun h => by simp [zero t h, exp_nonneg]) (le t)⟩

theorem mono (h : HalfLineExponentialBound r M σ g) (hσ : σ ≤ σ') (hM : M + σ * r ≤ M' + σ' * r) : HalfLineExponentialBound r M' σ' g :=
  of_le h.1 h.2 fun t ht => (h.3 t).trans (exp_le_exp.2 (by nlinarith))

theorem of_compact (cont : Continuous g) (zero : ∀ t < r, g t = 0) (zero' : ∀ t > r', g t = 0) (σ : ℝ) :
    ∃ M, HalfLineExponentialBound r M σ g := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := r) (b := r')).bddAbove_image (f := fun t => ‖g t‖ - σ * t) (by fun_prop)
  refine ⟨M, of_le cont zero fun t ht => (lt_or_ge r' t).elim (fun h => by simp [zero' t h, exp_nonneg]) fun h => ?_⟩
  have : ‖g t‖ - σ * t ≤ M := hM ⟨t, ⟨ht, h⟩, rfl⟩
  linarith [add_one_le_exp (M + σ * t)]

theorem of_decay (h : HalfLineExponentialBound r M σ g) {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ σ + B)
    (le : ∀ t ≥ x, ‖g t‖ ≤ exp (M - B * t)) : HalfLineExponentialBound r (M + (σ + B) * x) (-B) g :=
  ⟨h.1, h.2, fun t => (le_total t x).elim (fun k => (h.3 t).trans (exp_le_exp.2 (by nlinarith)))
    fun k => (le t k).trans (exp_le_exp.2 (by nlinarith))⟩

private theorem majorant (h : HalfLineExponentialBound r M σ g) {c : ℝ} (hc : σ < c) :
    Integrable (fun t => exp (-c * t) * ‖g t‖) ∧ ∫ t, exp (-c * t) * ‖g t‖ ≤ exp (M + (σ - c) * r) / (c - σ) := by
  have int : Integrable ((Ioi r).indicator fun t => exp M * exp ((σ - c) * t)) :=
    (integrable_indicator_iff measurableSet_Ioi).2 ((integrableOn_exp_mul_Ioi (sub_neg.2 hc) r).const_mul _)
  have le : ∀ᵐ t, exp (-c * t) * ‖g t‖ ≤ (Ioi r).indicator (fun t => exp M * exp ((σ - c) * t)) t := by
    filter_upwards [volume.ae_ne r] with t ht
    rcases ht.lt_or_gt with ht | ht
    · simp [h.2 t ht, ht.le]
    · grw [indicator_of_mem (mem_Ioi.2 ht), h.3, ← exp_add, ← exp_add, exp_le_exp]; linarith
  have := h.1
  have int' : Integrable fun t => exp (-c * t) * ‖g t‖ := int.mono' (by fun_prop) (by simpa using le)
  refine ⟨int', (integral_mono_ae int' int le).trans_eq ?_⟩
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_Ioi (sub_neg.2 hc), exp_add,
    ← neg_sub σ c, div_neg]
  ring

theorem integrable_norm (h : HalfLineExponentialBound r M σ g) {c : ℝ} (hc : σ < c) : Integrable fun t => exp (-c * t) * ‖g t‖ :=
  (majorant h hc).1

theorem integral_norm_le (h : HalfLineExponentialBound r M σ g) {c : ℝ} (hc : σ + 1 ≤ c) :
    ∫ t, exp (-c * t) * ‖g t‖ ≤ exp (M + (σ - c) * r) :=
  (majorant h (by linarith)).2.trans (div_le_self (exp_nonneg _) (by linarith))

theorem integrable (h : HalfLineExponentialBound r M σ g) (hz : σ < z.re) : Integrable fun t : ℝ => Complex.exp (-z * t) * g t :=
  have := h.1
  (h.integrable_norm hz).mono' (by fun_prop) (.of_forall fun t => by rw [norm_mul, norm_kernel])

theorem norm_laplace_le (h : HalfLineExponentialBound r M σ g) (hz : σ + 1 ≤ z.re) : ‖laplace g z‖ ≤ exp (M + (σ - z.re) * r) :=
  (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul, norm_kernel] using h.integral_norm_le hz)

theorem differentiableAt (h : HalfLineExponentialBound r M σ g) (hz : σ + 1 < z.re) : DifferentiableAt ℂ (laplace g) z := by
  obtain ⟨c, hc, hc'⟩ := exists_between hz
  have := h.1
  have h' : HalfLineExponentialBound r (M + 2 * |r|) (σ + 1) fun t => t * g t := of_le (by fun_prop) (fun t ht => by simp [h.2 t ht])
    fun t ht => by
      have : |t| ≤ exp (2 * |r| + t) := le_trans (by clear * - ht; grind) (add_one_le_exp _)
      grw [norm_mul, Complex.norm_real, norm_eq_abs, this, h.3, ← exp_add, exp_le_exp]; linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z (t : ℝ) => Complex.exp (-z * t) * g t)
    (F' := fun z t => -(Complex.exp (-z * t) * (t * g t)))
    (Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hc' (lt_add_one z.re)))
    (.of_forall fun _ => by fun_prop) (h.integrable (by linarith)) (by fun_prop) (.of_forall fun t s hs => ?_)
    ((h'.integrable_norm hc).add (h'.integrable_norm (c := z.re + 1) (by linarith)))
    (.of_forall fun t s _ => ?_)).2.differentiableAt
  · rw [norm_neg, norm_mul, norm_kernel, Pi.add_apply, ← add_mul]
    gcongr
    rcases le_total 0 t with ht | ht
    · exact le_add_of_le_of_nonneg (exp_le_exp.2 (by nlinarith [hs.1])) (exp_nonneg _)
    · exact le_add_of_nonneg_of_le (exp_nonneg _) (exp_le_exp.2 (by nlinarith [hs.2]))
  · exact (((hasDerivAt_neg' s).mul_const (t : ℂ)).cexp.mul_const (g t)).congr_deriv (by ring)

theorem laplace_sub (hf : HalfLineExponentialBound r M σ f) (hg : HalfLineExponentialBound r' M' σ' g) (hz : σ < z.re) (hz' : σ' < z.re) :
    laplace (f - g) z = laplace f z - laplace g z := by
  simpa only [laplace, Pi.sub_apply, mul_sub] using integral_sub (hf.integrable hz) (hg.integrable hz')

theorem eq_of_laplace (hf : HalfLineExponentialBound r M σ f) (hg : HalfLineExponentialBound r' M' σ' g) {c : ℝ} (hc : σ < c) (hc' : σ' < c)
    (h : ∀ z : ℂ, z.re = c → laplace f z = laplace g z) : f = g := by
  have int : Integrable fun t : ℝ => Complex.exp (-c * t) * (f - g) t := by
    simp only [Pi.sub_apply, mul_sub]
    exact (hf.integrable (z := c) hc).sub (hg.integrable (z := c) hc')
  have zero : 𝓕 (fun t : ℝ => Complex.exp (-c * t) * (f - g) t) = 0 := funext fun y => by
    rw [laplace_line, hf.laplace_sub hg (by simpa) (by simpa), h _ (by simp), sub_self]; rfl
  ext t
  have := int.fourierInv_fourier_eq (zero ▸ integrable_zero ..) (v := t)
    (Continuous.continuousAt (.mul (by fun_prop) (hf.1.sub hg.1)))
  rw [zero] at this
  simpa [fourierInv_eq, sub_eq_zero] using this.symm

protected theorem convolve (hf : HalfLineExponentialBound r M σ f) (hg : HalfLineExponentialBound r' M' σ' g) (h : σ + 1 ≤ σ') :
    HalfLineExponentialBound (r + r') (M + (σ - σ') * r + M') σ' (convolve f g) := by
  have le (t y) : ‖f y * g (t - y)‖ ≤ exp (-σ' * y) * ‖f y‖ * exp (M' + σ' * t) := by
    grw [norm_mul, hg.3, mul_comm _ ‖f y‖, mul_assoc, ← exp_add]; gcongr _ * exp ?_; linarith
  have int := hf.integrable_norm (c := σ') (by linarith)
  have := hf.1; have := hg.1
  refine ⟨continuous_iff_continuousAt.2 fun t => continuousAt_of_dominated (.of_forall fun _ => by fun_prop) ?_
    (int.mul_const (exp (M' + (σ' * t + 1)))) (.of_forall fun _ => by fun_prop),
    fun t ht => integral_eq_zero_of_ae (.of_forall fun y => ?_), fun t => ?_⟩
  · filter_upwards [(tendsto_id.const_mul σ').eventually_le_const (lt_add_one (σ' * t))] with s hs
    exact .of_forall fun y => (le s y).trans (by gcongr; exact hs)
  · rcases lt_or_ge y r with k | k
    · simp [hf.2 y k]
    · simp [hg.2 (t - y) (by linarith)]
  · refine (norm_integral_le_of_norm_le (int.mul_const _) (.of_forall (le t))).trans ?_
    grw [integral_mul_const, hf.integral_norm_le h, ← exp_add, ← add_assoc]

theorem laplace_convolve (hf : HalfLineExponentialBound r M σ f) (hg : HalfLineExponentialBound r' M' σ' g) (hz : σ < z.re) (hz' : σ' < z.re) :
    laplace (convolve f g) z = laplace f z * laplace g z := by
  refine .trans ?_ (integral_convolution (ContinuousLinearMap.mul ℝ ℂ) (hf.integrable hz) (hg.integrable hz'))
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [convolve, convolution_def, ContinuousLinearMap.mul_apply', ← integral_const_mul]
  congr 1; ext y
  rw [mul_mul_mul_comm, ← Complex.exp_add]; push_cast; ring_nf

theorem sub_shift (h : HalfLineExponentialBound r M σ g) {c : ℂ} {a : ℝ} (ha : 0 ≤ a) (hσ : σ ≤ 0) (hc : ‖c‖ ≤ 1) :
    ∃ f, HalfLineExponentialBound r (M + 1 - σ * a) σ f ∧ ∀ z : ℂ, σ < z.re → laplace f z = (1 - c * Complex.exp (-z * a)) * laplace g z := by
  have := h.1
  have k : HalfLineExponentialBound r (M - σ * a) σ fun t => c * g (t - a) := ⟨by fun_prop, fun t ht => by simp [h.2 (t - a) (by linarith)],
    fun t => by grw [norm_mul, hc, one_mul, h.3, exp_le_exp]; linarith⟩
  refine ⟨g - fun t => c * g (t - a), ⟨h.1.sub k.1, fun t ht => by simp only [Pi.sub_apply, h.2 t ht, k.2 t ht, sub_zero],
    fun t => (norm_sub_le _ _).trans ?_⟩, fun z hz => by rw [h.laplace_sub k hz hz, laplace_shift]; ring⟩
  rw [show M + 1 - σ * a + σ * t = 1 + (M - σ * a + σ * t) by ring, exp_add]
  nlinarith [k.3 t, (h.mono (M' := M - σ * a) le_rfl (by nlinarith)).3 t, add_one_le_exp 1, exp_pos (M - σ * a + σ * t)]

end HalfLineExponentialBound

theorem differentiable_laplace (cont : Continuous g) (zero : ∀ t < r, g t = 0) (zero' : ∀ t > r', g t = 0) :
    Differentiable ℂ (laplace g) := fun z =>
  (HalfLineExponentialBound.of_compact cont zero zero' (z.re - 2)).choose_spec.differentiableAt (by linarith)

variable {ι : Type*} {ℓ : ι → ℝ} {c c' : ι → ℂ}

def dirichlet (ℓ : ι → ℝ) (c : ι → ℂ) (s : ℂ) : ℂ := ∑' e, c e * Complex.exp (-s * ℓ e)

def shiftSum (ℓ : ι → ℝ) (c : ι → ℂ) (g : ℝ → ℂ) (x : ℝ) : ℂ := ∑' e, c e * g (x - ℓ e)

structure AbsSumLEExp (ℓ : ι → ℝ) (c : ι → ℂ) (M σ : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ ℓ e
  summable : Summable fun e => ‖c e‖ * exp (-σ * ℓ e)
  le : ∑' e, ‖c e‖ * exp (-σ * ℓ e) ≤ exp M

namespace AbsSumLEExp

theorem mul (h : AbsSumLEExp ℓ c M σ) {k : ι → ℂ} (le : ∀ e, ‖k e‖ ≤ exp (M' - M + (σ' - σ) * ℓ e)) :
    AbsSumLEExp ℓ (fun e => c e * k e) M' σ' := by
  have le (e) : ‖c e * k e‖ * exp (-σ' * ℓ e) ≤ ‖c e‖ * exp (-σ * ℓ e) * exp (M' - M) := by
    grw [norm_mul, le, mul_assoc, mul_assoc, ← exp_add, ← exp_add]; gcongr _ * exp ?_; linarith
  have sum := (h.2.mul_right _).of_nonneg_of_le (fun _ => by positivity) le
  refine ⟨h.1, sum, (sum.tsum_le_tsum le (h.2.mul_right _)).trans ?_⟩
  grw [tsum_mul_right, h.3, ← exp_add, add_sub_cancel]

theorem mono (h : AbsSumLEExp ℓ c M σ) (hM : M ≤ M') (hσ : σ ≤ σ') : AbsSumLEExp ℓ c M' σ' := by
  simpa using h.mul (k := 1) (M' := M') (σ' := σ') fun e => by
    simp only [Pi.one_apply, norm_one, one_le_exp_iff]; nlinarith [h.1 e]

theorem mul_pow (h : AbsSumLEExp ℓ c M σ) (i : ℕ) : AbsSumLEExp ℓ (fun e => c e * (-ℓ e : ℂ) ^ i) (M + log i !) (σ + 1) :=
  h.mul fun e => by
    have := pow_div_factorial_le_exp _ (h.1 e) i
    rw [div_le_iff₀' (by positivity)] at this
    simpa [abs_of_nonneg (h.1 e), exp_add, exp_log (Nat.cast_pos.2 i.factorial_pos)]

theorem norm_term_le (h : AbsSumLEExp ℓ c M σ) (hz : σ ≤ z.re) (e : ι) :
    ‖c e * Complex.exp (-z * ℓ e)‖ ≤ ‖c e‖ * exp (-σ * ℓ e) := by
  have := h.1 e
  rw [norm_mul, norm_kernel]; gcongr

theorem norm_le (h : AbsSumLEExp ℓ c M σ) (hz : σ ≤ z.re) : ‖dirichlet ℓ c z‖ ≤ exp M :=
  (tsum_of_norm_bounded h.2.hasSum (h.norm_term_le hz)).trans h.3

theorem differentiableAt (h : AbsSumLEExp ℓ c M σ) (hz : σ < z.re) : DifferentiableAt ℂ (dirichlet ℓ c) z :=
  have o := isOpen_lt (continuous_const (y := σ)) Complex.continuous_re
  (Complex.differentiableOn_tsum_of_summable_norm (F := fun e s => c e * Complex.exp (-s * ℓ e)) h.2
    (fun _ => by fun_prop) o fun e _ hs => h.norm_term_le (le_of_lt hs) e).differentiableAt (o.mem_nhds hz)

theorem iteratedDeriv_eq (h : AbsSumLEExp ℓ c M σ) (i : ℕ) (hz : σ + 1 < z.re) :
    iteratedDeriv i (dirichlet ℓ c) z = dirichlet ℓ (fun e => c e * (-ℓ e : ℂ) ^ i) z := by
  have o := isOpen_lt (continuous_const (y := σ + 1)) Complex.continuous_re
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, EventuallyEq.deriv_eq (eventually_of_mem (o.mem_nhds hz) fun _ => ih)]
    refine (Complex.hasSum_deriv_of_summable_norm (F := fun e s => c e * (-ℓ e : ℂ) ^ i * Complex.exp (-s * ℓ e))
      (h.mul_pow i).2 (fun _ => by fun_prop) o (fun e _ hs => (h.mul_pow i).norm_term_le (le_of_lt hs) e)
      hz).tsum_eq.symm.trans (tsum_congr fun e => ?_)
    exact (((hasDerivAt_neg' z).mul_const (ℓ e : ℂ)).cexp.const_mul _).deriv.trans (by ring)

theorem causal (h : AbsSumLEExp ℓ c M σ) (hg : HalfLineExponentialBound r M' σ g) : HalfLineExponentialBound r (M + M') σ (shiftSum ℓ c g) := by
  have le (t e) : ‖c e * g (t - ℓ e)‖ ≤ ‖c e‖ * exp (-σ * ℓ e) * exp (M' + σ * t) := by
    grw [norm_mul, hg.3, mul_assoc, ← exp_add]; gcongr _ * exp ?_; linarith
  have := hg.1
  refine ⟨continuous_iff_continuousAt.2 fun t => tendsto_tsum_of_dominated_convergence
    (h.2.mul_right (exp (M' + (σ * t + 1)))) (fun e => Continuous.tendsto (f := fun t => c e * g (t - ℓ e)) (by fun_prop) t) ?_,
    fun t ht => (tsum_congr fun e => by rw [hg.2 _ (by linarith [h.1 e]), mul_zero]).trans tsum_zero, fun t => ?_⟩
  · filter_upwards [(tendsto_id.const_mul σ).eventually_le_const (lt_add_one (σ * t))] with s hs e
    exact (le s e).trans (by gcongr; exact hs)
  · refine (tsum_of_norm_bounded (h.2.hasSum.mul_right _) (le t)).trans ?_
    grw [h.3, ← exp_add, ← add_assoc]

theorem laplace_eq [Countable ι] (h : AbsSumLEExp ℓ c M σ) (hg : HalfLineExponentialBound r M' σ' g) (hz : σ ≤ z.re) (hz' : σ' < z.re) :
    laplace (shiftSum ℓ c g) z = dirichlet ℓ c z * laplace g z := by
  let F (t : ℝ) := Complex.exp (-z * t) * g t
  have k := integral_tsum_of_summable_integral_norm (F := fun e t => c e * Complex.exp (-z * ℓ e) * F (t - ℓ e))
    (fun e => ((hg.integrable hz').comp_sub_right (ℓ e)).const_mul _) (by
      simp only [norm_mul _ (F _), integral_const_mul, integral_sub_right_eq_self (‖F ·‖)]
      exact (h.2.of_nonneg_of_le (fun _ => norm_nonneg _) (h.norm_term_le hz)).mul_right _)
  simp only [integral_const_mul, integral_sub_right_eq_self F, tsum_mul_right] at k
  refine .trans (integral_congr_ae (.of_forall fun t => tsum_mul_left.symm.trans (tsum_congr fun e => ?_))) k.symm
  simp only [F]
  rw [mul_assoc (c e), ← mul_assoc _ (Complex.exp _) (g _), ← Complex.exp_add]; push_cast; ring_nf

end AbsSumLEExp

end FontaineMazurTheory.Automorphy.Poles
