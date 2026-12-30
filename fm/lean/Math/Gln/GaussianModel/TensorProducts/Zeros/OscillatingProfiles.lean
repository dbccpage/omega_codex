import Gln.GaussianModel.TensorProducts.Zeros.VonKoch

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Topology Real Finset MeasureTheory Polynomial
open GaussianFoundations.HeckeCharacters₂ (primed)
open scoped ContDiff ArithmeticFunction.vonMangoldt

variable {a b : ℕ → ℂ} {K : ℝ → ℂ} {A B M r t : ℝ}

def halved (b : ℕ → ℂ) (K : ℝ → ℂ) (t : ℝ) : ℂ := ∑' m : ℕ, b m * ((√m)⁻¹ : ℝ) * K (t - log m)

theorem inv_sqrt_eq {m : ℕ} (h : m ≠ 0) : (√m)⁻¹ = exp (-log m / 2) := by rw [neg_div, exp_neg, exp_half, exp_log (by positivity)]

theorem smoothed_eq_halved : smoothed a (fun u => exp (u / 2) * K u) t = exp (-t / 2) * halved (primed a) K t := by
  rw [smoothed, halved, ← tsum_mul_left, ← tsum_mul_left]
  congr with m
  obtain rfl | h := eq_or_ne m 0; · simp [primed]
  have : (exp (-t) * exp ((t - log m) / 2) : ℂ) = exp (-t / 2) * ((√m)⁻¹ : ℝ) := by
    simp only [inv_sqrt_eq h, ← Complex.ofReal_mul, ← exp_add]; ring_nf
  linear_combination primed a m * K (t - log m) * this

theorem exists_halved_sub (r B : ℝ) : ∃ C, ∀ {a b : ℕ → ℂ} {K : ℝ → ℂ} {M t : ℝ}, 0 ≤ M → (∀ u, ‖K u‖ ≤ B) → (∀ u, K u ≠ 0 → |u| ≤ r) → (∀ m, ‖b m‖ ≤ M * Λ m) →
    (∀ p : ℕ, p.Prime → exp (t - r) ≤ p → b p = a p * log p) → ‖halved b K t - halved (primed a) K t‖ ≤ C * M := by
  obtain ⟨C, c⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C * B * exp r, fun {a b K M t} pos l s le eq => ?_⟩
  have := (norm_nonneg _).trans (l 0)
  have z (b) := (hasSum_cut (g := K) (α := -r) b (fun u h => by_contra fun n => (abs_le.1 (s u n)).1.not_gt h) t).tsum_eq
  rw [halved, halved, z, z, ← sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun m => M * exp ((r - t) / 2) * B * if ¬m.Prime then Λ m else 0) _ fun m _ => ?_).trans ?_
  · have := ArithmeticFunction.vonMangoldt_nonneg (n := m)
    by_cases n : K (t - log m) = 0
    · simp only [n, mul_zero, sub_self, norm_zero]; positivity
    have s := abs_le.1 (s _ n)
    obtain rfl | h := eq_or_ne m 0; · simp [primed]
    by_cases p : m.Prime
    · simp [primed, p, eq m p ((le_log_iff_exp_le (by positivity)).1 (by linarith)), mul_comm]
    simp only [primed, p, ite_false, zero_mul, sub_zero, norm_mul, inv_sqrt_eq h, Complex.norm_real, norm_eq_abs, abs_exp, not_false_iff, ite_true]
    grw [le, l, show -log m ≤ r - t by linarith]; apply le_of_eq; ring
  rw [← mul_sum, show Iic ⌊exp (t - -r)⌋₊ = insert 0 (Ioc 0 ⌊exp (t - -r)⌋₊) by ext; simp, sum_insert_zero (by simp), ← sum_filter,
    ← Chebyshev.psi_sub_theta_eq_sum_not_prime]
  grw [c, ← exp_half, show exp r = exp ((r - t) / 2) * exp ((t - -r) / 2) by rw [← exp_add]; ring_nf]; apply le_of_eq; ring

theorem exists_waves : ∃ (θ : Fin 4 → ℝ) (c : Fin 4 → ℂ), ∀ y σ, exponentialCharacter₂ y σ = ∑ i, c i * oscillatingProfile y (θ i) σ :=
  ⟨![0, π, -(π / 2), π / 2], ![2, -2, 2 * .I, -2 * .I], fun y σ => by
    rw [exponentialCharacter₂, Complex.exp_ofReal_mul_I]
    simp only [Fin.sum_univ_four, oscillatingProfile, Matrix.cons_val, add_zero, cos_add_pi, cos_add_pi_div_two, ← sub_eq_add_neg, cos_sub_pi_div_two]; push_cast; ring⟩

namespace Datum
variable {q : ℕ} (D : Datum q)

def poly (c : ℕ → ℂ) : ℂ[X] := ∑ i ∈ range D.d, monomial i (c i)

theorem isRecurrence (z : q ≠ 0) : IsRecurrence (log q) (D.poly D.dense) ∧ IsRecurrence (log q) (D.poly D.sparse) := by
  simp only [IsRecurrence, poly, eval_finsetSum, eval_monomial, ← inv_sqrt_eq z]
  rw [exp_half, exp_log (by positivity)]; exact ⟨D.dense_roots, D.sparse_roots⟩

def both (F : ℝ → ℂ) : ℝ → ℂ := op (log q) (D.poly D.dense) (op (-log q) (D.poly D.sparse) F)

def gap (x : Fin D.d × Fin D.d) : ℝ := x.1 * log q - x.2 * log q

def weight (x : Fin D.d × Fin D.d) : ℂ := D.dense x.1 * D.sparse x.2 * exp (D.gap x / 2)

theorem both_apply (F t) : D.both F t = ∑ x, D.weight x * F (t + D.gap x) := by
  have (ℓ : ℝ) (c) (F : ℝ → ℂ) (t : ℝ) : op ℓ (D.poly c) F t = ∑ i : Fin D.d, c i * (exp (i * ℓ / 2) * F (t + i * ℓ)) := by
    simp only [op, poly, map_sum, aeval_monomial, _root_.smul_pow, shift_pow, sum_range, mul_div_assoc, exp_nat_mul]
    simp [mul_left_comm]
  simp only [both, this, mul_sum, Fintype.sum_prod_type, weight, gap, sub_eq_add_neg, add_div, exp_add, mul_neg, add_assoc]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by push_cast; ring

def kernel (u : ℝ) : ℂ := exp (u / 2) * (∫ σ, D.χ σ * D.χ (σ + u) : ℝ)

theorem exists_radius : ∃ r, ∀ u σ, r < |u| → D.χ σ * D.χ (σ + u) = 0 := by
  obtain ⟨r, -, h⟩ := D.compact.exists_pos_le_norm
  exact ⟨2 * r, fun u σ l => mul_eq_zero.2 (.imp (h _) (h _) (by simp only [norm_eq_abs]; grind))⟩

theorem kernel_smooth : ContDiff ℝ ∞ D.kernel := by
  have := D.compact.contDiff_convolution_right (n := ⊤) (μ := volume) (.mul ℝ ℝ) (D.smooth.continuous.comp continuous_neg).locallyIntegrable D.smooth
  refine (Complex.ofRealCLM.contDiff.comp (f := fun u => exp (u / 2)) (by fun_prop)).mul (Complex.ofRealCLM.contDiff.comp ?_)
  convert this with u
  rw [← integral_neg_eq_self]; simp [convolution_def, neg_add_eq_sub]

theorem kernel_compact : HasCompactSupport D.kernel := let ⟨r, h⟩ := D.exists_radius
  .intro (isCompact_closedBall 0 r) fun u o => by simp only [kernel, h u _ (by simpa using o)]; simp

theorem kernel_zero : D.kernel 0 ≠ 0 := by
  obtain ⟨σ, h⟩ := Function.ne_iff.1 D.ne_zero
  simpa only [kernel, zero_div, exp_zero, Complex.ofReal_one, one_mul, Complex.ofReal_ne_zero, add_zero] using
    (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (f := fun σ => D.χ σ * D.χ σ) (μ := volume) (D.smooth.continuous.mul D.smooth.continuous) D.compact.mul_left
      (fun _ => mul_self_nonneg _) (mul_ne_zero h h)).ne'

theorem exists_bound : ∃ C, ∀ᶠ t in atTop, ∀ a M y, (∀ θ ∈ Set.range exists_waves.choose, ∀ θ' ∈ Set.range exists_waves.choose, D.Small a M t y θ θ') →
    ‖D.both (smoothed a fun u => D.kernel u * exponentialCharacter₂ y u) t‖ ≤ C * M * exp (-t / 2) := by
  obtain ⟨c, e⟩ := exists_waves.choose_spec
  generalize exists_waves.choose = θ at *
  obtain ⟨r, rad⟩ := D.exists_radius
  have cont := D.smooth.continuous
  obtain ⟨B, le⟩ := D.compact.exists_bound_of_continuous cont
  obtain ⟨C, sub⟩ := exists_halved_sub r (∫ σ, ‖D.χ σ‖ * B)
  refine ⟨∑ i : Fin 4 × Fin 4, ‖star (c i.1) * c i.2‖ * (1 + ∑ x : Fin D.d × Fin D.d, ‖D.dense x.1 * D.sparse x.2‖ * C), ?_⟩
  filter_upwards [eventually_all.2 fun x => eventually_ge_atTop (2 * (r - D.gap x))] with t late a M y h
  let K (i : Fin 4 × Fin 4) (u) : ℂ := (∫ σ, D.χ σ * D.χ (σ + u) * (oscillatingProfile y (θ i.1) σ * oscillatingProfile y (θ i.2) (σ + u)) : ℝ)
  have zero (i u) (l : r < |u|) : K i u = 0 := by simp only [K, rad u _ l]; simp
  have split (u) : (∫ σ, D.χ σ * D.χ (σ + u) : ℝ) * exponentialCharacter₂ y u = ∑ i : Fin 4 × Fin 4, star (c i.1) * c i.2 * K i u := by
    simp only [K, ← integral_complex_ofReal, ← integral_const_mul, ← integral_mul_const]
    rw [← integral_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (D.compact.mono fun σ n z => n (by simp [z]))]
    congr with σ
    rw [show exponentialCharacter₂ y u = star (exponentialCharacter₂ y σ) * exponentialCharacter₂ y (σ + u) by simp [tone_add_right, ← mul_assoc, Complex.conj_mul'], e, e, star_sum, sum_mul_sum, ← Fintype.sum_prod_type', mul_sum]
    exact sum_congr rfl fun _ _ => by simp; ring
  have val (t) : smoothed a (fun u => D.kernel u * exponentialCharacter₂ y u) t = exp (-t / 2) * ∑ i : Fin 4 × Fin 4, star (c i.1) * c i.2 * halved (primed a) (K i) t := by
    simp only [kernel, mul_assoc (exp _ : ℂ), smoothed_eq_halved, split]
    refine congrArg _ (HasSum.tsum_eq ((hasSum_sum fun i _ => (hasSum_cut (α := -r) _ (fun u l => zero i u (by grind)) t).summable.hasSum.mul_left _).congr_fun fun m => ?_))
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have : D.both (smoothed a fun u => D.kernel u * exponentialCharacter₂ y u) t =
      (∑ i : Fin 4 × Fin 4, star (c i.1) * c i.2 * ∑ x, D.dense x.1 * D.sparse x.2 * halved (primed a) (K i) (t + D.gap x)) * exp (-t / 2) := by
    simp only [both_apply, val, mul_sum, sum_mul]
    refine sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun x _ => ?_)
    rw [weight, show -t / 2 = D.gap x / 2 + -(t + D.gap x) / 2 by ring, exp_add]; push_cast; ring
  rw [this, norm_mul, Complex.norm_real, norm_eq_abs, abs_exp, sum_mul]
  gcongr
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_mul, mul_assoc, one_add_mul, sum_mul]
  gcongr
  obtain ⟨b, l, eq, h⟩ := h _ ⟨i.1, rfl⟩ _ ⟨i.2, rfl⟩
  refine (norm_le_insert ..).trans (add_le_add h ?_)
  simp only [sum_range, ← Fintype.sum_prod_type', ← sum_sub_distrib, ← mul_sub]
  refine norm_sum_le_of_le _ fun x _ => ?_
  rw [norm_mul, mul_assoc]
  gcongr
  have one (θ σ) : ‖oscillatingProfile y θ σ‖ ≤ 1 := abs_le.2 ⟨by linarith [(wave_mem_Icc y θ σ).1], (wave_mem_Icc ..).2⟩
  convert sub (K := K i) (t := t + D.gap x) ((norm_nonneg _).trans h) (fun u => ?_) (fun u n => not_lt.1 (mt (zero i u) n)) l
    fun p pr l => eq p pr (.trans (exp_le_exp.2 (by linarith [late x])) l)
  · refine tsum_congr fun m => ?_
    rw [Complex.ofReal_mul, ← mul_assoc, ← integral_add_right_eq_self _ (t + x.1 * log q)]
    congr 3 with σ
    simp only [Pi.mul_apply, gap]; ring_nf
  refine (Complex.norm_real _).trans_le (norm_integral_le_of_norm_le ((cont.integrable_of_hasCompactSupport D.compact).norm.mul_const B) (.of_forall fun σ => ?_))
  simp only [norm_mul]
  grw [one, one, mul_one, mul_one, le (σ + u)]

end Datum
end GaussianTensorProducts.Zeros
