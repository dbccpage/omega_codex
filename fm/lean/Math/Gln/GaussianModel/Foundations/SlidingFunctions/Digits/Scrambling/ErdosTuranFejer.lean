import Mathlib

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BesselInequality
open MeasureTheory Metric Real
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] {H : ℕ} {η r w : ℝ}

def wave (t : UnitAddCircle) : ℂ := t.toCircle

@[fun_prop] theorem continuous_wave : Continuous wave := continuous_subtype_val.comp AddCircle.continuous_toCircle
@[simp] theorem norm_wave (t) : ‖wave t‖ = 1 := Circle.norm_coe _
@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]
theorem wave_add (s t) : wave (s + t) = wave s * wave t := by simp [wave, AddCircle.toCircle_add]

theorem wave_sub (s t) : wave (s - t) = wave s * starRingEnd ℂ (wave t) := by
  simp [sub_eq_add_neg, wave, AddCircle.toCircle_add, AddCircle.toCircle_neg, ← Circle.coe_inv_eq_conj]

theorem wave_sum (t : ι → UnitAddCircle) : wave (∑ i, t i) = ∏ i, wave (t i) := by
  induction (Finset.univ : Finset ι) using Finset.cons_induction <;> simp [wave_add, *]

theorem norm_le_wave (t : UnitAddCircle) : 2 * ‖t‖ ≤ ‖wave t - 1‖ := by
  obtain ⟨t, rfl, b⟩ : ∃ d : ℝ, t = d ∧ |d| ≤ 1 / 2 := by
    obtain ⟨d, e⟩ := QuotientAddGroup.mk_surjective t
    exact ⟨d - round d, by simp [e, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := round d)).2 (by simp)], abs_sub_round d⟩
  have e : wave t = Complex.exp (.I * (2 * (π * t) : ℝ)) := by simp [wave, AddCircle.toCircle_apply_mk]; ring_nf
  have s := mul_abs_le_abs_sin (x := π * t) (by grw [abs_mul, abs_of_pos pi_pos, b]; linarith)
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero]
  grw [QuotientAddGroup.norm_mk_le_norm]
  simp [abs_of_pos pi_pos, ← mul_assoc] at s ⊢; linarith [abs_nonneg t]

def dirichlet (H : ℕ) (t : UnitAddCircle) : ℂ := ∑ h : Fin H, wave (h.1 • t)

@[fun_prop] theorem continuous_dirichlet : Continuous (dirichlet H) := by unfold dirichlet; fun_prop

theorem norm_dirichlet (H t) : ‖dirichlet H t‖ ≤ H := (norm_sum_le ..).trans (by simp)

theorem norm_dirichlet_mul (H t) : ‖dirichlet H t‖ * ‖t‖ ≤ 1 := by
  have e : dirichlet H t * (wave t - 1) = wave t ^ H - 1 := by
    rw [← geom_sum_mul, Finset.sum_range]; simp [dirichlet, wave, AddCircle.toCircle_nsmul]
  have : ‖dirichlet H t‖ * (2 * ‖t‖) ≤ 1 + 1 := by grw [norm_le_wave, ← norm_mul, e, norm_sub_le]; simp
  linarith

theorem sq_sum {φ : ι → Ω → UnitAddCircle} (m : ∀ a, Measurable (φ a)) (p : 0 ≤ η) (h : Pairwise fun a b => ‖∫ x, wave (φ a x - φ b x) ∂μ‖ ≤ η) :
    |∫ x, ‖∑ a, wave (φ a x)‖ ^ 2 ∂μ - Fintype.card ι| ≤ Fintype.card ι ^ 2 * η := by
  classical
  have i a b : Integrable (fun x => wave (φ a x - φ b x)) μ := .of_bound (by fun_prop) 1 (by simp)
  have e : ((∫ x, ‖∑ a, wave (φ a x)‖ ^ 2 ∂μ - Fintype.card ι : ℝ) : ℂ) = ∑ a, ∑ b, (∫ x, wave (φ a x - φ b x) ∂μ - if a = b then 1 else 0) := by
    simp only [Finset.sum_sub_distrib, ← integral_finsetSum _ fun b _ => i _ b]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i a b, Complex.ofReal_sub, ← integral_complex_ofReal]
    simp [← Complex.mul_conj', Finset.sum_mul_sum, wave_sub]
  rw [← norm_eq_abs, ← Complex.norm_real, e]
  refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le (n := fun _ => η) _ fun b _ => ?_).trans_eq (by simp; ring)
  by_cases q : a = b; exacts [by simpa [q], by simpa [q] using h q]

theorem integral_fejer (H) : ∫ t, ‖dirichlet H t‖ ^ 2 = H := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have := sq_sum (μ := volume) (φ := fun (h : Fin H) (t : UnitAddCircle) => h.1 • t) (by fun_prop) le_rfl fun a b n => by
    have n : (a - b : ℤ) ≠ 0 := by omega
    have := integral_eq_zero_of_add_right_eq_neg (μ := volume) (fourier_add_half_inv_index n one_pos)
    simpa [wave, -fourier_coe_apply', sub_smul] using this
  simpa [dirichlet, sub_eq_zero] using this

theorem le_integral_fejer (p : 0 < w) {t c : UnitAddCircle} (d : dist t c ≤ r) :
    H - w⁻¹ ^ 2 ≤ ∫ s in closedBall c (r + w), ‖dirichlet H (t - s)‖ ^ 2 := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have e := integral_add_compl (μ := volume) (f := fun s => ‖dirichlet H (t - s)‖ ^ 2) (measurableSet_closedBall (x := c) (ε := r + w))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
  rw [integral_sub_left_eq_self (fun s => ‖dirichlet H s‖ ^ 2) volume, integral_fejer] at e
  have b := norm_setIntegral_le_of_norm_le_const (f := fun s => ‖dirichlet H (t - s)‖ ^ 2) (C := w⁻¹ ^ 2)
    (measure_lt_top volume (closedBall c (r + w))ᶜ) fun s m => by
      have : w ≤ ‖t - s‖ := by simp at m; linarith [dist_triangle_left s c t, dist_eq_norm t s]
      rw [norm_pow, norm_norm]; gcongr
      rw [← one_div, le_div_iff₀ p]; grw [this, norm_dirichlet_mul]
  grw [measureReal_le_one, ← le_norm_self] at b; linarith

theorem cube_le {φ : ι → Ω → UnitAddCircle} (m : ∀ i, Measurable (φ i)) (p : 0 ≤ η) (r0 : 0 ≤ r) (w0 : 0 < w) (l : w⁻¹ ^ 2 ≤ H)
    (small : ∀ h : ι → ℤ, h ≠ 0 → (∀ i, |h i| ≤ H) → ‖∫ x, wave (∑ i, h i • φ i x) ∂μ‖ ≤ η) (c : ι → UnitAddCircle) :
    (H - w⁻¹ ^ 2) ^ Fintype.card ι * μ.real {x | ∀ i, dist (φ i x) (c i) ≤ r} ≤
      (2 * (r + w)) ^ Fintype.card ι * (H ^ Fintype.card ι * (1 + H ^ Fintype.card ι * η)) := by
  classical
  let ν := Measure.pi fun i => volume.restrict (closedBall (c i) (r + w))
  let G x (s : ι → UnitAddCircle) := ∏ i, ‖dirichlet H (φ i x - s i)‖ ^ 2
  have int : Integrable (Function.uncurry G) (μ.prod ν) := .of_bound (Measurable.aestronglyMeasurable (by unfold Function.uncurry G; fun_prop))
    (∏ _ : ι, (H : ℝ) ^ 2) (.of_forall fun x => by simp only [Function.uncurry, G, norm_prod, norm_pow, norm_norm]; gcongr; apply norm_dirichlet)
  have up s : ∫ x, G x s ∂μ ≤ H ^ Fintype.card ι * (1 + H ^ Fintype.card ι * η) := by
    have := le_of_abs_le <| sq_sum (μ := μ) (φ := fun (h : ι → Fin H) x => ∑ i, (h i).1 • (φ i x - s i)) (by fun_prop) p fun a b n => by
      have e x : ∑ i, (a i).1 • (φ i x - s i) - ∑ i, (b i).1 • (φ i x - s i) = ∑ i, (a i - b i : ℤ) • φ i x - ∑ i, (a i - b i : ℤ) • s i := by
        simp [sub_smul, smul_sub]; abel
      simp only [e]
      simpa [wave_sub, integral_mul_const] using small (fun i => a i - b i) (by simpa [funext_iff, sub_eq_zero, Fin.val_inj] using n)
        fun i => abs_le.2 (by omega)
    simp only [G, Finset.prod_pow, ← norm_prod, dirichlet, Fintype.prod_sum, ← wave_sum]
    simp at this; linarith
  calc _ ≤ (H - w⁻¹ ^ 2) ^ Fintype.card ι * μ.real {x | (H - w⁻¹ ^ 2) ^ Fintype.card ι ≤ ∫ s, G x s ∂ν} :=
        mul_le_mul_of_nonneg_left (measureReal_mono fun x h => by
          rw [Set.mem_ofPred_eq, integral_fintype_prod_eq_prod fun i s => ‖dirichlet H (φ i x - s)‖ ^ 2, ← Finset.card_univ, ← Finset.prod_const]
          gcongr with i; exact le_integral_fejer w0 (h i)) (pow_nonneg (sub_nonneg.2 l) _)
    _ ≤ ∫ x, ∫ s, G x s ∂ν ∂μ := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => by dsimp [G]; positivity) int.integral_prod_left _
    _ ≤ ∫ _, (H : ℝ) ^ Fintype.card ι * (1 + H ^ Fintype.card ι * η) ∂ν :=
      (integral_integral_swap int).trans_le (integral_mono int.integral_prod_right (integrable_const _) up)
    _ ≤ _ := by
      rw [integral_const, smul_eq_mul]; gcongr
      simp only [ν, Measure.real, Measure.pi_univ, Measure.restrict_apply_univ, AddCircle.volume_closedBall, Finset.prod_const, ENNReal.toReal_pow]
      rw [ENNReal.toReal_ofReal (by positivity), Finset.card_univ]; gcongr; simp

theorem one_add_pow_le {θ : ℝ} (p : 0 ≤ θ) (l : θ ≤ 1) (k : ℕ) : (1 + θ) ^ k ≤ 1 + (2 ^ k - 1) * θ := by
  induction k with
  | zero => simp
  | succ k ih => grw [pow_succ, ih, pow_succ]; nlinarith [mul_nonneg (sub_nonneg.2 (one_le_pow₀ (n := k) (one_le_two (α := ℝ)))) p]

variable (ι) in
theorem erdos_turan : ∃ A : ℕ, ∀ Q : ℕ, 2 ≤ Q → ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : ι → Ω → UnitAddCircle),
    (∀ i, Measurable (φ i)) → (∀ h : ι → ℤ, h ≠ 0 → (∀ i, |h i| ≤ Q ^ A) → ‖∫ x, wave (∑ i, h i • φ i x) ∂μ‖ ≤ ((Q : ℝ) ^ A)⁻¹) →
      ∀ c : ι → UnitAddCircle, μ.real {x | ∀ i, dist (φ i x) (c i) ≤ (2 * Q : ℝ)⁻¹} ≤ (1 + (Q : ℝ)⁻¹) / Q ^ Fintype.card ι := by
  set d := Fintype.card ι with hd
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * d + 2 := ⟨_, rfl⟩
  refine ⟨5 + a * 3 + (a + (5 + a * 3) * d), fun Q two Ω _ μ _ φ m small c => ?_⟩
  have two' : (2 : ℝ) ≤ Q := mod_cast two
  let θ := ((Q : ℝ) ^ a)⁻¹
  have p : 0 < θ := by positivity
  have o : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  let H := Q ^ (5 + a * 3)
  have H0 : (0 : ℝ) < H := by positivity
  have w : (θ / (2 * Q))⁻¹ ^ 2 ≤ H * θ / 2 := calc
    _ = 2 ^ 3 * Q ^ 2 / θ ^ 2 / 2 := by field_simp
    _ ≤ Q ^ 3 * Q ^ 2 / θ ^ 2 / 2 := by gcongr
    _ = _ := by simp [H, θ, pow_add, pow_mul, field]
  have l : H / (1 + θ) ≤ H - (θ / (2 * Q))⁻¹ ^ 2 := by grw [w, div_le_iff₀ (by positivity)]; nlinarith [mul_pos H0 p]
  have b := cube_le (μ := μ) (H := H) (η := θ / H ^ d) (r := (2 * Q : ℝ)⁻¹) (w := θ / (2 * Q)) m (by positivity) (by positivity) (by positivity)
    (by nlinarith) (fun h n b => (small h n fun i => (b i).trans (by simp only [H]; push_cast; exact pow_le_pow_right₀ (by omega) (by omega))).trans (by
      simp only [H, θ, div_eq_mul_inv, ← mul_inv, Nat.cast_pow, ← pow_mul, ← pow_add]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))) c
  rw [← hd, mul_div_cancel₀ _ (by positivity)] at b
  grw [← l, ← le_div_iff₀' (by positivity)] at b
  refine b.trans (le_trans (b := (1 + θ) ^ (2 * d + 1) / Q ^ d) (le_of_eq ?_) ?_)
  · rw [show 2 * ((2 * Q : ℝ)⁻¹ + θ / (2 * Q)) = (1 + θ) / Q by field_simp, div_pow, div_pow, pow_succ, pow_mul']; field_simp
  · grw [one_add_pow_le p.le o, sub_le_self _ zero_le_one, pow_le_pow_left₀ two_pos.le two']
    apply le_of_eq; simp only [θ, ha]; field_simp; ring

end GaussianFoundations.SlidingFunctions.BesselInequality
