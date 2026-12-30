import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Symmetry
open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

theorem cosh_le {y c s : ℝ} (h : |y| ≤ c * s) (c1 : c ≤ 1) (s0 : 0 ≤ s) : exp y + exp (-y) ≤ 2 + 2 * c ^ 2 * exp (2 * s) := by
  wlog p : 0 ≤ y
  · simpa [add_comm] using this (y := -y) (by simpa) c1 s0 (by linarith)
  rw [abs_of_nonneg p] at h
  calc _ = 2 + (1 - exp (-y)) ^ 2 * exp y := by rw [exp_neg]; field
    _ ≤ 2 + (c * s) ^ 2 * exp s := by gcongr; exacts [by simpa, by linarith [add_one_le_exp (-y)], by nlinarith]
    _ ≤ _ := by rw [two_mul s, exp_add]; linear_combination 2 * c ^ 2 * exp s * (quadratic_le_exp_of_nonneg s0 + s0 + zero_le_one' ℝ)

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (M : MatrixGroup G) (μ : Measure G) {β : ℝ} {ξ : M.E}

def gaussianOrbitIntegral (β : ℝ) (ξ : M.E) : ℝ := ∫ g, exp (-β * ‖ξ - M g‖ ^ 2) ∂μ

theorem peak (m : ξ - 1 ∈ M.normal) (l : 4 * M.κ * ‖ξ - 1‖ ≤ 1) (g) : ‖ξ - 1‖ ^ 2 + ‖M g - 1‖ ^ 2 / 2 ≤ ‖ξ - M g‖ ^ 2 := by
  rw [← sub_sub_sub_cancel_right ξ (M g) 1, norm_sub_sq_real (ξ - 1)]
  linear_combination 2 * (le_abs_self _).trans (M.normal_le m g) + ‖M g - 1‖ ^ 2 / 2 * l

variable [IsTopologicalGroup G] [BorelSpace G]

theorem heat_mul_right_invariant [μ.IsMulRightInvariant] (h) : gaussianOrbitIntegral M μ β (ξ * M h) = gaussianOrbitIntegral M μ β ξ := by
  rw [gaussianOrbitIntegral, ← integral_mul_right_eq_self _ h]; simp [gaussianOrbitIntegral, M.map_mul, ← sub_mul]

variable [CompactSpace G] [IsProbabilityMeasure μ]

theorem gaussianOrbitIntegral_pos : 0 < gaussianOrbitIntegral M μ β ξ := integral_exp_pos (Observable.integrable .of_continuous _)

variable [SecondCountableTopology G]

theorem exists_doubling : ∃ C, ∀ b > 0, ∀ N, (∀ ξ, gaussianOrbitIntegral M μ (4 * b) ξ ≤ N) → gaussianOrbitIntegral M μ b 1 ≤ C * N := by
  have i {b : ℝ} (p : 0 < b) : Integrable fun z : M.E => exp (-b * ‖z‖ ^ 2) :=
    .of_integral_ne_zero (by rw [GaussianFourier.integral_rexp_neg_mul_sq_norm p]; positivity)
  have i₁ := i (b := 5) (by simp); have i₂ := i (b := 2⁻¹) (by simp)
  refine ⟨(∫ z : M.E, exp (-2⁻¹ * ‖z‖ ^ 2)) / ∫ z : M.E, exp (-5 * ‖z‖ ^ 2), fun b p N h => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (integral_exp_pos i₁), gaussianOrbitIntegral, ← integral_mul_const, ← integral_mul_const]
  let F (g : G) (z : M.E) := exp (-2⁻¹ * ‖z‖ ^ 2) * exp (-4 * ‖z - √b • (M g - 1)‖ ^ 2)
  have j : Integrable F.uncurry (μ.prod volume) :=
    (i₂.comp_snd μ).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall (by simp))
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) j.integral_prod_left (j.prod_right_ae.mono fun g k => ?_)).trans
    ((integral_integral_swap j).trans_le (integral_mono j.integral_prod_right (i₂.mul_const _) fun z => ?_))
  · dsimp only; rw [← integral_const_mul, ← integral_add_right_eq_self (fun z => F.uncurry (g, z)) (√b • (M g - 1))]
    refine integral_mono (i₁.const_mul _) (k.comp_add_right _) fun z => ?_
    have := parallelogram_law_with_norm ℝ z (√b • (M g - 1))
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt p.le, norm_sub_rev (M g)] at this
    simp only [F, Function.uncurry, ← exp_add, exp_le_exp, add_sub_cancel_right]; linarith [sq_nonneg ‖z - √b • (M g - 1)‖]
  · simp only [F, integral_const_mul]; gcongr; refine le_trans (le_of_eq ?_) (h (1 + (√b)⁻¹ • z))
    congr 1; ext g
    rw [show z - √b • (M g - 1) = √b • (1 + (√b)⁻¹ • z - M g) by rw [smul_sub _ (_ + _), smul_add, smul_inv_smul₀ (by positivity)]; module,
      norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt p.le]; congr 1; ring

theorem second_difference (p : 0 ≤ β) {n : M.E} (m : ξ - 1 ∈ M.normal) (l : 4 * M.κ * ‖ξ - 1‖ ≤ 1) (m' : n ∈ M.normal) (l' : 16 * M.κ * ‖n‖ ≤ 1) :
    exp (β * ‖n‖ ^ 2 + 2 * β * ⟪n, ξ - 1⟫) * gaussianOrbitIntegral M μ β (ξ + n) + exp (β * ‖n‖ ^ 2 - 2 * β * ⟪n, ξ - 1⟫) * gaussianOrbitIntegral M μ β (ξ - n) ≤
      2 * gaussianOrbitIntegral M μ β ξ + 2 * (16 * M.κ * ‖n‖) ^ 2 * gaussianOrbitIntegral M μ (β / 4) 1 := by
  simp only [gaussianOrbitIntegral, ← integral_const_mul]
  rw [← integral_add, ← integral_add]; refine integral_mono ?_ ?_ fun g => ?_
  any_goals exact Observable.integrable .of_continuous _
  have c := cosh_le (y := 2 * β * ⟪n, M g - 1⟫) (s := β * ‖M g - 1‖ ^ 2 / 8)
    (by rw [abs_mul, abs_of_nonneg (by positivity)]; linear_combination 2 * β * M.normal_le m' g) l' (by positivity)
  replace c := mul_le_mul_of_nonneg_right c (exp_nonneg (-β * ‖ξ - M g‖ ^ 2))
  rw [add_mul, add_mul, mul_assoc _ (exp _)] at c
  simp only [← exp_add] at c ⊢
  refine le_trans (le_of_eq ?_) (c.trans ?_)
  · simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm n ξ,
      real_inner_comm n (M g)]; congr 2 <;> ring
  · gcongr _ + _ * exp ?_; rw [norm_sub_rev 1]; linear_combination β * (peak M m l g + sq_nonneg ‖ξ - 1‖)

variable [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]

theorem eventually_near {δ : ℝ} (p : 0 < δ) : ∀ᶠ β in atTop, ∀ ξ, gaussianOrbitIntegral M μ β 1 ≤ gaussianOrbitIntegral M μ β ξ →
    ∃ η h, η - 1 ∈ M.normal ∧ ‖η - 1‖ ≤ δ ∧ η * M h = ξ := by
  let U := {g | ‖1 - M g‖ ^ 2 < δ ^ 2 / 2}
  have o : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have u : 0 < μ.real U := ENNReal.toReal_pos (o.measure_ne_zero μ ⟨1, by simp [U, p]⟩) (by simp)
  filter_upwards [eventually_ge_atTop 0, (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (r := δ ^ 2 / 2) (by positivity))).eventually_lt_const u]
    with β b (e : exp (-(β * _)) < _) ξ l
  obtain ⟨h, n⟩ := M.exists_nearest ξ
  refine ⟨ξ * M h⁻¹, h, (mul_inv_cancel h ▸ n.mul h⁻¹).mem_normal, ?_, by simp [mul_assoc]⟩
  rw [← M.mul_inv h, ← sub_mul, M.norm_mul_right]; by_contra! k
  have up : gaussianOrbitIntegral M μ β ξ ≤ ∫ _, exp (-(β * δ ^ 2)) ∂μ :=
    integral_mono (Observable.integrable .of_continuous _) (integrable_const _) fun g => by simp only [neg_mul]; gcongr; exact k.le.trans (n g)
  have i : Integrable (fun g => exp (-β * ‖1 - M g‖ ^ 2)) μ := Observable.integrable .of_continuous _
  have down := (setIntegral_ge_of_const_le_real (c := exp (-(β * (δ ^ 2 / 2)))) o.measurableSet (by simp)
    (fun g m => by simp only [neg_mul]; gcongr; exact le_of_lt m) i.integrableOn).trans (setIntegral_le_integral i (.of_forall fun _ => exp_nonneg _))
  refine ((mul_lt_mul_of_pos_left e (exp_pos _)).trans_le (down.trans (l.trans up))).ne ?_
  simp [← exp_add]; ring

theorem eventually_orbit : ∀ᶠ β in atTop, ∃ ξ, (∀ η, gaussianOrbitIntegral M μ β ξ ≤ gaussianOrbitIntegral M μ β η → ∃ h, ξ * M h = η) ∧ ∀ g, ‖ξ - M g‖ ≤ ‖ξ - 1‖ → g = 1 := by
  have k := M.κ_pos
  obtain ⟨C, double⟩ := exists_doubling M μ
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (256 * M.κ ^ 2 * C), eventually_near M μ (δ := 1 / (16 * M.κ)) (by positivity)] with β b big near
  have c : Continuous (gaussianOrbitIntegral M μ β) := by
    unfold gaussianOrbitIntegral; simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) (f := fun ξ g => exp (-β * ‖ξ - M g‖ ^ 2)) (by fun_prop) isCompact_univ
  have one : (1 : M.E) ∈ Metric.closedBall 1 (1 / (16 * M.κ)) ∩ (· - 1) ⁻¹' M.normal := by simp [k.le]
  obtain ⟨ξ, ⟨l, (m : ξ - 1 ∈ M.normal)⟩, top⟩ := ((isCompact_closedBall ..).inter_right
    (M.normal.closed_of_finiteDimensional.preimage (by fun_prop))).exists_isMaxOn ⟨1, one⟩ c.continuousOn
  have max η : gaussianOrbitIntegral M μ β η ≤ gaussianOrbitIntegral M μ β ξ := (le_total ..).elim (·.trans (top one)) fun e => by
    obtain ⟨η, h, m, l, rfl⟩ := near η e; rw [heat_mul_right_invariant]; exact top ⟨mem_closedBall_iff_norm.2 l, m⟩
  rw [mem_closedBall_iff_norm, le_div_iff₀ (by positivity)] at l
  refine ⟨ξ, fun η e => ?_, fun g e => M.injective ?_⟩; swap
  · rw [M.map_one, ← sub_eq_zero, ← norm_eq_zero, ← sq_nonpos_iff]; linarith [peak M m (by linarith) g, pow_le_pow_left₀ (norm_nonneg _) e 2]
  obtain ⟨η, h, m', l', rfl⟩ := near η (le_trans (top one) e)
  rw [heat_mul_right_invariant] at e; rw [le_div_iff₀ (by positivity)] at l'
  obtain ⟨x, n, rfl, rfl⟩ : ∃ x n, x + n = ξ ∧ x - n = η := ⟨(2⁻¹ : ℝ) • (ξ + η), (2⁻¹ : ℝ) • (ξ - η), by module, by module⟩
  have half (s : ℝ) (z) (a : |s| = 1) (e : (2⁻¹ : ℝ) • (x + n - 1 + s • (x - n - 1)) = z) : z ∈ M.normal ∧ 16 * M.κ * ‖z‖ ≤ 1 := by
    refine e ▸ ⟨M.normal.smul_mem _ (add_mem m (M.normal.smul_mem _ m')), ?_⟩
    have := norm_add_le (x + n - 1) (s • (x - n - 1)); rw [norm_smul, norm_eq_abs, a] at this
    rw [norm_smul_of_nonneg (by simp)]; linear_combination 8 * M.κ * this + (l + l') / 2
  have hx := half 1 (x - 1) (by simp) (by module); have hn := half (-1) n (by simp) (by module)
  have s := second_difference M μ b.le hx.1 (by linarith) hn.1 hn.2
  have d := double (β / 4) (by positivity) _ (by rwa [mul_div_cancel₀ _ four_ne_zero])
  rw [(max (x - n)).antisymm e] at s
  have p : 0 < gaussianOrbitIntegral M μ β (x + n) := gaussianOrbitIntegral_pos M μ
  suffices n = 0 from ⟨h, by simp [this]⟩
  by_contra z; refine lt_irrefl (0 : ℝ) ?_
  linear_combination s + 2 * max x + 2 * (16 * M.κ * ‖n‖) ^ 2 * d + 2 * ‖n‖ ^ 2 * gaussianOrbitIntegral M μ β (x + n) * big +
    gaussianOrbitIntegral M μ β (x + n) * (add_one_le_exp (β * ‖n‖ ^ 2 + 2 * β * ⟪n, x - 1⟫) + add_one_le_exp (β * ‖n‖ ^ 2 - 2 * β * ⟪n, x - 1⟫))

end GaussianFoundations.Nullstellensatz.Symmetry
