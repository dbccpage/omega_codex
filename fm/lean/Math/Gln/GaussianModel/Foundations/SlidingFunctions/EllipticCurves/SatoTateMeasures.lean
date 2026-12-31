import Gln.GaussianModel.Foundations.Statement.EllipticCurves

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Real MeasureTheory Filter Topology EllipticCurves Set

def character (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ .range (n + 1), cos ((n - 2 * j) * θ)

@[fun_prop] theorem continuous_character (n) : Continuous (character n) := by unfold character; fun_prop

@[simp] theorem character_zero (θ) : character 0 θ = 1 := by simp [character]

@[simp] theorem character_one (θ) : character 1 θ = 2 * cos θ := by norm_num [character, Finset.sum_range_succ]; ring

theorem character_add_two (n : ℕ) (θ) : character (n + 2) θ = character n θ + 2 * cos ((n + 2) * θ) := by
  rw [character, Finset.sum_range_succ, Finset.sum_range_succ', add_assoc, two_mul (cos _)]
  refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => congrArg _ (by push_cast; ring)) (congrArg₂ _ (by simp) ?_)
  rw [← cos_neg]; push_cast; ring_nf

theorem sin_mul_character (n : ℕ) (θ) : sin θ * character n θ = sin ((n + 1) * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [sin_two_mul]; ring
  | more n h _ =>
    rw [character_add_two, mul_add, h, show (n + 1) * θ = (n + 2) * θ - θ by ring, add_one_mul, sin_add, sin_sub]; push_cast; ring

theorem integral_uniform (f : ℝ → ℝ) : ∫ θ, f θ ∂uniform = π⁻¹ * ∫ θ in 0..π, f θ := by
  rw [uniform, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le pi_nonneg]; rfl

theorem integral_semicircle (f : ℝ → ℝ) : ∫ θ, f θ ∂semicircle = ∫ θ, 2 * sin θ ^ 2 * f θ ∂uniform := by
  rw [semicircle, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [sq_nonneg]

theorem integral_cos_uniform (n : ℕ) : ∫ θ, cos (n * θ) ∂uniform = if n = 0 then 1 else 0 := by
  rw [integral_uniform]; split_ifs with h <;> simp [h]

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem integrable [IsFiniteMeasure μ] (h : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π) (c : Continuous f) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem h]; exact c.integrableOn_Icc

theorem isProbability (h : ∫ _, (1 : ℝ) ∂μ = 1) : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by simpa using h)

instance : IsProbabilityMeasure uniform := isProbability (by simpa using integral_cos_uniform 0)

theorem ae_uniform : ∀ᵐ θ ∂uniform, θ ∈ Icc 0 π := Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

structure HasMoments (μ : Measure ℝ) (d : ℕ) : Prop where
  ae : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π
  integral (n) : ∫ θ, character n θ ∂μ = if d ∣ n then 1 else 0

theorem HasMoments.isProbability {d} (h : HasMoments μ d) : IsProbabilityMeasure μ := Elliptic.isProbability (by simpa using h.integral 0)

theorem moments_uniform : HasMoments uniform 2 := by
  refine ⟨ae_uniform, fun n => ?_⟩
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [integral_uniform]
  | more n h _ =>
    simp only [character_add_two]
    rw [integral_add (integrable ae_uniform (by fun_prop)) (integrable ae_uniform (by fun_prop)), h, integral_const_mul]
    simpa using integral_cos_uniform (n + 2)

theorem moments_semicircle : HasMoments semicircle 0 := by
  refine ⟨(withDensity_absolutelyContinuous ..).ae_le ae_uniform, fun n => ?_⟩
  have e (θ) : 2 * sin θ ^ 2 * character n θ = cos (n * θ) - cos ((n + 2 : ℕ) * θ) := by
    rw [show n * θ = (n + 1) * θ - θ by ring, show (n + 2 : ℕ) * θ = (n + 1) * θ + θ by push_cast; ring, cos_add, cos_sub, ← sin_mul_character]; ring
  simp only [integral_semicircle, e]
  rw [integral_sub (integrable ae_uniform (by fun_prop)) (integrable ae_uniform (by fun_prop)), integral_cos_uniform, integral_cos_uniform]
  simp

theorem moments_mixed : HasMoments mixed 4 := by
  have ae : ∀ᵐ θ ∂Measure.dirac (π / 2), θ ∈ Icc 0 π := by rw [ae_dirac_eq]; constructor <;> linarith [pi_pos]
  refine ⟨Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨ae_uniform, ae⟩) _, fun n => ?_⟩
  have e : sin ((n + 1) * (π / 2)) = 2 * (if 4 ∣ n then 1 else 0) - if 2 ∣ n then 1 else 0 := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num
    | one => norm_num [mul_div_cancel₀]
    | more n h _ =>
      rw [show ((n + 2 : ℕ) + 1) * (π / 2) = (n + 1) * (π / 2) + π by push_cast; ring, sin_add_pi, h]
      split_ifs <;> first | omega | norm_num
  rw [← sin_mul_character, sin_pi_div_two, one_mul] at e
  rw [mixed, integral_smul_measure, integral_add_measure (integrable ae_uniform (by fun_prop)) (integrable ae (by fun_prop)),
    moments_uniform.integral, integral_dirac, e]
  simp

theorem semicircle_Icc {a b : ℝ} (ha : 0 ≤ a) (l : a ≤ b) (hb : b ≤ π) :
    semicircle (frontier (Icc a b)) = 0 ∧ semicircle.real (Icc a b) = 2 / π * ∫ θ in a..b, sin θ ^ 2 := by
  constructor
  · refine withDensity_absolutelyContinuous _ _ ?_
    rw [frontier_Icc l, uniform, Measure.smul_apply, (toFinite _).measure_zero, smul_zero]
  have e (θ) : 2 * sin θ ^ 2 * indicator (Icc a b) 1 θ = indicator (Icc a b) (fun θ => 2 * sin θ ^ 2) θ := by simp [indicator]
  rw [← integral_indicator_one measurableSet_Icc, integral_semicircle, integral_uniform]
  simp only [e, intervalIntegral.integral_of_le pi_nonneg, intervalIntegral.integral_of_le l, ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.2 (Icc_subset_Icc ha hb), integral_const_mul]; ring

variable {ι : Type*} {T : ℕ → Finset ι} {θ : ι → ℝ} [IsProbabilityMeasure μ]

theorem weyl (ae : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π) (mem : ∀ i, θ i ∈ Icc 0 π)
    (h : ∀ n, Tendsto (fun x => (∑ i ∈ T x, character n (θ i)) / (T x).card) atTop (𝓝 (∫ θ, character n θ ∂μ))) (c : Continuous f) :
    Tendsto (fun x => (∑ i ∈ T x, f (θ i)) / (T x).card) atTop (𝓝 (∫ θ, f θ ∂μ)) := by
  let V : Submodule ℝ (ℝ → ℝ) := ⟨⟨⟨{f | Continuous f ∧ Tendsto (fun x => (∑ i ∈ T x, f (θ i)) / (T x).card) atTop (𝓝 (∫ θ, f θ ∂μ))},
    fun a b => ⟨a.1.add b.1, by simpa [integral_add (integrable ae a.1) (integrable ae b.1), Finset.sum_add_distrib, add_div] using a.2.add b.2⟩⟩,
    continuous_const, by simp⟩, fun c f a => ⟨a.1.const_smul c, by simpa [integral_const_mul, ← Finset.mul_sum, mul_div_assoc] using a.2.const_mul c⟩⟩
  have comb {f g : ℝ → ℝ} (a b : ℝ) (hf : f ∈ V) (hg : g ∈ V) {u : ℝ → ℝ} (e : ∀ t, u t = a * f t + b * g t) : u ∈ V :=
    funext e ▸ V.add_mem (V.smul_mem a hf) (V.smul_mem b hg)
  have char (n) : character n ∈ V := ⟨by fun_prop, h n⟩
  have wave : ∀ n : ℕ, (fun t => cos (n * t)) ∈ V
    | 0 => comb 1 0 (char 0) (char 0) (by simp)
    | 1 => comb 2⁻¹ 0 (char 1) (char 1) (by simp)
    | n + 2 => comb 2⁻¹ (-2⁻¹) (char (n + 2)) (char n) fun t => by rw [character_add_two]; push_cast; ring
  have pow (j : ℕ) (n : ℤ) : (fun t => cos t ^ j * cos (n * t)) ∈ V := by
    induction j generalizing n with
    | zero => obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa using wave n
    | succ j ih => exact comb 2⁻¹ 2⁻¹ (ih (n + 1)) (ih (n - 1)) fun t => by simp [add_mul, sub_mul, cos_add, cos_sub]; ring
  have poly (p : Polynomial ℝ) : (fun t => p.eval (cos t)) ∈ V := by
    induction p using Polynomial.induction_on' with
    | add p q a b => exact comb 1 1 a b (by simp)
    | monomial j a => exact comb a 0 (pow j 0) (pow j 0) (by simp)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ (c.comp continuous_arccos).continuousOn (ε / 3) (by positivity)
  have near (t) (m : t ∈ Icc 0 π) : ‖p.eval (cos t) - f t‖ ≤ ε / 3 := by simpa [arccos_cos m.1 m.2] using (hp _ (cos_mem_Icc t)).le
  filter_upwards [Metric.tendsto_nhds.1 (poly p).2 (ε / 3) (by positivity)] with x a
  have b := norm_integral_le_of_norm_le_const (ae.mono near)
  rw [integral_sub (integrable ae (poly p).1) (integrable ae c), probReal_univ] at b
  have c : ‖(∑ i ∈ T x, (p.eval (cos (θ i)) - f (θ i))) / (T x).card‖ ≤ ε / 3 := by
    rw [norm_div]
    exact div_le_of_le_mul₀ (by simp) (by positivity) ((norm_sum_le_of_le _ fun i _ => near _ (mem i)).trans (by simp [mul_comm]))
  rw [Finset.sum_sub_distrib, sub_div] at c
  simp only [dist_eq, norm_eq_abs, abs_le, abs_lt] at a b c ⊢
  constructor <;> linarith

theorem portmanteau (mono : Monotone T) (h : ∀ f : ℝ → ℝ, Continuous f → Tendsto (fun x => (∑ i ∈ T x, f (θ i)) / (T x).card) atTop (𝓝 (∫ θ, f θ ∂μ)))
    {s : Set ℝ} (null : μ (frontier s) = 0) : Tendsto (fun x => ({i | i ∈ T x ∧ θ i ∈ s}.ncard / (T x).card : ℝ)) atTop (𝓝 (μ.real s)) := by
  classical
  obtain ⟨N, hN⟩ := ((h 1 continuous_const).eventually_ne (b₂ := 0) (by simp)).exists
  have ne (x) : T (x + N) ≠ ∅ := fun e => hN (by simp [Finset.subset_empty.1 (e ▸ mono (Nat.le_add_left N x))])
  let ν (x : ℕ) : ProbabilityMeasure ℝ := ⟨((T (x + N)).card : ENNReal)⁻¹ • ∑ i ∈ T (x + N), .dirac (θ i), ⟨by simp [ENNReal.inv_mul_cancel, ne]⟩⟩
  have : Tendsto ν atTop (𝓝 ⟨μ, ‹_›⟩) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f =>
    ((h f f.continuous).comp (tendsto_add_atTop_nat N)).congr fun x => by
      refine .trans ?_ (integral_smul_measure ..).symm
      simp [integral_finsetSum_measure fun i _ => f.integrable (.dirac (θ i)), div_eq_inv_mul]
  refine (tendsto_add_atTop_iff_nat N).1 (((ENNReal.tendsto_toReal (measure_ne_top μ s)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' this null)).congr fun x => ?_)
  rw [← Finset.coe_filter, ncard_coe_finset]
  change ENNReal.toReal (_ * _) = _
  simp [indicator, div_eq_inv_mul]

end GaussianFoundations.SlidingFunctions.Elliptic
