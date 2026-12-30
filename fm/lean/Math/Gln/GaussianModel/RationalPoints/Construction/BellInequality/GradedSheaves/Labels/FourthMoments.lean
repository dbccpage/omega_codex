import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology MeasureTheory BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {C A : ℝ} {f : E → ℝ} {μ : ProbabilityMeasure E}

def fourth (C : ℝ) : Set (ProbabilityMeasure E) := {μ | Integrable (‖·‖ ^ 4) (μ : Measure E) ∧ ∫ x, ‖x‖ ^ 4 ∂(μ : Measure E) ≤ C}

variable [BorelSpace E]

theorem continuous_integral_of_abs_le (c : Continuous f) (b : ∀ x, |f x| ≤ A) : Continuous fun μ : ProbabilityMeasure E => ∫ x, f x ∂μ :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction (ofNormedAddCommGroup f c A b)

theorem isClosed_fourth : IsClosed (fourth (E := E) C) := by
  have b (n : ℕ) (x : E) : |min (‖x‖ ^ 4) n| ≤ n := (abs_of_nonneg (by positivity)).trans_le (min_le_right ..)
  have c (n : ℕ) : Continuous fun x : E => min (‖x‖ ^ 4) n := by fun_prop
  convert isClosed_iInter fun n => isClosed_le (continuous_integral_of_abs_le (c n) (b n)) (continuous_const (y := C))
  ext μ
  have i (n : ℕ) : Integrable (fun x : E => min (‖x‖ ^ 4) n) μ := .of_bound (c n).aestronglyMeasurable n (.of_forall (b n))
  have t (x : E) : Tendsto (fun n : ℕ => min (‖x‖ ^ 4) n) atTop (𝓝 (‖x‖ ^ 4)) :=
    tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).mono fun _ h => (min_eq_left h).symm)
  have m (x : E) : Monotone fun n : ℕ => min (‖x‖ ^ 4) n := monotone_const.min Nat.mono_cast
  rw [Set.mem_iInter]
  refine ⟨fun h n => (integral_mono (i n) h.1 fun _ => min_le_left ..).trans h.2, fun h => ?_⟩
  have j : Integrable (‖·‖ ^ 4) (μ : Measure E) := by
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => by positivity)).2 ?_⟩
    refine (le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun n => (c n).aemeasurable.ennreal_ofReal)
      (.of_forall fun x => ENNReal.ofReal_mono.comp (m x)) (.of_forall fun x => ENNReal.tendsto_ofReal (t x))) fun n => ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
    exact (ofReal_integral_eq_lintegral_ofReal (i n) (.of_forall fun _ => by positivity)).ge.trans (ENNReal.ofReal_mono (h n))
  exact ⟨j, le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone i j (.of_forall m) (.of_forall t)) h⟩

theorem isCompact_fourth [ProperSpace E] : IsCompact (fourth (E := E) C) := by
  rw [← isClosed_fourth.closure_eq]
  refine isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_of_tendsto_measure_norm_gt ?_)
  have t : Tendsto (fun r : ℝ => ENNReal.ofReal (C / r ^ 4)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_pow_atTop four_ne_zero).const_div_atTop C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (by simp) ((eventually_gt_atTop 0).mono fun r p => iSup₂_le ?_)
  rintro _ ⟨μ, h, rfl⟩
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_mono ((le_div_iff₀' (by positivity)).2 (le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => by positivity) h.1 (r ^ 4)).trans h.2)))
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun x (l : r < _) => pow_le_pow_left₀ p.le l.le 4) (by positivity)

variable (c : Continuous f) (b : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2))
include c b

theorem integrable_of_fourth (h : μ ∈ fourth C) : Integrable f μ :=
  (((integrable_const 2).add h.1).const_mul |A|).mono' c.aestronglyMeasurable <| .of_forall fun x =>
    (b x).trans (mul_le_mul (le_abs_self A) (by dsimp; nlinarith [sq_nonneg (‖x‖ ^ 2 - 1), sq_nonneg ‖x‖]) (by positivity) (abs_nonneg A))

theorem continuousOn_fourth : ContinuousOn (fun μ : ProbabilityMeasure E => ∫ x, f x ∂μ) (fourth C) := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u m => ?_
  obtain ⟨ε, pos, m⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨R, p, l⟩ := exists_pos_lt_mul pos (2 * A ^ 2 * (1 + C))
  have c' : Continuous fun x => max (-R) (min (f x) R) := by fun_prop
  have b' x : |max (-R) (min (f x) R)| ≤ R := by grind
  refine ⟨_, (continuous_integral_of_abs_le c' b').continuousOn, fun μ h => m ?_⟩
  rw [dist_eq_norm, ← integral_sub (integrable_of_fourth c b h) (.of_bound c'.aestronglyMeasurable R (.of_forall b'))]
  refine (norm_integral_le_of_norm_le (g := fun x => 2 * A ^ 2 * (1 + ‖x‖ ^ 4) / R) ((((integrable_const 1).add h.1).const_mul _).div_const _)
    (.of_forall fun x => (le_div_iff₀ p).2 ?_)).trans_lt ?_
  · calc _ ≤ f x ^ 2 := by
          rw [Real.norm_eq_abs, ← le_div_iff₀ p, abs_sub_le_iff, le_div_iff₀ p, le_div_iff₀ p, max_def, min_def]
          split_ifs <;> constructor <;> nlinarith [sq_nonneg (f x), sq_nonneg (f x + R), sq_nonneg (f x - R)]
      _ ≤ (A * (1 + ‖x‖ ^ 2)) ^ 2 := sq_le_sq.2 ((b x).trans (le_abs_self _))
      _ ≤ _ := by linarith [sq_nonneg (A * (1 - ‖x‖ ^ 2))]
  · rw [integral_div, integral_const_mul, integral_add (integrable_const 1) h.1, div_lt_iff₀' p]
    grw [h.2]; simpa

end GaussianFoundations.Points.Construction
