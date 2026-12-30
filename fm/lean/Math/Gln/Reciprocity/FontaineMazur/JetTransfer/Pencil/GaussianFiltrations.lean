import Gln.Reciprocity.FontaineMazur.JetTransfer.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Gaussian

open Finset Filter Topology MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {Λ : DepthSpace} {G : Ground Λ} {T : Type}

namespace Plane

open MeasureTheory ProbabilityTheory CatZeroCone EuclideanCone RealFiltration

variable {x x' y : RealFiltration G.Sub}

theorem jointlyGaussian_of_splits (h : x.JointlyGaussian y) (opp : IsOpposite x x') (splits : Splits x x' y) :
    x'.JointlyGaussian y := by
  obtain ⟨K, flat, mem⟩ := exists_isFlat_of_norm_sq_le (u := ![x, x', y]) (s := y)
    (fun z => by simpa [Fin.sum_univ_three, EuclideanCone.inner_comm z] using opp.inner_add_inner_nonpos z) (by
      have h1 := opp.splits_left
      have h2 := opp.splits_right
      simp only [Splits, Fin.sum_univ_three, Matrix.cons_val] at *
      linarith [EuclideanCone.inner_self y, EuclideanCone.inner_comm x y, EuclideanCone.inner_comm x' y])
  obtain ⟨Ω, _, μ, J, X, var⟩ := exists_jointLaw_of_isFlat flat
  have hx := var x (mem 0)
  have hx' := var x' (mem 1)
  have hy := var y (mem 2)
  refine fun a b => isGaussian_of_law_eq (((hx'.smul a).coneAdd (hy.smul b)).law_eq.trans
    ((Measure.map_congr ?_).trans (hx.map_combination hy h (-a) b)))
  filter_upwards [(hx.coneAdd hx').ae_eq (Y := fun _ => 0) (by rw [show x ∔ x' = 0 from opp]; exact .zero)] with ω eq
  linear_combination (a : ℝ) * eq

theorem map_neg_law (h : x.IsGaussian) : x.law.map (-·) = x.law := by rw [h, gaussianReal_map_neg, neg_zero]

theorem abs_val_step_le (h : x.IsGaussian) (pos : 0 < ‖x‖) (s : ℝ) :
    |val (x.step s) - 1 / 2| ≤ |s| / √(2 * Real.pi * ‖x‖ ^ 2) := by
  have half : val (x.step 0) = 1 / 2 := by
    have flip := congrArg (·.real (Set.Ici 0)) (map_neg_law h)
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, Set.neg_preimage, Set.neg_Ici, neg_zero,
      ← measureReal_congr (Iio_ae_eq_Iic' (h.law_singleton (by rintro rfl; simp at pos) 0)), law_real_Iio, law_real_Ici,
      h.mass_eq] at flip
    linarith
  have eq (s) : val (x.step s) = ∫ t in Set.Ici s, gaussianPDFReal 0 (‖x‖ ^ 2).toNNReal t := by
    rw [← law_real_Ici, h, measureReal_def, gaussianReal_apply_eq_integral _ (Real.toNNReal_pos.2 (by positivity)).ne',
      ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg ..)]
  rw [← half, eq, eq, intervalIntegral.integral_Ici_sub_Ici' (integrable_gaussianPDFReal ..).integrableOn
    (integrable_gaussianPDFReal ..).integrableOn, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (√(2 * Real.pi * ‖x‖ ^ 2))⁻¹) fun t _ => ?_).trans_eq
    (by rw [zero_sub, abs_neg, inv_mul_eq_div])
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg ..), gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _), neg_div]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

theorem integral_tail {v : ℝ≥0} (ne : v ≠ 0) (s : ℝ) :
    ∫ t, (Set.Ici s).indicator 1 t * t ∂gaussianReal 0 v = v * gaussianPDFReal 0 v s := by
  have pos : (0 : ℝ) < v := by positivity
  have deriv (t) : HasDerivAt (fun t => -v * gaussianPDFReal 0 v t) (gaussianPDFReal 0 v t * t) t :=
    (((((((hasDerivAt_id' t).sub_const 0).fun_pow 2).fun_neg.div_const (2 * v : ℝ)).exp).const_mul _).const_mul _).congr_deriv
      (by rw [gaussianPDFReal]; field_simp; simp)
  have int : Integrable fun t => gaussianPDFReal 0 v t * t :=
    ((integrable_mul_exp_neg_mul_sq (b := (2 * v : ℝ)⁻¹) (by positivity)).const_mul (√(2 * Real.pi * v))⁻¹).congr
      (.of_forall fun t => by simp only [gaussianPDFReal]; ring_nf)
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun t _ => deriv t) int.integrableOn
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := s) (fun t _ => deriv t) int.integrableOn
      ((integrable_gaussianPDFReal ..).const_mul _).integrableOn)
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici] at this
  simpa [integral_gaussianReal_eq_integral_smul ne, Set.indicator_apply] using this

theorem weight_step (h : x.JointlyGaussian y) (s : ℝ) :
    weight y (x.step s) = ⟪x, y⟫ * gaussianPDFReal 0 (‖x‖ ^ 2).toNNReal s := by
  obtain ⟨Ω, _, μ, J, X, Y, hx, hy⟩ := exists_jointLaw x y
  have := J.isProbabilityMeasure h.left.mass_eq
  set c := ⟪x, y⟫ / ‖x‖ ^ 2
  have hc : c * ‖x‖ ^ 2 = ⟪x, y⟫ := div_mul_cancel_of_imp (by simp +contextual)
  have joint : HasGaussianLaw (fun ω => (X ω, Y ω - c * X ω)) μ := (hx.hasGaussianLaw_prodMk hy h).map_fun
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have meas : Measurable ((Set.Ici s).indicator (1 : ℝ → ℝ)) := measurable_one.indicator measurableSet_Ici
  have hs : J.Var (.indicator (x.step s)) fun ω => (Set.Ici s).indicator 1 (X ω) := (hx.step s).indicator
  have indep := ((joint.indepFun_of_covariance_eq_zero (by
    rw [covariance_fun_sub_right hx.memLp hy.memLp (hx.memLp.const_mul c), covariance_const_mul_right,
      hx.covariance_eq hy h.left.mean_eq h.right.mean_eq, hx.covariance_eq hx h.left.mean_eq h.left.mean_eq,
      EuclideanCone.inner_self, hc, sub_self])).comp meas measurable_id).integral_fun_mul_eq_mul_integral
    hs.integrable.1 (hy.integrable.sub (hx.integrable.const_mul c)).1
  simp only [Function.comp_apply, id, mul_sub, mul_left_comm _ c] at indep
  rw [integral_sub (hs.integrable_mul hy) ((hs.integrable_mul hx).const_mul c), integral_sub hy.integrable (hx.integrable.const_mul c),
    integral_const_mul, integral_const_mul, ← hx.mean_eq, ← hy.mean_eq, h.left.mean_eq, h.right.mean_eq, ← hs.inner_eq hy,
    ← hx.integral_law (f := fun t => (Set.Ici s).indicator 1 t * t) (meas.mul measurable_id).stronglyMeasurable, h.left] at indep
  obtain zero | pos := (sq_nonneg ‖x‖).eq_or_lt
  · simpa [c, ← zero] using indep
  rw [integral_tail (Real.toNNReal_pos.2 pos).ne', Real.coe_toNNReal _ pos.le, ← mul_assoc, hc] at indep
  simpa [sub_eq_zero] using indep

theorem weight_truncate_step (h : x.JointlyGaussian y) (orthogonal : ⟪x, y⟫ = 0) (r : ℝ≥0) (s : ℝ) :
    weight (y.truncate r) (x.step s) = 0 := by
  obtain ⟨Ω, _, μ, J, X, Y, hx, hy⟩ := exists_jointLaw x y
  have meas : Measurable fun t : ℝ => max (min t r) (-r) := by fun_prop
  have hs := (hx.step s).indicator
  refine (hs.inner_eq (hy.truncate r)).trans (((((hx.hasGaussianLaw_prodMk hy h).indepFun_of_covariance_eq_zero
    ((hx.covariance_eq hy h.left.mean_eq h.right.mean_eq).trans orthogonal)).comp
    (measurable_one.indicator (measurableSet_Ici (a := s))) meas).integral_fun_mul_eq_mul_integral hs.integrable.1
    (hy.truncate r).integrable.1).trans (mul_eq_zero_of_right _ ((hy.integral_law meas.stronglyMeasurable).symm.trans ?_)))
  have flip := integral_map (μ := y.law) measurable_neg.aemeasurable meas.aestronglyMeasurable
  have odd (t : ℝ) : max (min (-t) r) (-r) = -max (min t r) (-r) := by have := r.coe_nonneg; grind
  simp only [odd, integral_neg] at flip
  rw [show y.law.map Neg.neg = _ from map_neg_law h.right] at flip
  linarith

end Plane

end FontaineMazurTheory.Transfer
