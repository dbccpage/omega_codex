import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

noncomputable section
namespace SteinbergForms.Analysis.Standard
open MeasureTheory Real Filter Topology
open scoped SchwartzMap FourierTransform InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {t : ℝ}

def gauss (t : ℝ) (u : V) : ℝ := exp (-t * ‖toEuclidean u‖ ^ 2)

theorem contDiff_gauss {k} : ContDiff ℝ k (gauss (V := V) t) := (contDiff_const.mul ((toEuclidean (E := V)).contDiff.norm_sq ℝ)).exp

theorem exp_quadratic (p : 0 < t) (R x : ℝ) : exp (R * x) * exp (-t * x ^ 2) ≤ exp (R ^ 2 / (4 * t)) := by
  rw [← exp_add, exp_le_exp, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (R - 2 * t * x)]

theorem one_add_pow_le {x : ℝ} (p : 0 ≤ x) (k : ℕ) : (1 + x) ^ k ≤ exp (k * x) := by
  rw [exp_nat_mul]; gcongr; linarith [add_one_le_exp x]

theorem gauss_le (p : 0 < t) {R : ℝ} (r : 0 ≤ R) : ∃ C, ∀ u : V, exp (R * ‖u‖) * gauss t u ≤ C := by
  obtain ⟨B, -, b⟩ := (toEuclidean (E := V)).symm.toContinuousLinearMap.bound
  refine ⟨_, fun u => le_trans ?_ (exp_quadratic p (R * B) ‖toEuclidean u‖)⟩
  rw [gauss, mul_assoc]; gcongr; simpa using b (toEuclidean u)

theorem exists_schwartz (p : 0 < t) : ∃ f : 𝓢(V, ℂ), ∀ u, gauss t u = f u := by
  suffices ∃ f : 𝓢(V, ℝ), gauss t = f from this.elim fun f e => ⟨f.postcompCLM Complex.ofRealCLM, fun u => by rw [e]; rfl⟩
  have q : Function.HasTemperateGrowth fun u : V => -t * ‖toEuclidean u‖ ^ 2 :=
    .mul (.const _) ((Function.hasTemperateGrowth_norm_sq _).comp (toEuclidean (E := V)).toContinuousLinearMap.hasTemperateGrowth)
  refine ⟨⟨gauss t, contDiff_gauss, fun k n => ?_⟩, rfl⟩
  obtain ⟨j, B, z, b⟩ := q.norm_iteratedFDeriv_le_uniform n
  obtain ⟨C, c⟩ := gauss_le (V := V) p (k + j * n).cast_nonneg
  refine ⟨n.factorial * (B + 1) ^ n * C, fun u => ?_⟩
  have : ‖iteratedFDeriv ℝ n (gauss t) u‖ ≤ _ := norm_iteratedFDeriv_comp_le contDiff_exp q.1 (mod_cast le_top) u (C := gauss t u) (D := (B + 1) * (1 + ‖u‖) ^ j)
    (fun i _ => by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, gauss]) fun i o l =>
      (b i l u).trans (le_trans (by gcongr; simp) (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simpa) (one_le_pow₀ (by simp))) (by omega)))
  have g : 0 < gauss t u := exp_pos _
  grw [this, ← c u, ← one_add_pow_le (norm_nonneg u), pow_le_pow_left₀ (norm_nonneg u) (le_add_of_nonneg_left zero_le_one) k]
  rw [mul_pow, pow_add, pow_mul]; generalize 1 + ‖u‖ = y; apply le_of_eq; ring

theorem fourier_gauss_le [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (p : 0 < t) {R : ℝ} (r : 0 ≤ R) :
    ∃ C, ∀ (l : V →ₗ[ℝ] ℝ) y, ‖y‖ ^ 2 ≤ l y → exp (R * ‖y‖) * ‖∫ u, (gauss t u * 𝐞 (-l u) : ℂ) ∂μ‖ ≤ C := by
  unfold gauss
  generalize toEuclidean (E := V) = e
  obtain ⟨B, z, b⟩ := e.toContinuousLinearMap.bound
  obtain ⟨c, k⟩ : ∃ c : NNReal, μ.map e = c • volume := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  obtain ⟨a, i⟩ : ∃ a : ℂ, ∀ w, ∫ u, (exp (-t * ‖e u‖ ^ 2) * 𝐞 (-⟪w, e u⟫_ℝ) : ℂ) ∂μ = c • (a * exp (-(π ^ 2 / t) * ‖w‖ ^ 2)) :=
    ⟨(π / t) ^ (Module.finrank ℝ V / 2 : ℂ), fun w => (e.toHomeomorph.measurableEmbedding.integral_map fun u => (exp (-t * ‖u‖ ^ 2) * 𝐞 (-⟪w, u⟫_ℝ) : ℂ)).symm.trans <| by
      rw [e.coe_toHomeomorph, k, integral_smul_nnreal_measure]
      refine congrArg _ (.trans ?_ ((GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := t) p (-2 * π * Complex.I) w).trans ?_))
      · congr 1; ext u; rw [fourierChar_apply, Complex.exp_add]; push_cast; ring_nf
      · simp only [finrank_euclideanSpace_fin, mul_pow, Complex.I_sq]; push_cast; congr 2; ring⟩
  refine ⟨‖c • a‖ * exp ((R * B) ^ 2 / (4 * (π ^ 2 / t))), fun l y h => ?_⟩
  obtain ⟨w, d⟩ : ∃ w, ∀ u, l u = ⟪w, e u⟫_ℝ := ⟨(InnerProductSpace.toDual ℝ _).symm (l.toContinuousLinearMap ∘L e.symm.toContinuousLinearMap), by simp⟩
  have : ‖y‖ ≤ B * ‖w‖ := by
    grw [d, real_inner_le_norm, show ‖e y‖ ≤ _ from b y] at h
    by_contra! n; nlinarith [mul_nonneg z.le (norm_nonneg w)]
  simp only [d, i, ← smul_mul_assoc]
  grw [norm_mul, Complex.norm_of_nonneg (exp_pos _).le, mul_left_comm, this, ← mul_assoc R, exp_quadratic (by positivity)]

theorem exists_integral_ne {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {U : Set X} (o : IsOpen U) {H : X → ℂ} {Q : X → ℝ} (c : Continuous H) (d : Continuous Q) (i : IntegrableOn H U μ) (q : ∀ x, 0 ≤ Q x) {x} (m : x ∈ U)
    (z : Q x = 0) (p : 0 < (H x).re) {δ : ℝ} (l : 0 < δ) (h : ∀ x ∈ U, Q x < δ → 0 ≤ (H x).re) : ∃ t > 0, ∫ x in U, exp (-t * Q x) * H x ∂μ ≠ 0 := by
  have w : IsOpen {x | Q x < δ / 2} := isOpen_lt d continuous_const
  have j : IntegrableOn ({x | Q x < δ / 2}.indicator fun x => (H x).re) U μ := i.re.indicator w.measurableSet
  have n (x) (m : x ∈ U) : 0 ≤ {x | Q x < δ / 2}.indicator (fun x => (H x).re) x := Set.indicator_apply_nonneg fun k => h x m (k.out.trans (by linarith))
  have pos := (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem o.measurableSet n) j).2 <| by
    rw [Set.support_indicator]
    exact ((w.inter (Complex.continuous_re.comp c).isOpen_support).inter o).measure_pos μ ⟨x, ⟨by simpa [z], p.ne'⟩, m⟩
  obtain ⟨t, p, s⟩ := ((eventually_gt_atTop 0).and (((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (half_pos l))).mul_const
    (∫ x in U, ‖H x‖ ∂μ)).eventually_lt_const ((zero_mul _).trans_lt pos))).exists
  refine ⟨t, p, fun z => s.not_ge ?_⟩
  have k : IntegrableOn (fun x => exp (-t * Q x) * H x) U μ := i.bdd_mul (c := 1) (by fun_prop) <| .of_forall fun x => by
    rw [Complex.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]; nlinarith [q x]
  refine (setIntegral_mono_on j ((k.re.const_mul (exp (t * (δ / 2)))).fun_add (i.norm.const_mul (exp (-(t * (δ / 2)))))) o.measurableSet fun x m => ?_).trans ?_
  · rw [RCLike.re_to_complex, Complex.re_ofReal_mul, ← mul_assoc, ← exp_add]
    obtain a | a := lt_or_ge (Q x) δ
    · have := h x m a
      exact le_add_of_le_of_nonneg (Set.indicator_apply_le' (fun k => le_mul_of_one_le_left this (one_le_exp (by nlinarith [k.out]))) fun _ => by positivity) (by positivity)
    · rw [Set.indicator_of_notMem fun k => by linarith [k.out]]
      grw [← (abs_le.1 (H x).abs_re_le_norm).1]
      rw [mul_neg, le_neg_add_iff_le]; gcongr; nlinarith
  · rw [integral_add (k.re.const_mul _) (i.norm.const_mul _), integral_const_mul, integral_const_mul, integral_re k, z]; simp

end SteinbergForms.Analysis.Standard
