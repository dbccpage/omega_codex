import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors

namespace GaussianFoundations.Motives.Readings.Values
open MeasureTheory ProbabilityTheory Filter Topology _root_.GaussianFoundations.Flag Complex
variable {L : Lin} [World L]

theorem isProbability (y : L.SubspaceFlag) : IsProbabilityMeasure y.law := isProbabilityMeasure_iff_real.2 (by simp)
attribute [local instance] isProbability

theorem charFun_add {S T} {y z : L.SubspaceFlag} (h : y.In (On S ·)) (k : z.In (On T ·)) (d : Disjoint S T) (t) :
    charFun (y + z).law t = charFun y.law t * charFun z.law t := by
  rw [law_add, (factors_on d).joint_eq h k]; exact charFun_conv t

theorem charFun_smul (y : L.SubspaceFlag) {c : ℝ} (h : 0 ≤ c) (t) : charFun (c • y).law t = charFun y.law (c * t) := by
  rw [smul_eq _ h, law_comp, charFun_map_mul]

theorem dist_charFun (y z : L.SubspaceFlag) (t) : dist (charFun y.law t) (charFun z.law t) ≤ |t| * d2 y z := by
  have i {f : ℝ × ℝ → ℝ} (c : Continuous f) : Integrable (fun p => exp (t * f p * I)) (joint y z) :=
    .of_bound (by fun_prop) 1 (by simp [norm_exp])
  grw [← show dist y z ≤ d2 y z by simpa using dist_le_d2 y z]
  rw [← joint_fst y z, ← joint_snd y z, charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), dist_eq_norm, ← integral_sub (i continuous_fst) (i continuous_snd), Flag.dist_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((memLp_sub y z).integrable one_le_two).abs.const_mul _) (.of_forall fun p => ?_)
  rw [show exp (t * p.1 * I) - exp (t * p.2 * I) = (exp (I * ↑(t * (p.1 - p.2))) - 1) * exp (t * p.2 * I) by
    rw [sub_mul, ← exp_add]; push_cast; ring_nf, norm_mul]
  grw [Real.norm_exp_I_mul_ofReal_sub_one_le]; simp [norm_exp]

theorem tendsto_gaussian {y : ℕ → L.SubspaceFlag} (h : ∀ t : ℝ, Tendsto (fun n => charFun (y n).law t) atTop (𝓝 (exp (-t ^ 2 / 2))))
    (v : Tendsto (‖y ·‖ ^ 2) atTop (𝓝 1)) {f : ℝ → ℝ} (C : ℝ) (c : Continuous f) (b : ∀ x, |f x| ≤ C * (x ^ 2 + 1)) :
    Tendsto (fun n => ∫ x, f x ∂(y n).law) atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  have weak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 <| (ProbabilityMeasure.tendsto_iff_tendsto_charFun
    (μ := fun n => ⟨(y n).law, inferInstance⟩) (μ₀ := ⟨gaussianReal 0 1, inferInstance⟩)).2 (by simpa [charFun_gaussianReal, neg_div] using h)
  have sq : Integrable (· ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using (variance_eq_integral (μ := gaussianReal 0 1) aemeasurable_id).symm
  have lower {f : ℝ → ℝ} (c : Continuous f) (b : ∀ x, |f x| ≤ C * (x ^ 2 + 1)) a (l : a < ∫ x, f x ∂gaussianReal 0 1) :
      ∀ᶠ n in atTop, a < ∫ x, f x ∂(y n).law := by
    let g x := f x + C * (x ^ 2 + 1)
    have pos x : 0 ≤ g x := by linarith [(abs_le.1 (b x)).1]
    have int {μ : Measure ℝ} [IsProbabilityMeasure μ] (i : Integrable (fun x : ℝ => x ^ 2) μ) : Integrable g μ ∧ ∫ x, g x ∂μ = ∫ x, f x ∂μ + C * (∫ x, x ^ 2 ∂μ + 1) := by
      have j : Integrable (fun x => C * (x ^ 2 + 1)) μ := (i.add (integrable_const 1)).const_mul C
      have k := j.mono' c.aestronglyMeasurable (.of_forall b)
      exact ⟨k.add j, by rw [integral_add k j, integral_const_mul, integral_add i (integrable_const 1)]; simp⟩
    have small (k : ℕ) x : ‖min (g x) k‖ = min (g x) k := abs_of_nonneg (le_min (pos x) k.cast_nonneg)
    obtain ⟨k, l⟩ := ((tendsto_integral_of_dominated_convergence (F := fun k x => min (g x) k) (f := g) g (by fun_prop) (int sq).1
      (by simp only [small]; simp) (.of_forall fun x => tendsto_nhds_of_eventually_eq <|
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (g x)).mono fun _ => min_eq_left)).eventually_const_lt
      (u := a + C * (1 + 1)) (by simpa [(int sq).2, one])).exists
    let G := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (g x) k) (by fun_prop) k (by simp only [small]; simp)
    filter_upwards [(((v.add_const 1).const_mul C).const_add a).eventually_lt (weak G) l] with n l
    obtain ⟨i, e⟩ := int (y n).integrable_sq
    simpa [e, Flag.norm_sq] using l.trans_le (integral_mono (μ := (y n).law) (G.integrable _) i fun _ => min_le_left ..)
  exact tendsto_order.2 ⟨lower c b, fun a l => by simpa [integral_neg] using lower (f := (-f ·)) c.neg (by simpa) (-a) (by simpa [integral_neg])⟩

end GaussianFoundations.Motives.Readings.Values
