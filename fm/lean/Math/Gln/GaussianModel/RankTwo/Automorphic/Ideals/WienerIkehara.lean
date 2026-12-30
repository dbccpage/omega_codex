import Gln.GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.BoundaryResidues
import Gln.GaussianModel.Foundations.Hecke.Characters
import Gln.GaussianModel.Foundations.Hecke.WeylCriterion

noncomputable section
namespace Automorphic
open GaussianFoundations.HeckeCharacters₂ Complex Filter Topology Set MeasureTheory
open scoped Real FourierTransform SchwartzMap NNReal
variable {μ : Measure ℝ} {r : ℝ≥0} {G : ℂ → ℂ}

def halfLine (r : ℝ≥0) : Measure ℝ := r • volume.restrict (Ioi 0)

theorem tame_halfLine (r) : Tame (halfLine r) id := ⟨by unfold halfLine; infer_instance, measurable_id,
  Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioi).mono fun _ => le_of_lt) _, r, by simp,
  fun a => mul_le_of_le_one_right' (a := (r : ENNReal)) ((Measure.restrict_apply_le ..).trans (by simp))⟩

theorem laplace_halfLine {s : ℂ} (l : 0 < s.re) : laplace (halfLine r) id 1 s = r / s := by
  simp [laplace, halfLine, -neg_mul, integral_exp_mul_complex_Ioi (a := -s) (by simpa), NNReal.smul_def, div_eq_mul_inv]; simp

variable [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 ≤ x) (conv : Converges μ id 1 0) (c : ContinuousOn G {s | 0 ≤ s.re})
  (e : ∀ s, 0 < s.re → G s = laplace μ id 1 s - laplace (halfLine r) id 1 s)

include pos conv c e in
theorem tame_of_continuous : Tame μ id := by
  obtain ⟨φ, k, -, re, ne⟩ := exists_kernel one_pos
  let ψ := φ.convolution (.mul ℂ ℂ) φ
  have k : HasCompactSupport ψ := funext (φ.convolution_apply (.mul ℂ ℂ) φ) ▸ k.convolution (.mul ℂ ℂ) k
  have sq (x) : 𝓕 ψ x = ((𝓕 φ x).re ^ 2 : ℝ) := by apply Complex.ext <;> simp [ψ, SchwartzMap.fourier_convolution, re, sq]
  obtain ⟨m, p, low⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_le' (f := fun x => (𝓕 φ x).re ^ 2) (by fun_prop) (a := 0)
    fun x i => sq_pos_iff.2 fun z => ne x ((abs_of_nonneg i.1).trans_le i.2) (Complex.ext z (re x))
  obtain ⟨C, b⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod k).exists_bound_of_continuousOn (f := fun z => G (z.1 + 2 * π * z.2 * I))
    (c.comp (by fun_prop) fun z i => by simpa using i.1.1)
  refine ⟨‹_›, measurable_id, pos, .ofReal (((∫ t, ‖ψ t‖ * C) + r * ∫ x, ‖𝓕 ψ x‖) / (Real.exp (-1) * m)), by simp, fun y => ?_⟩
  obtain ⟨σ, z, o, w⟩ : ∃ σ > 0, σ < 1 ∧ σ * (y + 1) < 1 :=
    ((gt_mem_nhds one_pos).and (((continuous_mul_const _).tendsto 0).eventually_lt_const (by simp))).exists_gt
  have := (tame_halfLine r).sfinite
  have u := laplace_fourier measurable_id ψ y (conv σ z)
  have v := laplace_fourier measurable_id ψ y ((tame_halfLine r).converges measurable_one (by simp) σ z)
  have i : Integrable (fun x => Real.exp (-σ * x) * (𝓕 φ (x - y)).re ^ 2) μ := by
    simpa [sq, norm_exp] using ((conv σ z).mul_bdd (g := fun x => 𝓕 ψ (x - y)) (by fun_prop) (.of_forall fun _ => (𝓕 ψ).norm_le_seminorm ℝ _)).norm
  have q := mul_pos (Real.exp_pos (-1)) p
  refine (measure_mono fun x j => ?_).trans ((ENNReal.ofReal_toReal (i.measure_ge_lt_top q).ne).ge.trans (ENNReal.ofReal_le_ofReal
    ((le_div_iff₀' q).2 ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => by dsimp; positivity) i _).trans ?_))))
  · obtain ⟨(a : y ≤ x), (b : x ≤ _)⟩ := j
    exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (low _ ⟨by linarith, by linarith⟩) p.le (by positivity)
  have d := integral_sub u.1 v.1
  rw [u.2, v.2] at d
  simp only [Pi.one_apply, one_mul, id] at d
  grw [Real.le_norm_self (integral ..), ← norm_real]
  erw [← laplace_ofReal (X := id)]
  simp only [← sq, eq_add_of_sub_eq d.symm]
  refine norm_add_le_of_le (norm_integral_le_of_norm_le (ψ.integrable.norm.mul_const _) (.of_forall fun t => ?_)) ?_
  · rw [← mul_sub, ← e _ (by simpa)]
    by_cases n : ψ t = 0
    · simp [n]
    exact norm_mul_le_of_le (by simp [norm_exp]) (b (σ, t) ⟨⟨z.le, o.le⟩, subset_closure n⟩)
  have j := ((𝓕 ψ).integrable (μ := volume)).norm.comp_sub_right y
  rw [laplace, halfLine, integral_smul_nnreal_measure, NNReal.smul_def, norm_smul, NNReal.norm_eq, ← integral_sub_right_eq_self (‖𝓕 ψ ·‖) y]
  gcongr
  refine (norm_integral_le_of_norm_le j.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun x (l : 0 < x) => ?_)).trans
    (setIntegral_le_integral j (.of_forall fun _ => norm_nonneg _))
  exact (norm_mul_le_of_le (by simp [norm_exp]; positivity) le_rfl).trans_eq (one_mul _)

include pos conv c e in
theorem tendsto_translate {f : ℝ → ℝ} (d : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun y => ∫ x, f (x - y) ∂μ) atTop (𝓝 (r * ∫ x, f x)) := by
  let _ : MeasurableSpace (Multiplicative ℝ) := Real.measurableSpace
  have : BorelSpace (Multiplicative ℝ) := Real.borelSpace
  have w : Tendsto (fun y => ∫ x, (f (x - y) : ℂ) ∂μ - ∫ x, (f (x - y) : ℂ) ∂halfLine r) (comap id atTop) (𝓝 0) := by
    refine weyl (Ω := Multiplicative ℝ) (f := fun x : ℝ => (f x : ℂ)) (fun (x : ℝ) (n : x ≠ 0) => ?_) continuous_id (fun a b : ℝ => isCompact_Icc (a := a) (b := b))
      (fun _ _ => rfl) (tame_of_continuous pos conv c e) (tame_halfLine r) (fun χ => ?_) (continuous_ofReal.comp d) (k.comp_left ofReal_zero)
    · refine ⟨⟨.mk' (fun y => Circle.exp (π / x * y.toAdd)) (by simp [mul_add]), Circle.exp.continuous.comp (continuous_toAdd.const_mul _)⟩, ?_⟩
      change Circle.exp (π / x * x) ≠ 1
      norm_num [n, ← Circle.coe_inj]
    obtain ⟨t, h⟩ : ∃ t : ℝ, ∀ x : ℝ, (χ (.ofAdd x) : ℂ) = exp (t * I * x) := by
      obtain ⟨l, e⟩ := exists_linear ⟨fun t : ℝ => χ (.ofAdd t), by simp, by simp⟩ χ.continuous
      refine ⟨l 1, fun x => (congrArg _ (e x)).trans ?_⟩
      rw [show l x = x * l 1 by simpa using l.map_smul x 1]; simp; ring_nf
    have l (μ : Measure ℝ) (s) : laplace μ id 1 (s - t * I) = laplace μ id (χ <| .ofAdd ·) s := by simp [laplace, h, ← exp_add]; ring_nf
    exact ⟨fun s => G (s - t * I), c.comp (by fun_prop) fun _ => by simp, fun s p => (e _ (by simpa)).trans (congrArg₂ _ (l ..) (l ..))⟩
  simp only [integral_complex_ofReal, ← ofReal_sub, comap_id] at w
  refine tendsto_sub_nhds_zero_iff.1 (((continuous_re.tendsto 0).comp w).congr' ?_)
  obtain ⟨m, l⟩ := k.isCompact.bddBelow
  filter_upwards [eventually_gt_atTop (-m)] with y p
  rw [Function.comp_apply, halfLine, integral_smul_nnreal_measure, setIntegral_eq_integral_of_forall_compl_eq_zero fun x n =>
    image_eq_zero_of_notMem_tsupport fun i => n (mem_Ioi.2 (by linarith [l i])), integral_sub_right_eq_self (μ := volume) f]
  rfl

omit [SFinite μ]
variable {F : Type} [Field F] [NumberField F] {g : Place F → ℝ} {r : ℝ}

theorem Mean.smooth (h : Mean (g ·) r) (p : ∀ n, 0 ≤ g n) {f : ℝ → ℝ} (d : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun y => ∑' n, primeWeight n * g n * f (Real.log (pnorm n) - y)) atTop (𝓝 (r * ∫ x, f x)) := by
  lift r to ℝ≥0 using by simpa using (h 0).nonneg p
  have w (n) := mul_nonneg (primeWeight_nonneg n) (p n)
  let μ : Measure ℝ := .sum fun n => ENNReal.ofReal (primeWeight n * g n) • .dirac (Real.log (pnorm n))
  have i {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℝ → E) :
      ∫ x, f x ∂μ = ∑' n, (primeWeight n * g n) • f (Real.log (pnorm n)) := by rw [integral_sum_dirac (by simp)]; simp only [ENNReal.toReal_ofReal (w _)]
  have conv : Converges μ id 1 0 := fun s l => integrable_sum_dirac (by simp) <| by
    obtain ⟨_, -, -, k⟩ := h 0
    exact (k s l).summable.norm.congr fun n => by simp [ENNReal.toReal_ofReal (w _), abs_of_nonneg, primeWeight_nonneg, p, mul_right_comm]
  let G s := laplace μ id 1 s - r / s
  have c : ContinuousOn G {s | 0 < s.re} := fun s l =>
    ((conv.analyticAt measurable_id s l).continuousAt.sub (continuousAt_const.div continuousAt_id (ne_zero_of_re_pos l))).continuousWithinAt
  simpa only [i] using! tendsto_translate (μ := μ) (r := r) (G := extendFrom {s | 0 < s.re} G)
    (Measure.ae_sum_iff.2 fun n => Measure.ae_smul_measure (by simp [Real.log_natCast_nonneg]) _) conv
    (continuousOn_extendFrom (by simp) fun s (l : 0 ≤ s.re) => by
      obtain l | l := l.lt_or_eq
      · exact ⟨_, c s l⟩
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = t * I := ⟨s.im, by simp [Complex.ext_iff, ← l]⟩
      obtain ⟨B, _, a, b⟩ := h t
      have e : ∀ᶠ s in 𝓝[{s | 0 < s.re}] (t * I), (if t = 0 then (r : ℂ) else 0) / (s - t * I) + B s - r / s = G s :=
        eventually_nhdsWithin_of_forall fun s l => by rw [← (b s l).tsum_eq]; simp [G, laplace, i, mul_right_comm]
      by_cases z : t = 0
      · exact ⟨_, a.congr' (e.mono fun s e => by simpa [z] using e)⟩
      · exact ⟨_, (a.sub ((tendsto_const_nhds (x := (r : ℂ))).div (tendsto_id.mono_left nhdsWithin_le_nhds) (by simpa))).congr'
          (e.mono fun s e => by simpa [z] using e)⟩)
    (fun s l => by rw [extendFrom_extends c s l, laplace_halfLine l]) d k

theorem primeSum_eq_weight (ℓ P : ℝ) (g : Place F → ℝ) : primeSum ℓ P g = ∑ n ∈ primeWindow F ℓ P, primeWeight n * g n :=
  Finset.sum_congr rfl fun n i => by simp [primeWeight, (mem_primeWindow.1 i).1]

theorem Mean.tendsto (h : Mean (g ·) r) (p : ∀ n, 0 ≤ g n) {ℓ : ℝ} (l : 0 < ℓ) : Tendsto (primeSum ℓ · g) atTop (𝓝 (r * ℓ)) := by
  have z : 0 ≤ r := by simpa using (h 0).nonneg p
  have w (n) := mul_nonneg (primeWeight_nonneg n) (p n)
  have t (f : ContDiffBump (ℓ / 2)) : Tendsto (fun y => ∑ n ∈ primeWindow F (2 * f.rOut) (y + ℓ / 2 - f.rOut), primeWeight n * g n * f (Real.log (pnorm n) - y)) atTop _ :=
    (h.smooth p f.continuous f.hasCompactSupport).congr fun y => tsum_eq_sum fun n i => by
      by_cases P : (pnorm n).Prime
      · rw [f.zero_of_le_dist (by rw [mem_primeWindow] at i; rw [Real.dist_eq]; grind), mul_zero]
      · simp [primeWeight, P]
  have c := (by fun_prop : Continuous fun x => r * (2 * x)).tendsto' (ℓ / 2) (r * ℓ) (by ring)
  simp only [primeSum_eq_weight]
  refine tendsto_order.2 ⟨fun a k => ?_, fun a k => ?_⟩
  · obtain ⟨x, u, v, k⟩ := ((lt_mem_nhds (half_pos l)).and (c.eventually_const_lt k)).exists_lt
    let f : ContDiffBump (ℓ / 2) := ⟨x, _, v, u⟩
    have m := Real.volume_real_closedBall f.rIn_pos.le ▸ f.measure_closedBall_le_integral volume
    refine ((t f).eventually_const_lt (k.trans_le (mul_le_mul_of_nonneg_left m z))).mono fun y k => k.trans_le ?_
    rw [show f.rOut = ℓ / 2 from rfl, add_sub_cancel_right, mul_div_cancel₀ _ two_ne_zero]
    exact Finset.sum_le_sum fun n _ => mul_le_of_le_one_right (w n) f.le_one
  obtain ⟨x, u, k⟩ := (c.eventually_lt_const k).exists_gt
  let f : ContDiffBump (ℓ / 2) := ⟨_, x, half_pos l, u⟩
  have m := Real.volume_real_closedBall f.rOut_pos.le ▸ f.integral_le_measure_closedBall volume
  refine ((t f).eventually_lt_const ((mul_le_mul_of_nonneg_left m z).trans_lt k)).mono fun y => lt_of_le_of_lt ?_
  refine (Finset.sum_le_sum fun n i => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun n i => ?_) fun n _ _ => mul_nonneg (w n) f.nonneg)
  all_goals rw [mem_primeWindow] at i
  · rw [f.one_of_mem_closedBall (by change |_ - _| ≤ ℓ / 2; grind), mul_one]
  · rw [mem_primeWindow, show f.rOut = x from rfl]; grind

end Automorphic
