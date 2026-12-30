import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace SteinbergRankThree.Howe

open Filter Topology MeasureTheory

variable {X α : Type*} [MeasurableSpace X] {μ : Measure X} {C : ℝ} {f φ ψ : X → ℝ}

structure Bdd (C : ℝ) (f : X → ℝ) : Prop where
  meas : Measurable f
  le (x) : |f x| ≤ C

theorem Bdd.comp {Y : Type*} [MeasurableSpace Y] (b : Bdd C f) {g : Y → X} (m : Measurable g) : Bdd C fun y => f (g y) :=
  ⟨b.meas.comp m, fun _ => b.le _⟩

theorem Bdd.memLp [IsFiniteMeasure μ] (b : Bdd C f) (p) : MemLp f p μ := .of_bound b.meas.aestronglyMeasurable C (ae_of_all _ b.le)

theorem Bdd.integrable [IsFiniteMeasure μ] (b : Bdd C f) : Integrable f μ := (b.memLp 1).integrable le_rfl

theorem Bdd.mul (b : Bdd C f) (i : Integrable ψ μ) : Integrable (fun x => f x * ψ x) μ := i.bdd_mul b.meas.aestronglyMeasurable (ae_of_all _ b.le)

theorem Bdd.dist_le (b : Bdd C f) (i : Integrable φ μ) (j : Integrable ψ μ) :
    dist (∫ x, f x * φ x ∂μ) (∫ x, f x * ψ x ∂μ) ≤ C * ∫ x, |φ x - ψ x| ∂μ := by
  rw [dist_eq_norm, ← integral_sub (b.mul i) (b.mul j), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((i.sub j).abs.const_mul C) (ae_of_all _ fun x => ?_)
  rw [← mul_sub]
  exact norm_mul_le_of_le (b.le x) le_rfl

theorem Bdd.lipschitz (b : Bdd C f) : LipschitzWith C.toNNReal fun ψ : X →₁[μ] ℝ => ∫ x, f x * ψ x ∂μ :=
  .of_dist_le' fun φ ψ => by rw [L1.dist_eq_integral_dist]; exact b.dist_le (L1.integrable_coeFn φ) (L1.integrable_coeFn ψ)

theorem exists_weak_of_finite (μ : Measure X) [IsFiniteMeasure μ] (l : Ultrafilter α) {f : α → X → ℝ} (b : ∀ a, Bdd C (f a)) :
    ∃ F, Bdd C F ∧ ∀ ψ, Integrable ψ μ → Tendsto (fun a => ∫ x, f a x * ψ x ∂μ) l (𝓝 (∫ x, F x * ψ x ∂μ)) := by
  let v a : X →₂[μ] ℝ := ((b a).memLp 2).toLp
  have hv a : v a =ᵐ[μ] f a := MemLp.coeFn_toLp _
  obtain ⟨w, t⟩ : ∃ w : X →₂[μ] ℝ, ∀ u, Tendsto (fun a => inner ℝ (v a) u) l (𝓝 (inner ℝ w u)) := by
    obtain ⟨R, r⟩ : ∃ R, ∀ a, ‖v a‖ ≤ R :=
      ⟨_, fun a => Lp.norm_le_of_ae_bound (abs_nonneg C) ((hv a).mono fun x e => e ▸ ((b a).le x).trans (le_abs_self C))⟩
    obtain ⟨w, -, t⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := X →₂[μ] ℝ) 0 R).ultrafilter_le_nhds'
      (l.map fun a => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ _ (v a))) (Ultrafilter.mem_map.2 (univ_mem' fun a => by simpa using r a))
    refine ⟨(InnerProductSpace.toDual ℝ _).symm w.toStrongDual, fun u => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply]
    exact ((WeakDual.eval_continuous u).tendsto w).comp t
  replace t s (m : MeasurableSet s) : Tendsto (fun a => ∫ x in s, f a x ∂μ) l (𝓝 (∫ x in s, w x ∂μ)) := by
    have := t (indicatorConstLp 2 m (measure_ne_top μ s) 1)
    simp only [real_inner_comm (indicatorConstLp ..), L2.inner_indicatorConstLp_one] at this
    exact this.congr fun a => integral_congr_ae (ae_restrict_of_ae (hv a))
  have i := (Lp.memLp w).integrable one_le_two
  have hi : w ≤ᵐ[μ] fun _ => C := ae_le_of_forall_setIntegral_le i (integrable_const _) fun s m _ =>
    le_of_tendsto' (t s m) fun a => integral_mono (b a).integrable (integrable_const _) fun x => (abs_le.1 ((b a).le x)).2
  have lo : (fun _ => -C) ≤ᵐ[μ] w := ae_le_of_forall_setIntegral_le (integrable_const _) i fun s m _ =>
    ge_of_tendsto' (t s m) fun a => integral_mono (integrable_const _) (b a).integrable fun x => (abs_le.1 ((b a).le x)).1
  obtain ⟨F, B, e⟩ : ∃ F, Bdd C F ∧ F =ᵐ[μ] w := by
    obtain ⟨a⟩ := nonempty_of_neBot (l : Filter α)
    refine ⟨fun x => max (-C) (min C (w x)), ⟨measurable_const.max (measurable_const.min (Lp.stronglyMeasurable w).measurable), fun x => ?_⟩, ?_⟩
    · simp [abs_le, (abs_nonneg _).trans ((b a).le x)]
    · filter_upwards [hi, lo] with x p q; simp [p, q]
  refine ⟨F, B, fun ψ h => ?_⟩
  refine Integrable.induction _ (fun c s m _ => ?_) (fun φ ψ _ i j p q => ?_) ?_ (fun φ ψ e _ p => ?_) h
  · simpa only [← Set.indicator_mul_right, integral_indicator m, integral_mul_const, integral_congr_ae (ae_restrict_of_ae e)] using (t s m).mul_const c
  · simpa only [Pi.add_apply, mul_add, integral_add (B.mul i) (B.mul j), fun a => integral_add ((b a).mul i) ((b a).mul j)] using p.add q
  · exact (LipschitzWith.uniformEquicontinuous _ _ fun a => (b a).lipschitz).equicontinuous.isClosed_setOfPred_tendsto B.lipschitz.continuous
  · have (f : X → ℝ) : ∫ x, f x * φ x ∂μ = ∫ x, f x * ψ x ∂μ := integral_congr_ae (.mul .rfl e)
    simpa only [this] using p

theorem exists_weak (μ : Measure X) [SigmaFinite μ] (l : Ultrafilter α) {f : α → X → ℝ} (b : ∀ a, Bdd C (f a)) :
    ∃ F, Bdd C F ∧ ∀ ψ, Integrable ψ μ → Tendsto (fun a => ∫ x, f a x * ψ x ∂μ) l (𝓝 (∫ x, F x * ψ x ∂μ)) := by
  obtain ⟨d, p, m, s⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have := isFiniteMeasure_withDensity s.ne_top
  obtain ⟨F, B, t⟩ := exists_weak_of_finite (μ.withDensity fun x => d x) l b
  have n x : (d x : ℝ) ≠ 0 := by simpa using (p x).ne'
  refine ⟨F, B, fun ψ i => ?_⟩
  specialize t fun x => ψ x / d x
  simp only [integrable_withDensity_iff_integrable_smul m, integral_withDensity_eq_integral_smul m, NNReal.smul_def, smul_eq_mul,
    fun x => mul_left_comm (d x : ℝ), fun x y => mul_div_cancel₀ y (n x)] at t
  exact t i

variable [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]

theorem tendsto_translate (i : Integrable ψ μ) {T : X → X → X} (c : Continuous T.uncurry) (m : ∀ a, MeasurePreserving (T a) μ μ) (b) :
    Tendsto (fun a => ∫ x, |ψ (T a x) - ψ (T b x)| ∂μ) (𝓝 b) (𝓝 0) := by
  have := (continuous_const (y := i.toL1)).compMeasurePreservingLp (ContinuousMap.curry ⟨_, c⟩).continuous m ENNReal.one_ne_top
  refine (tendsto_iff_dist_tendsto_zero.1 (this.tendsto b)).congr fun a => ?_
  have e a := (Lp.coeFn_compMeasurePreserving i.toL1 (m a)).trans ((m a).quasiMeasurePreserving.ae_eq_comp i.coeFn_toL1)
  rw [L1.dist_eq_integral_dist]
  exact integral_congr_ae ((e a).comp₂ dist (e b))

theorem eventually_convolution (i : Integrable ψ μ) (C) (b : X) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ a in 𝓝 b, ∀ f, Bdd C f → dist (∫ x, f (a * x) * ψ x ∂μ) (∫ x, f (b * x) * ψ x ∂μ) < ε := by
  have := (tendsto_translate i (T := fun a x => a⁻¹ * x) (by fun_prop) (fun _ => measurePreserving_mul_left ..) b).const_mul C
  filter_upwards [this.eventually_lt_const (u := ε) (by simpa)] with a h f B
  have e a : ∫ x, f (a * x) * ψ x ∂μ = ∫ x, f x * ψ (a⁻¹ * x) ∂μ := by simpa using integral_mul_left_eq_self (μ := μ) (fun x => f x * ψ (a⁻¹ * x)) a
  rw [e, e]
  exact (B.dist_le (i.comp_mul_left _) (i.comp_mul_left _)).trans_lt h

theorem Bdd.continuous_convolution (b : Bdd C f) (i : Integrable ψ μ) : Continuous fun a => ∫ x, f (a * x) * ψ x ∂μ :=
  Metric.continuous_iff'.2 fun a _ p => (eventually_convolution i C a p).mono fun _ h => h f b

theorem tendsto_right [μ.IsMulRightInvariant] (i : Integrable ψ μ) (b) : Tendsto (fun a => ∫ x, |ψ (x * a) - ψ (x * b)| ∂μ) (𝓝 b) (𝓝 0) :=
  tendsto_translate i (T := fun a x => x * a) (by fun_prop) (fun _ => measurePreserving_mul_right ..) b

theorem weak_translate [μ.IsMulRightInvariant] {l : Filter α} {f : α → X → ℝ} {F : X → ℝ} (b : ∀ a, Bdd C (f a))
    (w : ∀ ψ, Integrable ψ μ → Tendsto (fun a => ∫ x, f a x * ψ x ∂μ) l (𝓝 (∫ x, F x * ψ x ∂μ))) {u : α → X} {v} (t : Tendsto u l (𝓝 v))
    (i : Integrable ψ μ) : Tendsto (fun a => ∫ x, f a (x * u a) * ψ x ∂μ) l (𝓝 (∫ x, F (x * v) * ψ x ∂μ)) := by
  have e (f : X → ℝ) a : ∫ x, f (x * a) * ψ x ∂μ = ∫ x, f x * ψ (x * a⁻¹) ∂μ := by
    simpa using integral_mul_right_eq_self (μ := μ) (fun x => f x * ψ (x * a⁻¹)) a
  simp only [e]
  refine (w _ (i.comp_mul_right v⁻¹)).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun a => (dist_comm ..).trans_le ((b a).dist_le (i.comp_mul_right _) (i.comp_mul_right _))) ?_)
  simpa using ((tendsto_right i v⁻¹).comp t.inv).const_mul C

theorem Bdd.tendsto_right [T2Space X] [μ.IsMulRightInvariant] (b : Bdd C f) {s : Set X} (m : MeasurableSet s) (c : IsCompact (closure s)) :
    Tendsto (fun a => ∫ x in s, |f (x * a) - f x| ∂μ) (𝓝 1) (𝓝 0) := by
  obtain ⟨V, k, n⟩ := exists_compact_mem_nhds (1 : X)
  obtain ⟨ψ, i, e⟩ : ∃ ψ, Integrable ψ μ ∧ ∀ x ∈ s, ∀ a ∈ V, ψ (x * a) = f (x * a) :=
    have := isFiniteMeasure_restrict.2 ((c.mul k).measure_ne_top (μ := μ))
    ⟨_, (integrable_indicator_iff (c.mul k).measurableSet).2 b.integrable, fun x p a q => Set.indicator_of_mem (Set.mul_mem_mul (subset_closure p) q) _⟩
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ (Howe.tendsto_right i 1)
  filter_upwards [n] with a h
  refine le_trans (setIntegral_congr_fun m fun x p => ?_).le
    (setIntegral_le_integral ((i.comp_mul_right a).sub (i.comp_mul_right 1)).abs (ae_of_all _ fun _ => abs_nonneg _))
  simp only [Pi.sub_apply, e x p a h, e x p 1 (mem_of_mem_nhds n)]
  rw [mul_one]

end SteinbergRankThree.Howe
