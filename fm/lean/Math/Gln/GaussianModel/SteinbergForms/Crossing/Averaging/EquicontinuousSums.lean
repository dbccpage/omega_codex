import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity

namespace SteinbergForms.Crossing
open Filter Topology MeasureTheory

variable {G X : Type*} [TopologicalSpace G] [TopologicalSpace.PseudoMetrizableSpace G] [SecondCountableTopology G] [Nonempty G] [MeasureSpace G] [BorelSpace G]

theorem exists_quadrature {e : G → ℝ} (int : Integrable e) {h : X → G → ℝ} (c : Equicontinuous h) {B} (b : ∀ x g, |h x g| ≤ B) {ε} (p : 0 < ε) :
    ∃ (s : Finset G) (w : G → ℝ), ∀ x, |∑ g ∈ s, w g * h x g - ∫ g, e g * h x g| ≤ ε := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  let H (g) : BoundedContinuousFunction X ℝ := .ofNormedAddCommGroupDiscrete (h · g) B (b · g)
  replace c : Continuous H := Metric.continuous_iff'.2 fun g δ p => (Metric.equicontinuousAt_iff_right.1 (c g) _ (half_pos p)).mono fun _ k =>
    ((BoundedContinuousFunction.dist_le (half_pos p).le).2 fun x => (dist_comm ..).trans_le (k x).le).trans_lt (half_lt_self p)
  have n (g) : ‖H g‖ ≤ |B| := (BoundedContinuousFunction.norm_le (abs_nonneg B)).2 fun x => (b x g).trans (le_abs_self B)
  let s := SimpleFunc.approxOn (id : G → G) measurable_id .univ Classical.ofNonempty trivial
  have m (k) := ((s k).map H).aestronglyMeasurable (μ := volume)
  obtain ⟨k, l⟩ := ((tendsto_integral_of_dominated_convergence (F := fun k g => e g • H (s k g)) _ (fun k => int.1.smul (m k)) (int.norm.mul_const |B|)
    (fun _ => .of_forall fun _ => by grw [norm_smul, n]) (.of_forall fun g => ((c.tendsto g).comp (SimpleFunc.tendsto_approxOn _ _ (by simp))).const_smul _)).eventually
      (Metric.closedBall_mem_nhds _ p)).exists
  refine ⟨(s k).range, fun g => ∫ u in s k ⁻¹' {g}, e u, fun x => le_trans (le_of_eq ?_) ((BoundedContinuousFunction.dist_coe_le_dist x).trans l)⟩
  have ev {f : G → G} (m : AEStronglyMeasurable (H <| f ·)) : ∫ g, e g * h x (f g) = (∫ g, e g • H (f g)) x :=
    (BoundedContinuousFunction.evalCLM ℝ x).integral_comp_comm (int.smul_bdd |B| m (.of_forall fun g => n (f g)))
  rw [Real.dist_eq]
  refine congrArg _ (congrArg₂ _ (.trans ?_ (ev (f := s k) (m k))) (ev (f := fun g => g) c.aestronglyMeasurable))
  simp only [← integral_indicator ((s k).measurableSet_fiber _), ← integral_mul_const]
  rw [← integral_finsetSum _ fun g _ => (int.indicator ((s k).measurableSet_fiber g)).mul_const _]
  classical simp [Set.indicator_apply]

theorem eq_zero_of_means {I M : Type} {l : Filter I} [l.NeBot] {m : Filter M} [m.NeBot] [Nonempty X] {e : G → ℝ} (int : Integrable e) {f : I → X → G → ℝ}
    {s : I × M → X → G → ℝ} {h : (I → X) → G → ℝ} {B a} (lim : ∀ x g, Tendsto (fun i => f i (x i) g) l (𝓝 (h x g))) (c : Equicontinuous h) (b : ∀ x g, |h x g| ≤ B)
    (same : ∀ x, ∫ g, e g * h x g = a) (zero : ∀ (x : I → X) g, Tendsto (fun j => s j (x j.1) g) (l.curry m) (𝓝 0))
    (mix : ∀ S : Finset G, ∃ (α : I → Type) (_ : ∀ i, Fintype (α i)) (r : ∀ i, α i → ℝ) (x : ∀ i, α i → X), (∀ i, 0 ≤ r i ∧ ∑ k, r i k = 1) ∧
      ∀ g ∈ S, Tendsto (fun j : I × M => ∑ k, r j.1 k * (f j.1 (x j.1 k) g - s j (x j.1 k) g)) (l.curry m) (𝓝 0)) : a = 0 := by
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨S, w, near⟩ := exists_quadrature int c b (ε := ε / 3) (by positivity)
  obtain ⟨α, _, r, x, one, t⟩ := mix S
  have each : ∀ᶠ i in l, ∀ x, ∀ᶠ j in m, dist (∑ g ∈ S, w g * (f i x g - s (i, j) x g)) a ≤ ε / 2 := by
    have (P : X → Prop) : ∃ x, P x → ∀ y, P y := (em (∀ y, P y)).elim (fun h => ⟨Classical.ofNonempty, fun _ => h⟩) fun h => (not_forall.1 h).imp fun _ n k => (n k).elim
    choose x k using fun i => this fun x => ∀ᶠ j in m, dist (∑ g ∈ S, w g * (f i x g - s (i, j) x g)) a ≤ ε / 2
    exact (eventually_curry_iff.1 (((tendsto_finsetSum S fun g _ => (((lim x g).comp (tendsto_fst.mono_left curry_le_prod)).sub (zero x g)).const_mul (w g)).dist
      (tendsto_const_nhds (x := a))).eventually_le_const (u := ε / 2) (by simp only [sub_zero, Real.dist_eq, ← same x]; linarith [near x]))).mono k
  obtain ⟨i, k⟩ := (each.and (eventually_curry_iff.1 ((tendsto_finsetSum S fun g m => (t g m).const_mul (w g)).eventually_mem (Metric.closedBall_mem_nhds _ (half_pos p))))).exists
  obtain ⟨j, u, v⟩ := ((eventually_all.2 fun e => k.1 (x i e)).and k.2).exists
  replace u := (convex_closedBall a _).sum_mem (fun k _ => (one i).1 k) (one i).2 fun k _ => u k
  simp only [smul_eq_mul, Finset.mul_sum, mul_zero, Finset.sum_const_zero, Finset.sum_comm (s := S), mul_left_comm (w _)] at u v
  exact (dist_triangle_left ..).trans ((add_le_add u v).trans_eq (add_halves ε))

end SteinbergForms.Crossing
