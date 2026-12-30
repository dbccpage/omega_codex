import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.SlopeLawConvolution
open MeasureTheory Filter Topology
variable {μ ν : Measure ℝ}

structure IsLaw (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  integrable : Integrable (fun σ => σ) μ

def upper (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ σ, max (σ + t) 0 ∂μ
def lower (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ σ, max (-σ - t) 0 ∂μ

theorem upper_nonneg (t) : 0 ≤ upper μ t := integral_nonneg fun _ => le_max_right ..
theorem lower_nonneg (t) : 0 ≤ lower μ t := integral_nonneg fun _ => le_max_right ..

theorem conv_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f g h : ℝ → ℝ} (c : Continuous f) (p : ∀ x, 0 ≤ f x) (i : Integrable g μ) (j : Integrable h ν)
    (l : ∀ x y, f (x + y) ≤ g x + h y) :
    Integrable f (μ ∗ ν) ∧ ∫ x, f x ∂(μ ∗ ν) ≤ ν.real .univ * (∫ x, g x ∂μ) + μ.real .univ * ∫ y, h y ∂ν := by
  have s : Integrable (fun z : ℝ × ℝ => g z.1 + h z.2) (μ.prod ν) := (i.comp_fst ν).add (j.comp_snd μ)
  have m : Integrable (fun z : ℝ × ℝ => f (z.1 + z.2)) (μ.prod ν) :=
    s.mono' (by fun_prop) (.of_forall fun z => by simpa [abs_of_nonneg (p _)] using l z.1 z.2)
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).2 m, ?_⟩
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  refine (integral_mono m s fun z => l z.1 z.2).trans_eq ?_
  rw [integral_add (i.comp_fst ν) (j.comp_snd μ), integral_fun_fst, integral_fun_snd]; rfl

theorem conv_univ [IsFiniteMeasure μ] [IsFiniteMeasure ν] : (μ ∗ ν).real .univ = μ.real .univ * ν.real .univ := by
  simpa using integral_conv (μ := μ) (ν := ν) (integrable_const (1 : ℝ))

theorem conv_sq [IsFiniteMeasure μ] [IsFiniteMeasure ν] (i : MemLp (fun σ => σ) 2 μ) (j : MemLp (fun σ => σ) 2 ν) (a b : ℝ) :
    Integrable (fun σ => (σ - (a + b)) ^ 2) (μ ∗ ν) ∧
      ∫ σ, (σ - (a + b)) ^ 2 ∂(μ ∗ ν) ≤ ν.real .univ * (2 * ∫ σ, (σ - a) ^ 2 ∂μ) + μ.real .univ * (2 * ∫ σ, (σ - b) ^ 2 ∂ν) := by
  simpa only [integral_const_mul] using conv_le (f := fun σ => (σ - (a + b)) ^ 2) (g := fun σ => 2 * (σ - a) ^ 2) (h := fun σ => 2 * (σ - b) ^ 2)
    (by fun_prop) (fun _ => sq_nonneg _) ((i.sub (memLp_const a)).integrable_sq.const_mul 2) ((j.sub (memLp_const b)).integrable_sq.const_mul 2)
    fun x y => by nlinarith [sq_nonneg (x - a - (y - b))]

theorem memLp_conv [IsFiniteMeasure μ] [IsFiniteMeasure ν] (i : MemLp (fun σ => σ) 2 μ) (j : MemLp (fun σ => σ) 2 ν) : MemLp (fun σ => σ) 2 (μ ∗ ν) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa using (conv_sq i j 0 0).1)

namespace IsLaw
variable (m : IsLaw μ) (n : IsLaw ν) (s t : ℝ)
include m

theorem integrable_upper : Integrable (fun σ => max (σ + t) 0) μ := have := m.1; (m.2.add (integrable_const t)).pos_part
theorem integrable_lower : Integrable (fun σ => max (-σ - t) 0) μ := have := m.1; (m.2.neg.sub (integrable_const t)).pos_part

theorem lipschitz : |upper μ s - upper μ t| ≤ μ.real .univ * |s - t| := by
  have := m.1
  rw [upper, upper, ← integral_sub (m.integrable_upper s) (m.integrable_upper t), mul_comm]
  exact norm_integral_le_of_norm_le_const (f := fun σ => max (σ + s) 0 - max (σ + t) 0)
    (.of_forall fun σ => (abs_max_sub_max_le_abs ..).trans (by simp))

include n

theorem conv : IsLaw (μ ∗ ν) := have := m.1; have := n.1
  ⟨inferInstance, (integrable_norm_iff (by fun_prop)).1 (conv_le continuous_norm norm_nonneg m.2.norm n.2.norm norm_add_le).1⟩

theorem upper_le : upper (μ ∗ ν) (s + t) ≤ ν.real .univ * upper μ s + μ.real .univ * upper ν t := have := m.1; have := n.1
  (conv_le (by fun_prop) (fun _ => le_max_right ..) (m.integrable_upper s) (n.integrable_upper t) (by grind)).2

theorem lower_le : lower (μ ∗ ν) (s + t) ≤ ν.real .univ * lower μ s + μ.real .univ * lower ν t := have := m.1; have := n.1
  (conv_le (by fun_prop) (fun _ => le_max_right ..) (m.integrable_lower s) (n.integrable_lower t) (by grind)).2

theorem upper_conv : Integrable (fun σ => upper ν (σ + t)) μ ∧ upper (μ ∗ ν) t = ∫ σ, upper ν (σ + t) ∂μ := by
  have := m.1; have := n.1
  have i := (m.conv n).integrable_upper t
  have j := ((integrable_map_measure (by fun_prop) (by fun_prop)).1 i).integral_prod_left
  exact ⟨by simpa [upper, add_assoc, add_left_comm] using j, by simpa [upper, add_assoc, add_left_comm] using integral_conv i⟩

end IsLaw

variable {I : Type*} {l : Filter I} {m n : I → Measure ℝ}

structure Converges (l : Filter I) (m : I → Measure ℝ) (μ : Measure ℝ) : Prop where
  term (i) : IsLaw (m i)
  law : IsLaw μ
  mass : Tendsto (fun i => (m i).real .univ) l (𝓝 (μ.real .univ))
  upper (t) : Tendsto (fun i => upper (m i) t) l (𝓝 (upper μ t))
  lower (t) : Tendsto (fun i => lower (m i) t) l (𝓝 (lower μ t))

theorem IsLaw.tendsto_tails (h : IsLaw μ) (t : ℝ) : Tendsto (fun T => upper μ (t - T) + lower μ (t + T)) atTop (𝓝 0) := by
  simp only [upper, lower, ← integral_add (h.integrable_upper _) (h.integrable_lower _)]
  simpa using tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := fun T σ => max (σ + (t - T)) 0 + max (-σ - (t + T)) 0) (f := fun _ => 0) _
    (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono fun T p => .of_forall fun σ => by simp only [Real.norm_eq_abs, Pi.add_apply]; grind)
    ((h.integrable_upper t).add (h.integrable_lower t))
    (.of_forall fun σ => tendsto_const_nhds.congr' ((eventually_ge_atTop |σ + t|).mono fun T p => by grind))

theorem Converges.uniform (h : Converges l n ν) {T ε : ℝ} (t : 0 ≤ T) (p : 0 < ε) :
    ∀ᶠ i in l, ∀ s, |SlopeLawConvolution.upper (n i) s - SlopeLawConvolution.upper ν s| ≤ (2 * ν.real .univ + 2) * (ε + (max (s - T) 0 + max (-s - T) 0)) := by
  obtain ⟨A, -, f, c⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := -T) (b := T)) p
  filter_upwards [h.mass.eventually_le_const (lt_add_one _), f.eventually_all.2 fun a _ => Metric.tendsto_nhds.1 (h.upper a) ε p] with i b e s
  obtain ⟨a, m, d⟩ := Set.mem_iUnion₂.1 (@c (max (-T) (min s T)) ⟨by grind, by grind⟩)
  have d : |s - a| ≤ ε + (max (s - T) 0 + max (-s - T) 0) := by rw [Metric.mem_ball, Real.dist_eq] at d; grind
  have h₁ := abs_le.1 (((h.term i).lipschitz s a).trans (mul_le_mul b d (abs_nonneg _) (by positivity)))
  have h₂ := abs_le.1 ((h.law.lipschitz s a).trans (mul_le_mul_of_nonneg_left d (by positivity)))
  have h₃ := abs_lt.1 (e a m)
  exact abs_le.2 ⟨by linarith [le_max_right (s - T) 0, le_max_right (-s - T) 0], by linarith [le_max_right (s - T) 0, le_max_right (-s - T) 0]⟩

theorem Converges.tendsto_sub (g : Converges l m μ) (h : Converges l n ν) (t : ℝ) :
    Tendsto (fun i => SlopeLawConvolution.upper (m i ∗ n i) t - SlopeLawConvolution.upper (m i ∗ ν) t) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun δ p => ?_
  obtain ⟨η, q, b⟩ := exists_pos_mul_lt p (2 * ν.real .univ + 2)
  obtain ⟨ε, r, b'⟩ := exists_pos_mul_lt (half_pos q) (μ.real .univ)
  obtain ⟨T, z, s⟩ := ((eventually_ge_atTop 0).and ((g.law.tendsto_tails t).eventually_lt_const (half_pos q))).exists
  filter_upwards [h.uniform z r, ((g.mass.mul_const ε).add ((g.upper (t - T)).add (g.lower (t + T)))).eventually_le_const (u := η) (by linarith)] with i u e
  have := (g.term i).1
  obtain ⟨i₁, e₁⟩ := (g.term i).upper_conv (h.term i) t
  obtain ⟨i₂, e₂⟩ := (g.term i).upper_conv h.law t
  have j₁ := (g.term i).integrable_upper (t - T)
  have j₂ := (g.term i).integrable_lower (t + T)
  rw [dist_zero_right, e₁, e₂, ← integral_sub i₁ i₂]
  refine (norm_integral_le_of_norm_le (g := fun σ => (2 * ν.real .univ + 2) * (ε + (max (σ + (t - T)) 0 + max (-σ - (t + T)) 0)))
    (((integrable_const ε).add (j₁.add j₂)).const_mul _) (.of_forall fun σ => (u _).trans_eq (by ring_nf))).trans_lt (lt_of_le_of_lt ?_ b)
  rw [integral_const_mul, integral_add (integrable_const ε) (by exact j₁.add j₂), integral_add j₁ j₂, integral_const]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem Converges.conv (g : Converges l m μ) (h : Converges l n ν) (t : ℝ) : Tendsto (fun i => SlopeLawConvolution.upper (m i ∗ n i) t) l (𝓝 (SlopeLawConvolution.upper (μ ∗ ν) t)) := by
  have := g.law.1; have := h.law.1; have := fun i => (g.term i).1
  have c : Converges l (fun _ => ν) ν := ⟨fun _ => h.law, h.law, tendsto_const_nhds, fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds⟩
  simpa [Measure.conv_comm ν] using ((g.tendsto_sub h t).add (c.tendsto_sub g t)).add_const (SlopeLawConvolution.upper (μ ∗ ν) t)

end GaussianFoundations.Points.Construction.Flat.SlopeLawConvolution
