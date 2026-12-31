import Gln.GaussianModel.RationalPoints.Construction.Poincare.Moments
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.CellRanks

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open MeasureTheory Filter Topology
variable {Ω Ω₀ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : Measure Ω} {μ₀ : Measure Ω₀} {g : Ω → Chern} {η η' : Ω → ℝ} {ε ξ D : ℝ}
  {ν ν₀ : Measure Chern} {ν' : Measure ℝ}

structure Area where
  (a b c d : ℝ)
  (i j : Fin 2 × Fin 3)

def Area.at (q : Area) (n : ℝ) (r : Chern) (x : ℝ) : ℝ := (q.a * n ^ 2 + r q.i) * ((q.b + q.c * x) * n ^ 2 + q.d * r q.j)

theorem Area.continuous (q : Area) (n) : Continuous fun p : Chern × ℝ => q.at n p.1 p.2 := by unfold Area.at; fun_prop

structure Tame (μ : Measure Ω) (g : Ω → Chern) (η η' : Ω → ℝ) : Prop where
  finite : IsFiniteMeasure μ
  chern : Measurable g
  height : Measurable η
  other : Measurable η'
  memLp : MemLp g 2 μ
  integrable : Integrable η μ
  bounded : ∃ s ≥ 0, ∀ᵐ ω ∂μ, |η' ω| ≤ s

namespace Tame
variable (h : Tame μ g η η')
include h

theorem measurableSet (ε n) : MeasurableSet (good g η ε n) :=
  (measurableSet_le h.chern.norm measurable_const).inter (measurableSet_le h.height measurable_const)

theorem tendsto_bad (p : 0 < ε) : Tendsto (fun n : ℕ => ∫ ω in (good g η ε n)ᶜ, ((n : ℝ) ^ 2 + ‖g ω‖) ^ 2 ∂μ) atTop (𝓝 0) := by
  simp only [← integral_indicator (h.measurableSet ε _).compl]
  have i : Integrable (‖g ·‖ ^ 2) μ := h.memLp.norm.integrable_sq
  have := h.chern
  rw [← integral_zero Ω ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun ω => 2 * (‖g ω‖ ^ 2 + (‖g ω‖ ^ 2 / ε ^ 2 + |η ω| / ε)))
    (fun n => (Measurable.indicator (by fun_prop) (h.measurableSet ε n).compl).aestronglyMeasurable)
    ((i.add ((i.div_const _).add (h.integrable.abs.div_const _))).const_mul 2) (fun n => .of_forall fun ω => ?_) (.of_forall fun ω => ?_)
  · by_cases m : ω ∈ good g η ε n
    · rw [Set.indicator_of_notMem (by simpa), norm_zero]; positivity
    rw [Set.indicator_of_mem m, Real.norm_of_nonneg (sq_nonneg _)]
    suffices (n : ℝ) ^ 4 ≤ ‖g ω‖ ^ 2 / ε ^ 2 + |η ω| / ε by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - ‖g ω‖)]
    obtain m | m := not_and_or.1 m
    · refine le_add_of_le_of_nonneg ((le_div_iff₀ (by positivity)).2 ?_) (by positivity)
      linarith [pow_le_pow_left₀ (by positivity) (not_le.1 m).le 2]
    · exact le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀' p).2 ((not_le.1 m).le.trans (le_abs_self _)))
  · have t (j : ℕ) (z : j ≠ 0) (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ ε * n ^ j :=
      (((tendsto_pow_atTop z).comp tendsto_natCast_atTop_atTop).const_mul_atTop p).eventually_ge_atTop x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [t 2 (by simp) ‖g ω‖, t 4 (by simp) (η ω)] with n a b
    exact (Set.indicator_of_notMem (Set.notMem_compl_iff.2 (show ω ∈ good g η ε n from ⟨a, b⟩)) _).symm

theorem integrable_bound (x : ℝ) : Integrable (fun ω => (x + ‖g ω‖) ^ 2) μ := have := h.finite; ((memLp_const x).add h.memLp.norm).integrable_sq

theorem tendsto_of_le (p : 0 < ε) {f : ℕ → Ω → ℝ} {C : ℝ} (l : ∀ n, ∀ᵐ ω ∂μ, |f n ω| ≤ C * ((n : ℝ) ^ 2 + ‖g ω‖) ^ 2) :
    Tendsto (fun n => ∫ ω in (good g η ε n)ᶜ, f n ω ∂μ) atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => (norm_integral_le_of_norm_le ((h.integrable_bound _).const_mul C).restrict (ae_restrict_of_ae (l n))).trans_eq
    (integral_const_mul ..)) (by simpa using (h.tendsto_bad p).const_mul C)

theorem tendsto_rank (p : 0 < ε) : Tendsto (fun n : ℕ => μ.real (good g η ε n)ᶜ * n ^ 4) atTop (𝓝 0) := by
  refine (h.tendsto_of_le p (f := fun n _ => (n : ℝ) ^ 4) (C := 1) fun n => .of_forall fun ω => ?_).congr fun n => setIntegral_const _
  rw [abs_of_nonneg (by positivity)]; nlinarith [norm_nonneg (g ω), sq_nonneg (n : ℝ)]

theorem exists_bound (q : Area) : ∃ C, ∀ n : ℕ, ∀ᵐ ω ∂μ, |q.at n (g ω) (η' ω)| ≤ C * ((n : ℝ) ^ 2 + ‖g ω‖) ^ 2 := by
  obtain ⟨s, z, b⟩ := h.bounded
  refine ⟨(|q.a| + |1|) * (|q.b| + |q.c| * s + |q.d|), fun n => ?_⟩
  filter_upwards [b] with ω b
  have k {a a' : ℝ} (l : |a| ≤ a') (d i) : |a * n ^ 2 + d * g ω i| ≤ (a' + |d|) * (n ^ 2 + ‖g ω‖) := by
    have := (abs_nonneg a).trans l
    grw [abs_add_le, abs_mul, abs_mul, abs_sq, l, show |g ω i| ≤ ‖g ω‖ from norm_le_pi_norm (g ω) i]
    nlinarith [sq_nonneg (n : ℝ), norm_nonneg (g ω), abs_nonneg d]
  rw [Area.at, abs_mul, ← one_mul (g ω q.i)]
  grw [k le_rfl 1, k (show |q.b + q.c * η' ω| ≤ |q.b| + |q.c| * s by grw [abs_add_le, abs_mul, b])]
  apply le_of_eq; ring

theorem integrable_area (q : Area) (n : ℕ) : Integrable (fun ω => q.at n (g ω) (η' ω)) μ := (h.exists_bound q).elim fun C l =>
  ((h.integrable_bound _).const_mul C).mono' ((q.continuous n).measurable.comp (h.chern.prodMk h.other)).aestronglyMeasurable (l n)

theorem integral_area [SFinite ν] [SFinite ν'] (l : μ.map (fun ω => (g ω, η' ω)) = ν.prod ν') (q : Area) (n : ℕ) :
    ∫ ω, q.at n (g ω) (η' ω) ∂μ = ∫ x, ∫ r, q.at n r x ∂ν ∂ν' := by
  have j := (h.chern.prodMk h.other).aemeasurable (μ := μ)
  have i := (integrable_map_measure (q.continuous n).aestronglyMeasurable j).2 (h.integrable_area q n)
  rw [← integral_map j (q.continuous n).aestronglyMeasurable, l, integral_prod_symm _ (l ▸ i)]

theorem tendsto_area {γ η₀ η₀'} (h₀ : Tame μ₀ γ η₀ η₀') (m : Moments ν ν₀ D) [SFinite ν'] (l : μ.map (fun ω => (g ω, η' ω)) = ν.prod ν')
    (l₀ : μ₀.map (fun ω => (γ ω, η₀' ω)) = ν₀.prod ν') (p : 0 < ε) (q : Area) (apart : ¬(q.i.1 ≠ q.j.1 ∧ q.i.2 = q.j.2)) :
    Tendsto (fun n : ℕ => ∫ ω in good γ η₀ ε n, q.at n (γ ω) (η₀' ω) ∂μ₀ - ∫ ω in good g η ε n, q.at n (g ω) (η' ω) ∂μ) atTop (𝓝 0) := by
  have := m.prob; have := m.prob₀
  have t := (h.tendsto_of_le p (h.exists_bound q).choose_spec).sub (h₀.tendsto_of_le p (h₀.exists_bound q).choose_spec)
  refine (sub_zero (0 : ℝ) ▸ t).congr fun n => ?_
  have e (x) : ∫ r, q.at n r x ∂ν = ∫ r, q.at n r x ∂ν₀ := by
    have c : Gain ν ν₀ (fun _ => q.at n 0 x) 0 := ⟨by fun_prop, by fun_prop, by simp⟩
    refine ((((c.add ((m.one q.i).mul ((q.b + q.c * x) * n ^ 2))).add ((m.one q.j).mul (q.a * n ^ 2 * q.d))).add
      ((m.two q.i q.j).mul q.d)).congr (d' := 0) (fun g => ?_) (by rw [if_neg apart]; simp)).eq.trans (add_zero _)
    simp only [Area.at, Pi.zero_apply]; ring
  simp only [setIntegral_compl (h.measurableSet ε n) (h.integrable_area q n), setIntegral_compl (h₀.measurableSet ε n) (h₀.integrable_area q n),
    h.integral_area l, h₀.integral_area l₀, e]
  ring

theorem eventually_sum (q : Area) (ε) (n : ℕ) (p : 0 < ξ) : ∀ᶠ δ in 𝓝[>] 0, ∀ C : Cells ν δ, (∀ r ∈ C.rest, ε * n ^ 2 < ‖r‖) →
    |∑ r ∈ C.names, ∫ ω in good g η ε n ∩ g ⁻¹' C.cell r, q.at n r (η' ω) ∂μ - ∫ ω in good g η ε n, q.at n (g ω) (η' ω) ∂μ| ≤ ξ := by
  have := h.finite
  obtain ⟨s, -, b⟩ := h.bounded
  obtain ⟨ζ, z, small⟩ := exists_pos_mul_lt p (μ.real .univ)
  obtain ⟨δ₀, d, u⟩ := Metric.uniformContinuousOn_iff_le.1 (((isCompact_closedBall (0 : Chern) (ε * n ^ 2 + 1)).prod
    (isCompact_closedBall (0 : ℝ) s)).uniformContinuousOn_of_continuous (q.continuous n).continuousOn) ζ z
  filter_upwards [Ioc_mem_nhdsGT d, Ioc_mem_nhdsGT one_pos] with δ l l' C cover
  have m (r) := (h.measurableSet ε n).inter (h.chern (C.measurable r))
  have e : good g η ε n = ⋃ r ∈ C.names, good g η ε n ∩ g ⁻¹' C.cell r := by
    ext ω; simpa [and_left_comm] using fun a => C.notMem_rest.1 fun b => (cover _ b).not_ge a.1
  have near (r) (c : r ∈ C.names) : ∀ᵐ ω ∂μ.restrict (good g η ε n ∩ g ⁻¹' C.cell r), ‖q.at n r (η' ω) - q.at n (g ω) (η' ω)‖ ≤ ζ := by
    filter_upwards [ae_restrict_mem (m r), ae_restrict_of_ae b] with ω a b
    have := C.near r c _ a.2
    exact u (r, η' ω) ⟨mem_closedBall_zero_iff.2 (by linarith [norm_le_norm_add_norm_sub' r (g ω), dist_eq_norm r (g ω), a.1.1, l'.2]), by simpa⟩
      (g ω, η' ω) ⟨mem_closedBall_zero_iff.2 (by linarith [a.1.1]), by simpa⟩ (by simpa using this.trans l.2)
  conv_lhs => enter [1, 2]; rw [e]
  rw [integral_biUnion_finset _ (fun r _ => m r) (fun _ a _ b n => ((C.disjoint a b n).preimage g).mono inf_le_right inf_le_right)
    fun _ _ => (h.integrable_area q n).integrableOn, ← Finset.sum_sub_distrib]
  grw [← small.le, ← C.sum_le μ h.chern, Finset.sum_mul, Finset.abs_sum_le_sum_abs]
  refine Finset.sum_le_sum fun r c => ?_
  have i := (h.integrable_area q n).restrict (s := good g η ε n ∩ g ⁻¹' C.cell r)
  have j := Integrable.of_bound (((q.continuous n).measurable.comp ((measurable_const (a := r)).prodMk h.other)).aestronglyMeasurable.sub i.1) ζ (near r c)
  rw [← integral_sub (by simpa [Function.comp_def] using j.add i) i, mul_comm]
  refine (norm_integral_le_of_norm_le_const (near r c)).trans ?_
  rw [measureReal_restrict_apply_univ]; gcongr
  exacts [measure_ne_top _ _, Set.inter_subset_right]

end Tame
end GaussianFoundations.Points.Construction.Poincare
