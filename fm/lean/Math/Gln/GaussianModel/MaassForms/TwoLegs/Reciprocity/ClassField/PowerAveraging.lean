import Gln.GaussianModel.Foundations.Flow.HaarVolume
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations Filter Topology MeasureTheory

theorem tendsto_mean {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {y : G} (iso : Isometry (y * ·)) (dense : DenseRange (y ^ · : ℤ → G)) {f : G → ℝ} (c : Continuous f) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ .range n, f (y ^ j)) atTop (𝓝 (∫ g, f g ∂μ)) := by
  let a := birkhoffAverage ℝ (y * ·) f
  have eq n g : a n g = (n : ℝ)⁻¹ * ∑ j ∈ .range n, f (y ^ j * g) := by simp [a, birkhoffAverage, birkhoffSum]
  have bdd := (isCompact_range c).isBounded
  have equi := uniformEquicontinuous_birkhoffAverage ℝ iso.lipschitzWith (CompactSpace.uniformContinuous_of_continuous c)
  have pow (k : ℕ) : Tendsto (fun n => a n (y ^ k) - a n 1) atTop (𝓝 0) := by
    induction k with
    | zero => simp
    | succ k h => simpa [pow_succ', a] using (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ bdd (y * ·) (y ^ k)).add h
  have all g : Tendsto (fun n => a n g - a n 1) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε e => by
    obtain ⟨δ, d, h⟩ := Metric.uniformEquicontinuous_iff.1 equi _ (half_pos e)
    obtain ⟨k, l⟩ := (denseRange_zpow_iff_pow.1 dense).exists_dist_lt g d
    refine (Metric.tendsto_nhds.1 (pow k) _ (half_pos e)).mono fun n m => (dist_triangle _ (a n (y ^ k) - a n 1) _).trans_lt ?_
    rw [dist_sub_right]; linarith [h _ _ l n]
  obtain ⟨C, p, le⟩ := bdd.exists_pos_norm_le
  have bound n g : ‖a n g‖ ≤ C := by
    rw [eq, norm_mul, norm_inv]
    exact inv_mul_le_of_le_mul₀ (norm_nonneg _) p.le ((norm_sum_le_of_le _ fun j _ => le _ ⟨_, rfl⟩).trans (by simp))
  have int {f : G → ℝ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have cont n : Continuous (a n) := (equi.uniformContinuous n).continuous
  have := (tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n g => a n g - a n 1) (fun _ => C + C) (fun n => by fun_prop) (integrable_const _)
    (fun n => .of_forall fun g => norm_sub_le_of_le (bound ..) (bound ..)) (.of_forall all)).const_sub (∫ g, f g ∂μ)
  rw [integral_zero, sub_zero] at this
  refine this.congr' ((eventually_ne_atTop 0).mono fun n z => ?_)
  beta_reduce
  rw [integral_sub (int (cont n)) (integrable_const _)]
  simp only [eq, integral_const_mul]
  rw [integral_finsetSum _ fun j _ => int (by fun_prop)]
  simp [integral_mul_left_eq_self, z]

theorem eq_one_of_mean {Y : Flow} (lie : Y.Lie) {f : Y → ℝ} (c : Continuous f) (one : f 1 = 0) (pos : ∀ y ≠ 1, 0 < f y) :
    ∃ δ > 0, ∀ y, Y.pos y = 0 → (∃ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ j ∈ .range n, f (y ^ j) ≤ δ) → y = 1 := by
  obtain ⟨V, o, small⟩ := lie
  obtain ⟨W, o, div⟩ := exists_nhds_split_inv o
  obtain ⟨δ, d, far⟩ := (Y.isCompact_ker.diff (isOpen_interior (s := W))).exists_forall_le' c.continuousOn (a := 0)
    fun y m => pos y fun e => m.2 (e ▸ mem_interior_iff_mem_nhds.2 o)
  refine ⟨δ / 3, by positivity, fun y p mean => ?_⟩
  let G := (Subgroup.zpowers y).topologicalClosure
  have le : G ≤ Y.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 p) Y.isCompact_ker.isClosed
  have : CompactSpace G := isCompact_iff_compactSpace.1 (Y.isCompact_ker.of_isClosed_subset isClosed_closure le)
  let μ : Measure G := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have m : y ∈ G := subset_closure (Subgroup.mem_zpowers y)
  have cont : Continuous fun g : G => f g := by fun_prop
  replace mean := le_of_tendsto_of_frequently (tendsto_mean μ (y := ⟨y, m⟩) (fun a b => isometry_mul_left y a.1 b.1)
    (Subtype.dense_iff.2 (closure_mono fun _ ⟨n, e⟩ => ⟨_, ⟨n, rfl⟩, e⟩)) cont) mean
  have most := (mul_meas_ge_le_integral_of_nonneg (μ := μ) (.of_forall fun g : G => (eq_or_ne g.1 1).elim (by simp +contextual [one]) (pos _ · |>.le))
    (cont.integrable_of_hasCompactSupport (.of_compactSpace _)) δ).trans mean
  refine (small G fun g k => ?_).le m
  obtain ⟨h, n⟩ := (Set.ne_univ_iff_exists_notMem ((⟨g, k⟩ * ·) ⁻¹' {g : G | δ ≤ f g} ∪ {g : G | δ ≤ f g})).1 fun e => by
    have := e ▸ measureReal_union_le (μ := μ) ..
    rw [probReal_univ, Measure.real, measure_preimage_mul, ← Measure.real] at this; nlinarith
  have near (g : G) (l : ¬δ ≤ f g) : g.1 ∈ W := interior_subset (by_contra fun n => l (far _ ⟨le g.2, n⟩))
  simpa using div _ (near _ (not_or.1 n).1) _ (near _ (not_or.1 n).2)

theorem measure_eventually_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : ℕ → Set α} {c} (h : ∀ n, μ (S n) ≤ c) : μ {v | ∀ᶠ n in atTop, v ∈ S n} ≤ c := by
  simp only [eventually_atTop, Set.ofPred_exists]
  rw [Monotone.measure_iUnion (s := fun a => {v | ∀ n, a ≤ n → v ∈ S n}) fun a b l v m n k => m n (l.trans k)]
  exact iSup_le fun n => le_trans (measure_mono fun v m => m n le_rfl) (h n)

end Maass.Legs.ReciprocityClassField.ClassField
