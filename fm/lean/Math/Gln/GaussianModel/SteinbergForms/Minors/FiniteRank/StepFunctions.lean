import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.AutomorphicKernel
import Gln.GaussianModel.SteinbergForms.Minors.Nets.IntersectionNumbers
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace SteinbergForms.Minors
open Function Filter Topology MeasureTheory Finset

variable {α κ : Type}

theorem tendsto_prod_sub {l : Filter α} {a b : κ → α → ℝ} (h : ∀ i, Tendsto (fun x => a i x - b i x) l (𝓝 0)) (k : ∀ i, ∃ C, ∀ x, |b i x| ≤ C) (s : Finset κ) :
    Tendsto (fun x => ∏ i ∈ s, a i x - ∏ i ∈ s, b i x) l (𝓝 0) := by
  choose C k using k
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s _ t =>
    convert (((h i).mul t).add (t.zero_mul_isBoundedUnder_le (g := b i) (isBoundedUnder_of ⟨_, k i⟩))).add ((h i).zero_mul_isBoundedUnder_le
      (g := fun x => ∏ i ∈ s, b i x) (isBoundedUnder_of ⟨∏ i ∈ s, C i, fun x => by simp only [comp, norm_prod]; gcongr; apply k⟩)) using 2 <;> simp only [prod_cons, mul_zero, add_zero]
    ring

theorem abs_prod_sub_le (a b : κ → ℝ) (s : Finset κ) : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∏ i ∈ s, (|b i| + |a i - b i|) - ∏ i ∈ s, |b i| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h =>
    simp only [prod_cons]
    grw [show ∀ a b x y : ℝ, a * x - b * y = (a - b) * (x - y) + b * (x - y) + (a - b) * y by intros; ring, abs_add_three, abs_mul, abs_mul, abs_mul, h, abs_prod]
    exact le_of_eq (by ring)

variable [Datum] [Fintype κ] {e f : LeafGroup → ℝ} {c : Set LeafGroup →₀ ℝ} {C : Set LeafGroup} {𝒮 : Set (Set LeafGroup)} {δ : ℝ} {k : (κ → LeafGroup) → ℝ}

theorem tendsto_integral_prod {f : ℕ → LeafGroup → ℝ} (a : ∀ i, Integrable (f i)) (b : Integrable e) (t : Tendsto (fun i => ∫ u, |f i u - e u|) atTop (𝓝 0))
    (meas : Measurable k) (le : ∃ C, ∀ u, |k u| ≤ C) : Tendsto (fun i => ∫ u, (∏ j, f i (u j)) * k u) atTop (𝓝 (∫ u, (∏ j, e (u j)) * k u)) := by
  obtain ⟨C, le⟩ := le
  have p {f : LeafGroup → ℝ} (h : Integrable f) : Integrable fun u : κ → LeafGroup => ∏ j, f (u j) := .fintype_prod fun _ => h
  have q {f : LeafGroup → ℝ} (h : Integrable f) := (p h).mul_bdd meas.aestronglyMeasurable (.of_forall le)
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun i => ?_)
    (by simpa using (((t.const_add (∫ u, |e u|)).pow (Fintype.card κ)).sub_const ((∫ u, |e u|) ^ Fintype.card κ)).mul_const C))
  have d := ((a i).sub' b).abs
  rw [← integral_sub (q (a i)) (q b), ← integral_add b.abs d, ← integral_fintype_prod_volume_eq_pow, ← integral_fintype_prod_volume_eq_pow,
    ← integral_sub (p (b.abs.fun_add d)) (p b.abs), ← integral_mul_const]
  exact norm_integral_le_of_norm_le (((p (b.abs.fun_add d)).sub' (p b.abs)).mul_const C) (.of_forall fun u => by
    rw [← sub_mul]; exact norm_mul_le_of_le (abs_prod_sub_le ..) (le u))

def steps (c : Set LeafGroup →₀ ℝ) (u : LeafGroup) : ℝ := ∑ U ∈ c.support, c U * U.indicator 1 u

section
variable (h : ∀ U ∈ c.support, IsOpen U ∧ IsCompact (closure U))
include h

theorem integrable_steps : Integrable (steps c) := integrable_finsetSum _ fun U m =>
  (((continuousOn_const.integrableOn_compact (h U m).2).mono_set subset_closure).integrable_indicator (h U m).1.measurableSet).const_mul _

theorem integral_steps (meas : Measurable k) (le : ∃ C, ∀ u, |k u| ≤ C) :
    ∫ u, (∏ i, steps c (u i)) * k u = ∑ᶠ U : κ → c.support, (∏ i, c (U i)) * ∫ u in .pi .univ fun i => (U i).1, k u := by
  classical
  obtain ⟨C, le⟩ := le
  have s (U : κ → c.support) := MeasurableSet.univ_pi fun i => (h _ (U i).2).1.measurableSet
  simp only [finsum_eq_sum_of_fintype, ← integral_indicator (s _), ← integral_const_mul]
  rw [← integral_finsetSum _ fun U _ => ((Measure.integrableOn_of_bounded (measure_ne_top_of_subset (Set.pi_mono fun _ _ => subset_closure)
    (isCompact_univ_pi fun i => (h _ (U i).2).2).measure_ne_top) meas.aestronglyMeasurable (.of_forall le)).integrable_indicator (s U)).const_mul _]
  simp only [steps, ← sum_coe_sort c.support, Fintype.prod_sum, prod_mul_distrib, sum_mul, Set.indicator_apply, Pi.one_apply, Fintype.prod_boole]
  simp

end

theorem kernel_steps (h : ∀ U ∈ c.support, IsCompact (closure U)) (g g') : kernel (steps c) g g' = ∑ U ∈ c.support, c U * kernel (U.indicator 1) g g' := by
  simp only [kernel, steps, mul_finsum]
  exact finsum_sum_comm _ _ fun U m => (finite_terms (ψ := U.indicator 1) (.intro (h U m) fun _ n => Set.indicator_of_notMem (mt (subset_closure ·) n) _) g g').subset
    fun _ => right_ne_zero_of_mul

theorem exists_steps_of (s : HasCompactSupport f) (p : 0 ≤ δ) (inter : InfClosed 𝒮) (h : ∀ x ∈ tsupport f, ∃ U ∈ 𝒮, U ∈ 𝓝 x ∧ ∀ u ∈ U, |f u - f x| ≤ δ) :
    ∃ c : Set LeafGroup →₀ ℝ, ↑c.support ⊆ 𝒮 ∧ ∀ u, |f u - steps c u| ≤ δ := by
  classical
  choose! U mem near l using h
  obtain ⟨t, sub, cover⟩ := s.isCompact.elim_nhds_subcover U near
  let V := Submodule.span ℝ ((·.indicator (1 : LeafGroup → ℝ)) '' 𝒮)
  obtain ⟨F, m, b⟩ : ∃ F ∈ V, ∀ u, f u = 0 ∨ u ∈ ⋃ x ∈ t, U x → |f u - F u| ≤ δ := by
    refine t.induction_on' ⟨0, zero_mem _, by simp +contextual [p]⟩ fun x _ m _ _ ⟨F, v, b⟩ => ?_
    have k : V ≤ V.comap (.mulLeft ℝ ((U x).indicator 1)) := Submodule.span_le.2 <| Set.forall_mem_image.2 fun _ q =>
      Submodule.subset_span ⟨_, inter (mem x (sub x m)) q, Set.inter_indicator_one⟩
    refine ⟨_, sub_mem (add_mem v (V.smul_mem (f x) (Submodule.subset_span ⟨_, mem x (sub x m), rfl⟩))) (Submodule.mem_comap.1 (k v)), fun u q => ?_⟩
    by_cases i : u ∈ U x
    · simpa [i] using l x (sub x m) u i
    · simpa [i] using b u (by simpa [i] using q)
  obtain ⟨c, k, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 m
  exact ⟨c, k, fun u => by simpa [steps, Finsupp.linearCombination_apply, Finsupp.sum] using b u ((em _).imp_right fun n => cover (subset_tsupport f n))⟩

theorem HasSmall.exists_near (h : HasSmall 𝒮) (b : Continuous f ∧ HasCompactSupport f) (l : tsupport f ⊆ interior C) (p : 0 < δ) :
    ∃ c : Set LeafGroup →₀ ℝ, (∀ U ∈ c.support, U ∈ 𝒮 ∧ IsOpen U ∧ U ⊆ C) ∧ ∀ u, |f u - steps c u| ≤ δ := by
  choose N near mem using h
  refine (exists_steps_of (𝒮 := {U | IsOpen U ∧ volume (frontier U) = 0 ∧ ∃ x, U ⊆ N x ∩ C}) b.2 p.le
    (fun _ a _ b => ⟨a.1.inter b.1, null_frontier_inter a.2.1 b.2.1, a.2.2.imp fun _ => Set.inter_subset_left.trans⟩) fun x m => ?_).imp
    fun c => .imp_left fun k U m => have ⟨o, z, x, s⟩ := k m; ⟨mem x U (fun _ m => (s m).1) o z, o, fun _ m => (s m).2⟩
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric LeafGroup
  obtain ⟨ε, q, s⟩ := (@Metric.mem_nhds_iff LeafGroup this ..).1
    (inter_mem (inter_mem (near x) (mem_interior_iff_mem_nhds.1 (l m))) (b.1.tendsto x (Metric.closedBall_mem_nhds _ p)))
  obtain ⟨r, m, z⟩ := exists_null_frontier_thickening volume {x} q
  replace s := (Metric.ball_subset_ball m.2.le).trans s
  exact ⟨Metric.ball x r, ⟨Metric.isOpen_ball, by simpa using z, x, fun _ m => (s m).1⟩, Metric.ball_mem_nhds x m.1, fun _ m => (s m).2⟩

theorem exists_steps {f : ℕ → LeafGroup → ℝ} {K : LeafGroup → LeafGroup → ℝ} (int : Integrable e) (bump : ∀ i, Continuous (f i) ∧ HasCompactSupport (f i))
    (near : Tendsto (fun i => ∫ u, |f i u - e u|) atTop (𝓝 0)) (lim : TendstoUniformly (fun i (g : LeafGroup × LeafGroup) => kernel (f i) g.1 g.2) (fun g => K g.1 g.2) atTop)
    (h : HasSmall 𝒮) : ∃ s : ℕ → Set LeafGroup →₀ ℝ, (∀ i, ∀ U ∈ (s i).support, U ∈ 𝒮 ∧ IsOpen U ∧ IsCompact (closure U)) ∧
      Tendsto (fun i => ∫ u, |steps (s i) u - e u|) atTop (𝓝 0) ∧
        Tendsto (fun x : ℕ × LeafGroup × LeafGroup => kernel (steps (s x.1)) x.2.1 x.2.2 - K x.2.1 x.2.2) (atTop.comap Prod.fst) (𝓝 0) := by
  choose s mem a b using fun i : ℕ => show ∃ s : Set LeafGroup →₀ ℝ, (∀ U ∈ s.support, U ∈ 𝒮 ∧ IsOpen U ∧ IsCompact (closure U)) ∧
      ∫ u, |f i u - steps s u| ≤ 1 / (i + 1) ∧ ∀ g g', |kernel (f i) g g' - kernel (steps s) g g'| ≤ 1 / (i + 1) by
    obtain ⟨C, c, sub⟩ := exists_compact_superset (bump i).2
    obtain ⟨N, le⟩ := exists_kernel_le c
    obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt (a := (1 / (i + 1) : ℝ)) (by positivity) (N ⊔ volume.real C)
    obtain ⟨s, mem, l⟩ := h.exists_near (bump i) sub p
    have y (u) (n : u ∉ C) : steps s u = 0 := sum_eq_zero fun U m => by simp [mt ((mem U m).2.2 ·) n]
    have z (u) (n : u ∉ C) : f i u - steps s u = 0 := by simp [y u n, image_eq_zero_of_notMem_tsupport (mt (interior_subset <| sub ·) n)]
    refine ⟨s, fun U m => (mem U m).imp_right (.imp_right c.closure_of_subset), ?_, fun g g' => ?_⟩
    · grw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) (by simpa), Real.le_norm_self (∫ _ in _, _),
        norm_setIntegral_le_of_norm_le_const (C := δ) c.measure_lt_top (by simp [l]), ← lt, ← le_sup_right, mul_comm]
    · grw [← kernel_sub (bump i).2 (.intro c y), le (ψ := f i - steps s) (support_subset_iff'.2 z) l, ← lt, ← le_sup_left]
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨s, mem, squeeze_zero (fun _ => by positivity) (fun i => ?_) (zero_add (0 : ℝ) ▸ t.add near), ?_⟩
  · have p := (bump i).1.integrable_of_hasCompactSupport (μ := volume) (bump i).2
    have q := integrable_steps fun U m => (mem i U m).2
    grw [← a, ← integral_add (p.sub' q).abs (p.sub' int).abs]
    exact integral_mono (q.sub' int).abs ((p.sub' q).abs.add (p.sub' int).abs) fun u => by simpa only [abs_sub_comm _ (f i u)] using abs_sub_le _ (f i u) _
  · replace lim : Tendsto (fun x : ℕ × LeafGroup × LeafGroup => kernel (f x.1) x.2.1 x.2.2 - K x.2.1 x.2.2) (atTop.comap Prod.fst) (𝓝 0) := Metric.tendsto_nhds.2 fun ε p =>
      ((Metric.tendstoUniformly_iff.1 lim ε p).comap _).mono fun x h => by simpa [Real.dist_eq, abs_sub_comm] using h x.2
    simpa using lim.sub (squeeze_zero_norm (fun x => b x.1 x.2.1 x.2.2) (t.comp tendsto_comap))

end SteinbergForms.Minors
