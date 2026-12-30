import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Spectral.FiniteRankLimit
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Spectral

open Function Filter Topology MeasureTheory Submodule

variable [Datum] {f k : G → ℝ} {φ : Γ → ℝ} {c : Set G →₀ ℝ} {C W : Set G} {𝒮 : Set (Set G)} {δ : ℝ}

def step (c : Set G →₀ ℝ) (u : G) : ℝ := c.sum fun U a => a * U.indicator 1 u

theorem exists_step_of (s : HasCompactSupport f) (p : 0 ≤ δ) (inter : InfClosed 𝒮) (h : ∀ x ∈ tsupport f, ∃ U ∈ 𝒮, U ∈ 𝓝 x ∧ ∀ u ∈ U, |f u - f x| ≤ δ) :
    ∃ c : Set G →₀ ℝ, ↑c.support ⊆ 𝒮 ∧ ∀ u, |f u - step c u| ≤ δ := by
  classical
  choose! U mem near l using h
  obtain ⟨t, sub, cover⟩ := s.isCompact.elim_nhds_subcover U near
  let V := span ℝ ((·.indicator (1 : G → ℝ)) '' 𝒮)
  obtain ⟨F, m, b⟩ : ∃ F ∈ V, ∀ u, f u = 0 ∨ u ∈ ⋃ x ∈ t, U x → |f u - F u| ≤ δ := by
    refine t.induction_on' ⟨0, zero_mem _, by simp +contextual [p]⟩ fun x _ m _ _ ⟨F, v, b⟩ => ?_
    have k : V ≤ V.comap (.mulLeft ℝ ((U x).indicator 1)) := span_le.2 <| Set.forall_mem_image.2 fun _ q =>
      subset_span ⟨_, inter (mem x (sub x m)) q, Set.inter_indicator_one⟩
    refine ⟨_, sub_mem (add_mem v (V.smul_mem (f x) (subset_span ⟨_, mem x (sub x m), rfl⟩))) (mem_comap.1 (k v)), fun u q => ?_⟩
    by_cases i : u ∈ U x
    · simpa [i] using l x (sub x m) u i
    · simpa [i] using b u (by simpa [i] using q)
  obtain ⟨c, k, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 m
  exact ⟨c, k, fun u => by simpa [step, Finsupp.linearCombination_apply, Finsupp.sum] using b u ((em _).imp_right fun n => cover (subset_tsupport f n))⟩

theorem IsBump.exists_step (b : IsBump f) (h : HasSmall 𝒮) (l : tsupport f ⊆ interior C) (p : 0 < δ) :
    ∃ c : Set G →₀ ℝ, (∀ U ∈ c.support, U ∈ 𝒮 ∧ IsOpen U ∧ U ⊆ C) ∧ ∀ u, |f u - step c u| ≤ δ := by
  choose N near mem using h
  refine (exists_step_of (𝒮 := {U | IsOpen U ∧ volume (frontier U) = 0 ∧ ∃ x, U ⊆ N x ∩ C}) b.2 p.le
    (fun _ a _ b => ⟨a.1.inter b.1, null_frontier_inter a.2.1 b.2.1, a.2.2.imp fun _ => Set.inter_subset_left.trans⟩) fun x m => ?_).imp
    fun c => .imp_left fun k U m => have ⟨o, z, x, s⟩ := k m; ⟨mem x U (fun _ m => (s m).1) o z, o, fun _ m => (s m).2⟩
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  obtain ⟨ε, q, s⟩ := (@Metric.mem_nhds_iff G this ..).1
    (inter_mem (inter_mem (near x) (mem_interior_iff_mem_nhds.1 (l m))) (b.1.tendsto x (Metric.closedBall_mem_nhds _ p)))
  obtain ⟨r, m, z⟩ := exists_null_frontier_thickening volume {x} q
  replace s := (Metric.ball_subset_ball m.2.le).trans s
  exact ⟨Metric.ball x r, ⟨Metric.isOpen_ball, by simpa using z, x, fun _ m => (s m).1⟩, Metric.ball_mem_nhds x m.1, fun _ m => (s m).2⟩

theorem support_step (h : ∀ U ∈ c.support, U ⊆ C) : support (step c) ⊆ C :=
  support_subset_iff'.2 fun _ n => Finset.sum_eq_zero fun U m => by simp [mt (h U m ·) n]

variable (h : ∀ U ∈ c.support, IsOpen U ∧ IsCompact (closure U))
include h

theorem series_step (l : IsLocal φ) (g) : (c.sum fun U a => a * series (U.indicator 1) φ g) = series (step c) φ g := by
  simp only [series_eq, step, Finsupp.sum, Finset.sum_mul, mul_finsum, mul_assoc]
  exact sum_finsum_comm _ _ fun U m => (l.finite_terms (compact_indicator (h U m).2) g).subset fun _ => right_ne_zero_of_mul

theorem integral_step (d : Continuous k) : Integrable (fun u => step c u * k u) ∧ (c.sum fun U a => a * ∫ u in U, k u) = ∫ u, step c u * k u := by
  have i (U m) := (((d.continuousOn.integrableOn_compact (μ := volume) (h U m).2).mono_set subset_closure).integrable_indicator (h U m).1.measurableSet).const_mul (c U)
  simp only [step, Finsupp.sum, Finset.sum_mul, mul_assoc, ← Set.indicator_mul_left, Pi.one_apply, one_mul]
  refine ⟨integrable_finsetSum _ i, .trans (Finset.sum_congr rfl fun U m => ?_) (integral_finsetSum _ i).symm⟩
  rw [integral_const_mul, integral_indicator (h U m).1.measurableSet]

end SteinbergRankThree.Picard.Minors.Spectral
