import Gln.GaussianModel.Foundations.Ultralimits.Diagonal
import Mathlib.Analysis.InnerProductSpace.Continuous

namespace RankTwoForms.Hybrid.EigenvalueCorrelation.LosTheorem
open GaussianFoundations Filter Topology
open scoped RealInnerProductSpace

variable {I H K : Type} {l : Filter I} {E F : I → Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  {P : Set (H × ∀ i, E i)} {V : H} {s : ∀ i, E i}

variable (l) in
def Near (P : Set (H × ∀ i, E i)) (V : H) (s : ∀ i, E i) : Prop := ∀ ε > 0, ∃ p ∈ Submodule.span ℝ P, dist V p.1 < ε ∧ ∀ᶠ i in l, dist (s i) (p.2 i) < ε

theorem tendsto_span {f : ∀ i, E i →ₗᵢ[ℝ] F i} {g : H →ₗᵢ[ℝ] K} {w : ∀ i, F i} {W p} (m : p ∈ Submodule.span ℝ P)
    (h : ∀ p ∈ P, Tendsto (fun i => ⟪f i (p.2 i), w i⟫) l (𝓝 ⟪g p.1, W⟫)) : Tendsto (fun i => ⟪w i, f i (p.2 i)⟫) l (𝓝 ⟪W, g p.1⟫) := by
  induction m using Submodule.span_induction with
  | mem p m => simpa only [real_inner_comm] using h p m
  | zero => simpa using tendsto_const_nhds
  | add _ _ _ _ a b => simpa [inner_add_right] using a.add b
  | smul t _ _ a => simpa [inner_smul_right] using a.const_mul t

theorem Near.tendsto {f : ∀ i, E i →ₗᵢ[ℝ] F i} {g : H →ₗᵢ[ℝ] K} {w : ∀ i, F i} {W C} (n : Near l P V s) (b : ∀ᶠ i in l, ‖w i‖ ≤ C)
    (h : ∀ p ∈ P, Tendsto (fun i => ⟪f i (p.2 i), w i⟫) l (𝓝 ⟪g p.1, W⟫)) : Tendsto (fun i => ⟪w i, f i (s i)⟫) l (𝓝 ⟪W, g V⟫) := Metric.tendsto_nhds.2 fun ε e => by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (C + ‖W‖)
  obtain ⟨p, m, x, y⟩ := n δ d
  filter_upwards [b, y, Metric.tendsto_nhds.1 (tendsto_span m h) _ (half_pos e)] with i b y z
  grw [dist_triangle4 _ ⟪w i, f i (p.2 i)⟫ ⟪W, g p.1⟫, z.le]
  simp only [dist_eq_norm, ← inner_sub_right]
  grw [norm_inner_le_norm, norm_inner_le_norm]
  simp only [← dist_eq_norm, LinearIsometry.dist_map]
  grw [y.le, dist_comm, x.le, b]
  linarith

theorem exists_near [Unbounded l] (dense : Dense ((Submodule.span ℝ P).map (.fst ℝ _ _) : Set H))
    (h : ∀ p ∈ Submodule.span ℝ P, Tendsto (fun i => ‖p.2 i‖) l (𝓝 ‖p.1‖)) (V : H) : ∃ s, (∀ i, ‖s i‖ ≤ ‖V‖) ∧ Near l P V s := by
  obtain rfl | v := eq_or_ne V 0
  · exact ⟨0, by simp, fun ε e => ⟨0, by simp [e]⟩⟩
  have (n : ℕ) : ∃ p ∈ Submodule.span ℝ P, dist V p.1 < 1 / (n + 1) := by
    obtain ⟨_, ⟨p, m, rfl⟩, d⟩ := dense.exists_dist_lt V (Nat.one_div_pos_of_nat (n := n))
    exact ⟨p, m, d⟩
  choose p mem near using this
  have ne (i : I) : Nonempty {x : E i // ‖x‖ ≤ ‖V‖} := ⟨0, by simp⟩
  obtain ⟨s, k⟩ := exists_diagonal (l := l) (A := fun i => {x : E i // ‖x‖ ≤ ‖V‖}) (p := fun n i x => dist x.1 ((p n).2 i) < 1 / (n + 1)) fun t => by
    obtain ⟨_, ⟨a, b⟩, q, m, rfl⟩ := have o := isOpen_biInter_finset (s := t) fun n _ => Metric.isOpen_ball (x := (p n).1) (ε := 1 / (n + 1))
      dense.inter_open_nonempty _ (o.inter (Metric.isOpen_ball (x := 0) (ε := ‖V‖))) <|
        (mem_closure_iff (x := V)).1 (by simp [closure_ball, v]) _ o (Set.mem_iInter₂.2 fun n _ => near n)
    filter_upwards [(h q m).eventually_le_const (mem_ball_zero_iff.1 b), t.eventually_all.2 fun n k =>
      (h _ (sub_mem m (mem n))).eventually_lt_const (mem_ball_iff_norm.1 (Set.mem_iInter₂.1 a n k))] with i b a
    exact ⟨⟨_, b⟩, fun n k => mem_ball_iff_norm.2 (a n k)⟩
  exact ⟨(s ·), fun i => (s i).2, fun ε e => (exists_nat_one_div_lt e).elim fun n lt => ⟨_, mem n, (near n).trans lt, (k n).mono fun _ h => h.trans lt⟩⟩

end RankTwoForms.Hybrid.EigenvalueCorrelation.LosTheorem
