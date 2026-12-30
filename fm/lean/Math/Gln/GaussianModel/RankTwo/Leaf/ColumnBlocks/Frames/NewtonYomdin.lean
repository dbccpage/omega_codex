import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.Existence
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Spans.Defs
import Gln.GaussianModel.RankTwo.Points.Cuts.Yomdin
import Gln.GaussianModel.RankTwo.Points.Cuts.RowDegree

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points Component Descent Finset

variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {X Z V : Samp K P} {x y v d η ν ν' μ γ t D ε Λ : ℝ}

section
variable [Complete K] [IsRich K] (rx : ∀ z, X.rank z = x) (ry : ∀ z, Z.rank z = y) (rv : ∀ z, V.rank z = v) (size : V.size = 1)
include rx ry rv size

theorem wears_of_hull (x0 : 0 ≤ x) (y0 : 0 < y) (v0 : 0 ≤ v) (n0 : 0 < ν) (l0 : 0 < Λ) (few : (Z * X).hull w Λ ≤ ν * y * (d * w X.rank))
    (flat : x * (Z * V).deficit w ν + ν * v * ((Z * X).hull w Λ / Λ) ≤ ν * y * (η * w (X * V).rank)) : X.SampledCutSharesBounded w V d η := by
  obtain ⟨⟨S, s, n, a⟩, T, t, -, b⟩ := And.intro (exists_common_sites X.source X.kernel) (exists_common_sites V.source V.kernel)
  refine ⟨size, S, T, s, t, fun k Y g h => le_of_mul_le_mul_left ?_ (mul_pos n0 y0)⟩
  obtain ⟨R, r, -, o⟩ := exists_common_sites ⊤ Y
  obtain ⟨M, C, U, u, off, m, c, -, rfl⟩ := Z.exists_off ((s.union r).union (Set.countable_iUnion fun l => t.image (g l)))
  have := HasLim.of_on u c
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left, Samp.rank_sampledSystem] at off ry
  obtain ⟨⟨su, ru⟩, tu⟩ := off
  obtain ⟨J, j, -, e⟩ : ∃ J, On (S ∪ U) J ∧ w.IsMinimiser Λ (M ⊓ X.source) (fun z => C z ⊔ X.kernel z) J :=
    ⟨w.minimiser Λ _ _, w.on_minimiser Λ (N := M ⊓ X.source) (A := fun z => C z ⊔ X.kernel z) (by sites) (by sites), w.isMinimiser Λ _ _⟩
  rw [← Samp.hull_sampled (M ⊓ X.source) (fun z => C z ⊔ X.kernel z) w, ← sampled_mul_of_disjoint su.symm m c n a, X.sampled_source_kernel] at e
  have share : w.share (fun z => C z ⊔ X.kernel z) J ≤ (sampledSystem₂ M C * X).hull w Λ / Λ := by rw [le_div_iff₀' l0, ← e]; simp
  have le (l) : Y l ≤ X.source := (h.anti l.zero_le).trans h.le
  have step (l) (i : l ∈ range k) : ν * y * (w fun z => exc (Y l) (Y (l + 1) ⊔ (X.kernel z ⊔ perm (g l) (V.kernel z)))) ≤
      exc (M ⊓ Y l) J - exc (M ⊓ Y (l + 1)) J + ν * y * (η * w (X * V).rank) := by
    obtain ⟨st, yl⟩ := h.sites l (mem_range.1 i)
    have := tu l; have b (z) := On.image (b z) (g l); have anti := h.anti l.le_succ
    have low := (Samp.RankLE.of_forall (w := w) (X := sampledSystem₂ (Y l) X.kernel) fun z =>
      (Samp.rank_sampledSystem ..).trans_le ((excess_mono₃ (le l) le_rfl).trans (rx z).le)).deficit_mul_le (sampledSystem₂ M C * V) n0.le
    have eq : sampledSystem₂ (Y l) X.kernel * (sampledSystem₂ M C * V) = sampledSystem₂ (M ⊓ Y l) fun z => C z ⊔ (X.kernel z ⊔ perm (g l) (V.kernel z)) := by
      conv_lhs => rw [mul_left_comm, ← Samp.samp_top_kernel size, ← sampled_perm (g l) ⊤]
      rw [sampledSystem_mul yl (by sites) (by sites) (by sites), sampledSystem_mul m c (by sites) (by sites)]; simp
    have f (i) : w.share (fun z => C z ⊔ (X.kernel z ⊔ perm (g l) (V.kernel z))) (M ⊓ Y i) = y * w fun z => exc (Y i) (X.kernel z ⊔ perm (g l) (V.kernel z)) :=
      (w.congr fun z => by rw [excess_inf_sup_of_on_compl₂ m (c z) (by sites) (by sites), ry]).trans (w.const_mul ..)
    have f' : w.share (fun z => C z ⊔ (X.kernel z ⊔ perm (g l) (V.kernel z))) J = v * w.share (fun z => C z ⊔ X.kernel z) J := by
      refine (w.congr fun z => ?_).trans (w.const_mul ..)
      have := excess_inf_sup_of_on_compl₂ (A := C z ⊔ X.kernel z) (A' := perm (g l) (V.kernel z)) j (by sites) (Class.top _) (by sites)
      simpa [sup_assoc, ← rv z, Samp.rank, Samp.source_eq_top size, mul_comm] using this
    simp only [eq, Samp.deficit_sampled _ _ _ n0.le, Weight.deficit] at low
    grw [w.hull_le ν _ _ (M ⊓ Y (l + 1) ⊔ J), w.share_sup_le, f, f, f', share] at low
    have diff {X Y : K.Sub Unit} (l : Y ≤ X) (Z) : exc X (Y ⊔ Z) = exc X Z - exc Y Z := by simp [exc, ← sup_assoc, sup_of_le_left l]
    simp only [diff anti, diff (inf_le_inf_left M anti)] at low ⊢
    rw [w.map_sub]; linarith
  grw [mul_sum, sum_le_sum step, sum_add_distrib, sum_range_sub' fun l => exc (M ⊓ Y l) J, le 0, sum_const, card_range, nsmul_eq_mul]
  linarith [exc_nonneg (M ⊓ Y k) J, mul_nonneg l0.le (w.share_nonneg (fun z => C z ⊔ X.kernel z) J)]

theorem le_hull_mul (x0 : 0 < x) (y0 : 0 < y) (v0 : 0 < v) (m0 : 0 < w.mass) (n0 : 0 < ν) (n1 : 0 < ν') (d0 : 0 < d) (g0 : 0 < γ) (g1 : γ ≤ 1 / 20)
    (low : (1 - γ ^ 2) * (d * ν') * (w.mass * x) ≤ X.hull w (d * ν')) (high : (X * V).hull w (4 * ν') ≤ (1 + γ ^ 2) * ν' * (w.mass * (x * v)))
    (flat : (Z * V).deficit w ν ≤ γ ^ 4 / 2 * ν * (w.mass * (y * v))) : (1 - 10 * γ) * d * ν * (w.mass * (y * x)) ≤ (Z * X).hull w (2 * d * ν / γ ^ 4) := by
  refine le_of_not_ge fun few => ?_
  have p : 0 < 1 - 10 * γ := by linarith
  have e : w X.rank = w.mass * x := (Samp.HasRank.of_forall rx).mean_eq
  have e' : w (X * V).rank = w.mass * (x * v) := ((Samp.HasRank.of_forall rx).mul (.of_forall rv)).mean_eq
  have wears := wears_of_hull (w := w) (d := (1 - 10 * γ) * d) (η := γ ^ 4) rx ry rv size x0.le y0 v0.le n0 (by positivity) (few.trans_eq (by rw [e]; ring))
    (by grw [flat, few, e', show 1 - 10 * γ ≤ 1 by linarith]; apply le_of_eq; field_simp; ring)
  obtain ⟨μ, q, rfl⟩ : ∃ μ > 0, (1 - 10 * γ) * μ = ν' := ⟨_, div_pos n1 p, mul_div_cancel₀ _ p.ne'⟩
  have h := wears.yomdin (ν := μ) rv (by convert low using 2 <;> first | exact e | ring)
    (by grw [show 2 * μ ≤ 4 * ((1 - 10 * γ) * μ) by nlinarith, high, e']; gcongr; nlinarith)
  grw [Samp.hull_mono _ _ (show μ ≤ 4 * ((1 - 10 * γ) * μ) by nlinarith), high, e', mul_le_mul_iff_of_pos_right (by positivity), ← mul_assoc,
    mul_le_mul_iff_of_pos_right q] at h
  nlinarith [mul_pos g0 g0]

end

variable [ValuedField K]

theorem Probes.deficit_le (h : Probes w Z μ t V D ε) (rv : ∀ z, V.rank z = v) (high : (Z * V).hull w (2 * D * μ) ≤ (1 + γ ^ 2) * D * μ * w (Z * V).rank)
    (l : ε * (D + t) ≤ γ ^ 2 * t) (l' : ε ≤ γ ^ 4) (t0 : 0 < t) (d0 : 0 < D) (e0 : 0 < ε) (g0 : 0 < γ) :
    ((Z * V).map red).deficit w (D * μ) ≤ 8 * γ * (D * μ) * w (Z * V).rank := by
  have := h.pos; have := h.rank_pos
  suffices k : (1 - 8 * γ) * (D * μ) * w (Z.map red * V.map red).rank ≤ (Z.map red * V.map red).hull w (D * μ) by
    simp only [Samp.deficit, ← Samp.map_mul, Samp.rank_map] at k ⊢; linarith
  refine (h.wears.mono le_rfl l').yomdin (ν := D * μ) (by simpa using rv) ?_ ?_
  · rw [show (t / D + ε) * (D * μ) = (t + ε * D) * μ by field_simp, Samp.rank_map]
    refine le_trans ?_ (h.flat.trans (by gcongr; nlinarith))
    simp only [← mul_assoc]; gcongr ?_ * _ * _; nlinarith [show 0 < γ ^ 2 * (ε * D) by positivity]
  · simp only [← Samp.map_mul, Samp.rank_map, ← mul_assoc]; exact (Samp.hull_map_le ..).trans high

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Surface K Q.P}

theorem eventually_uniform_in_frames (F : 𝓢.Fits Q) (t0 : 0 < t) (t1 : t ≤ 1 / 2) (d0 : 0 < D) (e : 0 < ε) (ω) : ∀ᶠ p in late, ∀ᶠ A in atTop, ∀ᶠ x in seeds 𝓢,
    letI V := Q.plain (turned ω p 0 D)
    Probes 𝓢.w (x.frame A t) (A * x.κ) t V D ε ∧ (x.frame A t * V).hull 𝓢.w (2 * D * (A * x.κ)) ≤ (D + 2 * t) * (A * x.κ) * 𝓢.w (x.frame A t * V).rank := by
  obtain ⟨γ, small, ⟨g0, g1⟩, -, g2⟩ := ((Frames.small (fun γ => (1 + 2 * γ) * ((t + γ) / (D - γ)) + γ) (t / D + ε) (k := by fun_prop (disch := linarith))).and
    (inter_mem (Ioo_mem_nhdsGT d0) (Ioc_mem_nhdsGT one_half_pos))).exists
  have p := sub_pos.2 g1
  filter_upwards [parameterFilter_le_skewParameterFilter (F.fillsRow_turn D (γ ^ 2 * (D - γ) / 2) (by positivity)), eventually_pos_and_pos, eventually_abs_degree_turned_sub_le D (half_pos t0),
    tendsto_fst_nhdsGT_zero.eventually ((tendsto_floor_mul d0.le).eventually_const_le (sub_lt_self D g0))] with q fills pos deg l
  have fills := (fills ω _ (floor_mul_mem pos.1 d0.le).2).2
  have deg : _ - D ≤ _ := le_of_abs_le (deg ω 0 ⟨le_rfl, d0.le⟩ D ⟨d0.le, le_rfl⟩ 1)
  filter_upwards [absorbs (𝓢 := 𝓢) (L := 2 * D) (turned ω q 0 D) t0 (by positivity) (half_pos t0), eventually_gt_atTop 0] with A high a0
  obtain ⟨η, ⟨e0, e1⟩, a1, t2⟩ := (Eventually.and (Ioc_mem_nhdsGT g0) <|
    (tendsto_inv_nhdsGT_zero.eventually_ge_atTop A).and (tendsto_inv_nhdsGT_zero.eventually_ge_atTop t)).exists
  filter_upwards [high, seeds_mem_parameterFilter_class.flat A a0 t t0 ε e, seeds_mem_parameterFilter_class.slight η e0] with x high flat slight
  have := x.pos; have := (x.frame A t * Q.plain (turned ω q 0 D)).mean_rank_nonneg 𝓢.w; have := p.trans_le l
  refine ⟨⟨by positivity, x.rank_frame _ _, x.rank_pos _ _, by simpa only [mul_assoc, mul_left_comm A] using flat, ?_, high.trans (by gcongr ?_ * _ * _; linarith)⟩,
    high.trans (by gcongr ?_ * _ * _; linarith)⟩
  have k := (floor_mul_mem x.fst_pos t0.le).2
  have bound : 𝓢.grids.swap.RowBound (x.frame A t) (t + γ) := Frames.rowBound_mono ((slight.obeys (j := ⌊A / x.p.1⌋₊) (k := ⌊t / x.p.1⌋₊)
    (by grw [x.scale_fst, (floor_mul_mem x.fst_pos a0.le).2, a1]) (by grw [x.scale_snd, k, t2]) x.M (by simp)).columns (.refl _)) (by grw [x.scale_snd, k, e1])
  simpa [turned] using (bound.often.wears (γ := γ) (.of_forall (x.rank_frame A t)) fills (by simpa using Q.size_plain (s := .replicate _ _))
    (by nlinarith [sq_pos_of_pos g0]) (by nlinarith [mul_pos g0 p]) g2).mono (le_trans (by gcongr) small.le) <| show γ ≤ ε by
      linarith [show 1 * (t / D) ≤ (1 + 2 * γ) * ((t + γ) / (D - γ)) by gcongr <;> linarith]

end RankTwoForms.Leaf.Near
