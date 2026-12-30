import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.MarksNearFrobenius

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {ι X K : Type} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {𝔪 : Measure X} [IsProbabilityMeasure 𝔪]
  [Group K] [CompactGroup K] [MulAction K X] [ContinuousSMul K X] {𝓜 : Filter (Set X → ℝ → G.Sub)}
  {V V' : Frobenius P K} {y : X → ℝ → G.Sub} {q 𝓠 : Filter ℕ} {F : Filter ι} {Z : ι → Set X → ℝ → G.Sub} {g : K}
  {Ω Ω' : Set X} {ε : ℝ}

namespace Frobenius

section Joint

variable {K' : Type} [Group K'] [CompactGroup K'] {W : Frobenius P K'} {A A' : Set K} {B B' : Set K'}

variable (V W q A B) in
def Rare : Prop := ∃ A' ⊇ A, ∃ B' ⊇ B, MeasurableSet A' ∧ MeasurableSet B' ∧
  Tendsto (fun p : ℕ => size (V.above p A' ⊓ W.above p B') / log p) q (𝓝 0)

theorem Rare.mono (h : Rare V q W A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : Rare V q W A' B' :=
  have ⟨_, a, _, b, h⟩ := h
  ⟨_, hA.trans a, _, hB.trans b, h⟩

theorem Rare.symm (h : Rare V q W A B) : Rare W q V B A :=
  have ⟨_, a, _, b, m, m', h⟩ := h
  ⟨_, b, _, a, m', m, by simpa only [inf_comm] using h⟩

theorem rare_empty : Rare V q W ∅ B :=
  ⟨∅, subset_rfl, univ, subset_univ _, .empty, .univ, by simp [inf_of_le_left (P.nonneg _), tendsto_const_nhds]⟩

theorem share_nonneg (m : MeasurableSet A) (m' : MeasurableSet B) (p : ℕ) : 0 ≤ size (V.above p A ⊓ W.above p B) / log p :=
  div_nonneg (size_nonneg (le_inf (V.above_nonneg p m) (W.above_nonneg p m'))) (by positivity)

theorem Rare.tendsto (h : Rare V q W A B) (m : MeasurableSet A) (m' : MeasurableSet B) :
    Tendsto (fun p : ℕ => size (V.above p A ⊓ W.above p B) / log p) q (𝓝 0) :=
  have ⟨_, a, _, b, n, n', h⟩ := h
  squeeze_zero (share_nonneg m m') (fun p => div_le_div_of_nonneg_right
    (size_mono (inf_le_inf (V.above_mono p m n a) (W.above_mono p m' n' b))) (by positivity)) h

theorem Rare.union (h : Rare V q W A B) (h' : Rare V q W A' B) : Rare V q W (A ∪ A') B := by
  obtain ⟨C, a, D, b, m, n, h⟩ := h
  obtain ⟨C', a', D', b', m', n', h'⟩ := h'
  refine ⟨_, union_subset_union a a', _, subset_inter b b', m.union m', n.inter n',
    tendsto_zero_of_le_add h h' (share_nonneg (m.union m') (n.inter n')) fun p => ?_⟩
  rw [← add_div, ← size_add, V.above_union p m m', W.above_inter p n n', inf_comm]
  have c := V.above_nonneg p m
  have c' := V.above_nonneg p m'
  refine div_le_div_of_nonneg_right (size_mono ?_) (by positivity)
  refine (inf_le_inf_left _ (sup_le (le_add_of_nonneg_right c') (le_add_of_nonneg_left c))).trans
    ((Depth.inf_add_le (le_inf (W.above_nonneg p n) (W.above_nonneg p n')) c c').trans (add_le_add ?_ ?_))
  exacts [le_inf inf_le_right (inf_le_left.trans inf_le_left), le_inf inf_le_right (inf_le_left.trans inf_le_right)]

theorem tendsto_of_pieces_disjoint [F.NeBot] (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ g ∈ A, ∀ g' ∈ B, V.pieces F q g ⊓ W.pieces F q g' = ⊥) :
    Tendsto (fun p : ℕ => size (V.above p A ⊓ W.above p B) / log p) q (𝓝 0) := by
  refine Rare.tendsto ?_ hA.measurableSet hB.measurableSet
  refine hA.isCompact.induction_on (p := (Rare V q W · B)) rare_empty (fun _ _ sub h => h.mono sub subset_rfl)
    (fun _ _ => .union) fun g hg => ?_
  refine hB.isCompact.induction_on (p := fun B => ∃ U ∈ 𝓝[A] g, Rare V q W U B) ⟨univ, univ_mem, rare_empty.symm⟩
    (fun _ _ sub ⟨U, mem, h⟩ => ⟨U, mem, h.mono subset_rfl sub⟩) (fun _ _ ⟨_, mem, h⟩ ⟨_, mem', h'⟩ => ⟨_, inter_mem mem mem',
      ((h.mono inter_subset_left subset_rfl).symm.union (h'.mono inter_subset_right subset_rfl).symm).symm⟩) fun g' hg' => ?_
  obtain ⟨ρ, hρ, lim⟩ := exists_tendsto_of_disjoint (h g hg g' hg')
  exact ⟨_, nhdsWithin_le_nhds (closedBall_mem_nhds g' hρ), _, nhdsWithin_le_nhds (closedBall_mem_nhds g hρ), _, subset_rfl, _,
    subset_rfl, measurableSet_closedBall, measurableSet_closedBall, lim⟩

end Joint

theorem Moves.near [𝔪.IsOpenPosMeasure] [IsIsometricSMul K X] [FaithfulSMul K X] (h : V.Moves atTop 𝓜) (h' : V'.Moves atTop 𝓜)
    (moving : IsMoving P 𝓜 𝔪) : V.Near V' := fun C C' hC hC' disj => by
  have := moving.neBot
  refine tendsto_of_pieces_disjoint (F := 𝓜) hC hC' fun g hg g' hg' => not_neBot.1 fun ne => ?_
  refine disj.ne_of_mem hg hg' (inv_injective (eq_of_smul_eq_smul fun x : X => by_contra fun far => ?_))
  have pos := half_pos (dist_pos.2 far)
  have m (x') : MeasurableSet (ball (α := X) x' (dist (g⁻¹ • x) (g'⁻¹ • x) / 2)) := measurableSet_ball
  have le := ((h.modSame moving tendsto_id g (m x)).1.filter_mono inf_le_left).trans_zero
    ((h'.modSame moving tendsto_id g' (m x)).2.filter_mono inf_le_right)
  simp only [Metric.preimage_smul_ball] at le
  have zero := (le.generic fun c lt => (moving.modGood tendsto_id (m _) (m _) c lt).filter_mono inf_le_left).le
    (((moving.onPieces tendsto_id V atTop g (·.u)).tendsto_relVal (m _) (m _)).mono_left inf_le_left)
  rw [(ball_disjoint_ball (add_halves _).le).sdiff_eq_left] at zero
  exact zero.not_gt (ENNReal.toReal_pos (measure_ball_pos 𝔪 _ pos).ne' (measure_ne_top _ _))

namespace Near

variable {C U : Set K} {a b : Moment ι → G.Sub}

theorem symm (near : V.Near V') : V'.Near V := fun _ _ hC hC' disj => by simpa only [inf_comm] using near hC' hC disj.symm

theorem eventually_size_le (near : V.Near V') (closed : IsClosed C) (isOpen : IsOpen U) (sub : C ⊆ U) (pos : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d ∈ Icc 0 (V'.above p C), size d ≤ size (d ⊓ V.above p U) + ε * log p := by
  filter_upwards [(near.symm closed isOpen.isClosed_compl sub.disjoint_compl_right).eventually_le_const pos,
    eventually_gt_atTop 1] with p small hp d hd
  rw [div_le_iff₀ (log_pos (mod_cast hp))] at small
  have := congrArg size (V.inf_above_add_inf_compl ⟨hd.1, hd.2.trans (V'.above_le p closed.measurableSet)⟩ isOpen.measurableSet)
  rw [size_add] at this
  linarith [size_mono (inf_le_inf_right (V.above p Uᶜ) hd.2)]

theorem modLE (near : V.Near V') (hε : 0 ≤ ε) (h : ModLE (V.pieces F atTop g) ε a b) : ModLE (V'.pieces F atTop g) ε a b := by
  refine .of_forall_gt fun c lt => ?_
  have hc := hε.trans lt.le
  obtain ⟨ρ, hρ, h⟩ := exists_boundOn_of_eventually hc (h c lt)
  refine BoundOn.modLE (fun η pos => ?_) measurableSet_closedBall (closedBall_mem_nhds g (half_pos hρ))
  filter_upwards [h.subset measurableSet_closedBall measurableSet_ball ball_subset_closedBall _ (half_pos pos)] with i h
  filter_upwards [h, self_mem_nhdsWithin] with θ h (hθ : 0 < θ)
  filter_upwards [h, near.eventually_size_le isClosed_closedBall isOpen_ball (closedBall_subset_ball (x := g) (half_lt_self hρ))
    (half_pos pos)] with p h small u d hd
  have t : 0 ≤ θ * exp u := by positivity
  have n := le_inf hd.1 (V.above_nonneg p (measurableSet_ball (x := g) (ε := ρ)))
  have le : d ⊓ V.above p (ball g ρ) ≤ d := inf_le_left
  have le' := smul_le_smul_of_nonneg_left le t
  refine (lengthMod_le_of_depth_le (smul_nonneg t n) le' ..).trans ((add_le_add (h u _ ⟨n, inf_le_right⟩)
    (mul_le_of_le_one_right (sub_nonneg.2 (size_mono le')) (relVal_le_one' ..))).trans ?_)
  rw [size_smul, size_smul, ← mul_sub, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ t
  linarith [small d hd, mul_le_mul_of_nonneg_left (size_mono le) hc]

theorem modSame (near : V.Near V') (h : ModSame (V.pieces F atTop g) a b) : ModSame (V'.pieces F atTop g) a b :=
  ⟨near.modLE le_rfl h.1, near.modLE le_rfl h.2⟩

theorem moves (near : V.Near V') (h : V.Moves atTop 𝓜) : V'.Moves atTop 𝓜 :=
  moves_of_modLE (F := 𝓜) (Z := id) fun _ _ _ closed isOpen maps => near.modLE le_rfl (h.modLE_of_isClosed tendsto_id closed isOpen maps)

theorem isCoverFun (near : V.Near V') (h : V.IsCoverFun y) : V'.IsCoverFun y :=
  ⟨h.continuous, h.tame, congruent_of_modSame h.continuous fun g x => near.modSame (h.congruent.modSame (⊤ : Filter Unit) g x)⟩

theorem eventually_law_le (near : V.Near V') (sub : closure C ⊆ interior U) (pos : 0 < ε) :
    ∀ᶠ p in atTop, (V'.law p).real C ≤ (V.law p).real U + ε := by
  filter_upwards [near.eventually_size_le isClosed_closure isOpen_interior sub pos, eventually_gt_atTop 1] with p h hp
  have le := (h _ ⟨V'.above_nonneg p measurableSet_closure, le_rfl⟩).trans (add_le_add (size_mono inf_le_right) le_rfl)
  rw [V'.size_above p measurableSet_closure, V.size_above p measurableSet_interior, mul_comm ε, ← mul_add] at le
  linarith [le_of_mul_le_mul_left le (log_pos (mod_cast hp)), measureReal_mono (μ := V'.law p) (subset_closure (s := C)),
    measureReal_mono (μ := V.law p) (interior_subset (s := U))]

theorem tendsto_law (near : V.Near V') (sub : closure C ⊆ interior U) (le : q ≤ atTop)
    (h : Tendsto (fun p => (V.law p).real U) q (𝓝 0)) : Tendsto (fun p => (V'.law p).real C) q (𝓝 0) :=
  tendsto_zero_of_eventually_le (fun _ => measureReal_nonneg) fun ε pos => by
    filter_upwards [(near.eventually_law_le sub (half_pos pos)).filter_mono le, h.eventually_le_const (half_pos pos)] with p _ _
    linarith

theorem support_subset (near : V.Near V') : V'.support ⊆ V.support := fun _ h _ hU lim =>
  have ⟨C, mem, closed, sub⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hU)
  h C mem (near.tendsto_law (closed.closure_subset.trans sub) le_rfl lim)

theorem support_eq (near : V.Near V') : V'.support = V.support := near.support_subset.antisymm near.symm.support_subset

theorem tendsto_one (near : V.Near V') (h : ∀ U ∈ 𝓝 (1 : K), Tendsto (fun p => (V.law p).real Uᶜ) (𝓠 ⊓ atTop) (𝓝 0)) :
    ∀ U ∈ 𝓝 (1 : K), Tendsto (fun p => (V'.law p).real Uᶜ) (𝓠 ⊓ atTop) (𝓝 0) := fun _ hU =>
  have ⟨C, mem, closed, sub⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hU)
  near.tendsto_law (by rwa [closure_compl, interior_compl, compl_subset_compl, closed.closure_eq]) inf_le_right (h C mem)

theorem generates (near : V.Near V') (h : V.Generates 𝓠) : V'.Generates 𝓠 :=
  ⟨h.thick, near.tendsto_one h.tendsto_one, near.support_eq ▸ h.dense⟩

end Near

end Frobenius

end FontaineMazurTheory.Monodromy
