import Gln.Reciprocity.FontaineMazur.MonodromyGroup.FrobeniusSubgroup.Isometries
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.FrobeniusSubgroup.BorelSelection
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.NegligibleChanges

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Frobenius

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K H X : Type} [Group K] [CompactGroup K] [Group H] [CompactGroup H]
  {V : Frobenius P K} {W : Frobenius P H} {q 𝓠 : Filter ℕ}

theorem exists_restrict (V : Frobenius P K) : ∃ (H : Type) (_ : Group H) (_ : CompactGroup H) (j : H →* K) (hj : Isometry j)
    (W : Frobenius P H), V.Near (W.push hj.continuous.measurable) ∧ Dense (Subgroup.closure W.support : Set H) := by
  obtain ⟨H, _, _, j, hj, range_eq⟩ := exists_compactGroup_of_isClosed _ (Subgroup.closure V.support).isClosed_topologicalClosure
  obtain ⟨r, hr, nearest⟩ := exists_measurable_nearest hj.continuous
  have mj := hj.continuous.measurable
  have sub : V.support ⊆ range j := range_eq ▸ Subgroup.subset_closure.trans subset_closure
  have near : V.Near ((V.push hr).push mj) := fun C C' hC hC' disj => by
    obtain ⟨δ, pos, apart⟩ := hC.isCompact.exists_thickening_subset_open hC'.isOpen_compl disj.subset_compl_right
    have m := hr (mj hC'.measurableSet)
    simp only [push_above, ← V.above_inter _ hC.measurableSet m, V.size_above_div _ (hC.measurableSet.inter m)]
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun p => ?_)
      (V.tendsto_law_of_disjoint Metric.isOpen_thickening.isClosed_compl
        (disjoint_compl_left_iff_subset.2 (sub.trans (Metric.self_subset_thickening pos _))))
    refine measureReal_mono fun g h close => ?_
    obtain ⟨_, ⟨k, rfl⟩, lt⟩ := Metric.mem_thickening_iff.1 close
    exact apart (Metric.mem_thickening_iff.2 ⟨g, h.1, (dist_comm ..).trans_lt ((nearest g k).trans_lt lt)⟩) h.2
  refine ⟨H, _, ‹_›, j, hj, V.push hr, near, hj.isEmbedding.isInducing.dense_iff.2 fun k => ?_⟩
  have le : V.support ⊆ j '' (V.push hr).support := fun g hg => by
    obtain ⟨k, rfl⟩ := sub hg
    refine ⟨k, fun U hU lim => ?_, rfl⟩
    obtain ⟨δ, pos, le⟩ := Metric.mem_nhds_iff.1 hU
    refine near.symm.support_subset hg _ (Metric.ball_mem_nhds _ pos) (squeeze_zero (fun _ => measureReal_nonneg) (fun p => ?_) lim)
    rw [push_law, map_measureReal_apply mj measurableSet_ball, hj.preimage_ball]
    exact measureReal_mono le
  rw [← Subgroup.coe_map, MonoidHom.map_closure]
  exact closure_mono (Subgroup.closure_mono le) (range_eq.le (mem_range_self k))

variable [MetricSpace X] [MulAction K X] {𝓜 : Filter (Set X → ℝ → G.Sub)} {y : X → ℝ → G.Sub}

theorem Moves.of_push [SMul H X] {j : H → K} (hj : Isometry j) (h : (W.push hj.continuous.measurable).Moves q 𝓜)
    (eq : ∀ (k : H) (x : X), k • x = j k • x) : W.Moves q 𝓜 := fun C Ω Ω' hC hΩ hΩ' maps => by
  simpa only [push_above, hj.injective.preimage_image] using
    h (hC.isCompact.image hj.continuous).isClosed hΩ hΩ' (forall_mem_image.2 fun k hk x hx => eq k x ▸ maps k hk x hx)

theorem IsCoverFun.tendsto_one [FaithfulSMul K X] (hy : V.IsCoverFun y) (isometry : ∀ u, Isometry (y · u))
    (algebraic : ∀ x, Algebraic P ⊤ 𝓠 (y x)) {U : Set K} (hU : U ∈ 𝓝 1) :
    Tendsto (fun p => (V.law p).real Uᶜ) (𝓠 ⊓ atTop) (𝓝 0) := by
  have empty (g : K) (ne : g ≠ 1) : V.pieces (⊤ : Filter Unit) (𝓠 ⊓ atTop) g = ⊥ := by
    by_contra! neBot
    have le : V.pieces (⊤ : Filter Unit) (𝓠 ⊓ atTop) g ≤ V.pieces ⊤ atTop g := fun s h =>
      (eventually_pieces (R := (· ∈ s))).2 <| ((eventually_pieces (R := (· ∈ s))).1 h).mono fun _ h η pos =>
        (h η pos).mono fun _ h => h.mono fun _ h => h.filter_mono inf_le_right
    have fixed (x : X) : ModSame (V.pieces (⊤ : Filter Unit) (𝓠 ⊓ atTop) g) (fun m => y x m.u) fun m => y x m.next := by
      refine modSame_of_distAt fun ε pos => .of_forall fun _ => ?_
      obtain ⟨Q, mem, θ, hθ, h⟩ := algebraic x ε pos
      refine ⟨θ, hθ, ?_⟩
      filter_upwards [mem_inf_of_left mem, mem_inf_of_right (tendsto_natCast_atTop_atTop.eventually_ge_atTop θ⁻¹)] with p hp large u
      exact (h u).distAt_le p hp large
    have good (x x' : X) : ModGood (V.pieces (⊤ : Filter Unit) (𝓠 ⊓ atTop) g) (fun m => y x m.u) fun m => y x' m.u :=
      fun c pos => le (modGood_of_fine (algebraic x).fine (algebraic x').fine c pos)
    refine ne (eq_of_smul_eq_smul fun x : X => ?_)
    have moved := hy.congruent.modSame (⊤ : Filter Unit) g x
    have same := (fixed (g • x)).trans ⟨moved.2.filter_mono le, moved.1.filter_mono le⟩
    rw [one_smul, ← dist_le_zero]
    exact (((same.1.generic (good _ _)).add (same.2.generic (good _ _))).mono
      (fun w => (((isometry w.u).dist_eq (g • x) x).symm.trans (dist_eq_relVal_add_relVal ..)).le) (add_zero 0).le).le tendsto_const_nhds
  have closed : IsClosed (interior U)ᶜ := isOpen_interior.isClosed_compl
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun p => ?_)
    (tendsto_of_pieces_disjoint (V := V) (W := V) (F := (⊤ : Filter Unit)) closed closed fun g hg _ _ => ?_)
  · rw [inf_idem, V.size_above_div _ closed.measurableSet]
    exact measureReal_mono (compl_subset_compl.2 interior_subset)
  · rw [empty g fun eq => hg (eq ▸ mem_interior_iff_mem_nhds.2 hU), bot_inf_eq]

variable [ContinuousSMul K X]

theorem IsCoverFun.orbit (hy : V.IsCoverFun y) (x : X) : V.IsCoverFun fun κ : K => y (κ • x) where
  continuous U hU := (CompactSpace.uniformContinuous_of_continuous (f := fun κ : K => κ • x) (by fun_prop)).eventually (hy.continuous U hU)
  tame _ := hy.tame _
  congruent ε pos := (hy.congruent ε pos).imp fun _ h => ⟨h.1, fun η pos => (h.2 η pos).imp fun _ h =>
    ⟨h.1, h.2.mono fun _ h u g κ => by simpa only [smul_eq_mul, mul_smul] using h u g (κ • x)⟩⟩

theorem measurePreserving_of_dense [MeasurableSpace X] [BorelSpace X] {𝔪 : Measure X} [IsFiniteMeasure 𝔪] {S : Set K}
    (dense : Dense (Subgroup.closure S : Set K)) (h : ∀ g ∈ S, MeasurePreserving (g • ·) 𝔪 𝔪) (g : K) :
    MeasurePreserving (g • ·) 𝔪 𝔪 := by
  have keeps {g} (mem : g ∈ Subgroup.closure S) : MeasurePreserving (g • ·) 𝔪 𝔪 := by
    induction mem using Subgroup.closure_induction with
    | mem g hg => exact h g hg
    | one => simpa only [one_smul, Function.id_def] using MeasurePreserving.id 𝔪
    | mul a b _ _ ha hb => simpa only [mul_smul, Function.comp_def] using ha.comp hb
    | inv a _ ha => exact MeasurePreserving.symm (.smul a) ha
  refine ⟨measurable_const_smul g, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  have continuous : Continuous fun g : K => ∫ x, f (g • x) ∂𝔪 :=
    continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
      (fun _ => .of_forall fun _ => f.norm_coe_le_norm _) (integrable_const _) (.of_forall fun _ => by fun_prop)
  rw [integral_map (measurable_const_smul g).aemeasurable f.continuous.aestronglyMeasurable]
  exact congrFun (continuous.ext_on dense continuous_const fun a mem => (keeps mem).integral_comp (measurableEmbedding_const_smul a) f) g

end Frobenius

end FontaineMazurTheory.Monodromy
