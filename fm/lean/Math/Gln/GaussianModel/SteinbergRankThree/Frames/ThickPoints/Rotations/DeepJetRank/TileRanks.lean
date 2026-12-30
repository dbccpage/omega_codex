import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.SubspacesAndSections

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Cuts Filter Topology Function MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T : DisjointFramings K (Fin 4)} {g : G} {p : Hs} {ψ : Fin 4 → Profile 𝔾}
  {f : T.label.Fun} {a : Fin 4} {τ η : ℝ} {M X Z : K.Sub Unit} {Y : Set G} {δ : Dˣ} {Φ : T.label.End} {α β : Profile 𝔾}

local instance : LocallyFree 𝔾 Gt := (fun H : HaarGroup => (inferInstance : LocallyFree H H)) 𝔾

omit [Datum] in
theorem eventually_about_lower {H : HaarGroup} (E : Profile H) {φ α : Profile H} (o : 0 < η) (l : ∀ h, 0 < φ h → 2 * η ≤ α h) (u : H) :
    ∀ᶠ v in 𝓝 1, ∀ h h' k, 0 < E h → 0 < φ h' → h * k⁻¹ = v → η ≤ (α.about (u * k⁻¹)).lower (η / 2) (h' * u * h⁻¹) := by
  have c := α.continuous
  refine ((E.hasCompactSupport.isCompact.prod φ.hasCompactSupport.isCompact).eventually_forall_of_forall_eventually
    (P := fun v q => α q.2 - η / 2 < α (q.2 * u * q.1⁻¹ * v⁻¹ * q.1 * u⁻¹)) fun q _ => ?_).mono ?_
  · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  rintro _ m h h' k a b rfl
  replace m := m (h, h') ⟨subset_tsupport _ a.ne', subset_tsupport _ b.ne'⟩
  simp only [Divisor.lower_apply, Divisor.about_group_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at m ⊢
  grind

theorem excess_pointJets_le (m : M ≤ T.source.space) (y : MeasurableSet Y) (o : 0 ≤ τ) {A : Set Gt} (l : Y ⊆ onLeaf (G.toGt g) ⁻¹' A) (n : volume A ≠ ⊤) :
    exc M (T.source.sub (LinearMap.ker (T.label.pointJets 0 Y p τ))) ≤ (T 0).frame.unit * τ ^ 2 * volume.real A := by
  have e : T.source.sub (LinearMap.ker (T.label.pointJets 0 Y p τ)) = T.source.space ⊓ (T 0).source.sub (LinearMap.ker ((T 0).label.jetsOn Y p τ)) :=
    Label.Source.sub_ker_factor _ T.disjoint 0 y (isOper_taylorPoly (.expo τ) p)
  have := (T 0).label.unit_pos; have := haarRatio_pos
  grw [e, ← inf_eq_right.2 m, excess_inf_inf, excess_self₃, zero_add, m, T.space_le 0, ← (T 0).source.sub_top, Label.Source.excess_sub_ker_eq_rdim_map,
    realModuleDim_mono₂ (dim_range_jetsOn_ne_top _ y o p) LinearMap.map_le_range, realModuleDim_range_jetsOn _ y o, volume_onLeaf (G.toGt g),
    measureReal_mono (Set.image_subset_iff.2 (Set.inter_subset_left.trans l)) n]
  apply le_of_eq; simp only [Framing.frame_unit, cellUnit]; ring

variable (n : T.IsNode p δ η Φ) (z : IsPassiveFactor T Z) (m : M ≤ T.source.space) (o : 0 < η) (l : (ψ 0).peak ≤ τ) (i : (ψ 3).Inside β)
include n z m o l i

theorem excess_tile_le (y : MeasurableSet Y) {A χ : Profile 𝔾} (a : ∀ h, 0 < ψ 1 h → η ≤ α h) (b : ∀ h ∈ Y, τ ≤ χ (onLeaf (G.toGt g) h))
    (c : ∀ h ∈ Y, ∀ h' ∈ leaves g (ψ 2), η ≤ A.lower (η / 2) (shift h h' δ)) :
    exc M (T.source.sub ((T.passive Z ⊔ near T g p ψ).comap (T.label.only (eval 0 ⁻¹' Y) * Φ))) ≤ exc M ((T 1).frame.K (shift g g δ • place g p) α ⊔
      (T 0).frame.D (T 2).frame A ⊔ (Z ⊔ (T 0).frame.D (T 3).frame β ⊔ (T 0).frame.K (place g p) χ)) := by
  obtain ⟨ε, e, i⟩ := i
  have k (V f) : T.label.only V (Φ f) = Φ (T.label.only V f) := DFunLike.congr_fun (n.commute V).eq f
  have y' : MeasurableSet (eval 0 ⁻¹' Y : Set (Fin 4 → G)) := measurable_eval y
  rw [show shift g g δ • place g p = _ from smul_place_eq_iff.2 ⟨δ, rfl, rfl⟩]
  refine excess_le_of_preimage m (sup_le (sup_le (K_le_preimage fun f h => Submodule.mem_sup_right ?_)
    (D_le_preimage (by decide) (half_pos o) fun f h => Submodule.mem_sup_right ?_)) (sup_le (sup_le (le_preimage_proj (fun a => ?_) ?_)
    (D_le_preimage (by decide) e fun f h => Submodule.mem_sup_right ?_)) (K_le_preimage fun f h => Submodule.mem_sup_right ?_)))
  · exact only_mem_near y' (mem_near_of_only (a := 1) (by decide) ((k ..).trans (n.one (along_eq_zero h measurable_leaves fun _ => a _))))
  · have v : MeasurableSet (eval 2 ⁻¹' leaves g (ψ 2) : Set (Fin 4 → G)) := measurable_eval measurable_leaves
    refine mem_near_of_only (a := 2) (by decide) ?_
    rw [Module.End.mul_apply, only_only v y', k]
    exact n.two ((only_app _ (isOper_graph ..) _).symm.trans (mem_graphKer.1 h δ η _ (v.inter y') fun _ m => c _ m.2 _ m.1))
  · obtain rfl | n := eq_or_ne a 3
    exacts [.inl z.le, .inr (On.mono z.off (Set.compl_subset_compl.2 (by obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := (by omega) <;> grind)))]
  · exact z.sub_eq.ge.trans (T.source.sub_mono fun f h => Submodule.mem_sup_left (z.only_mem (by decide) y (n.passive z h)))
  · refine only_mem_near y' (graphKer_le_near (mem_graphKer.2 fun γ t V v l => (only_app _ (isOper_graph ..) _).trans ?_))
    rw [k]; exact n.graph ((only_app _ (isOper_graph ..) _).symm.trans (mem_graphKer.1 h γ t V v fun _ m => (l _ m).trans (i _)))
  · exact mem_near_of_along l (by rw [Module.End.mul_apply, k]; exact n.root (along_eq_zero h y b))

theorem eventually_excess_node (t : 0 < τ) (a : ∀ h, 0 < ψ 1 h ∨ 0 < ψ 2 h → 2 * η ≤ α h) : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets,
    ∀ (m : ℕ) (χ : Fin m → Profile 𝔾) (k : Fin m → 𝔾), (∀ j, tsupport (χ j) ⊆ V) → letI u : 𝔾 := shift g g δ
      exc M (T.source.sub ((T.passive Z ⊔ near T g p ψ).comap Φ)) ≤ ∑ j, exc M ((T 1).frame.K (u • place g p) α ⊔
        (T 0).frame.D (T 2).frame (α.about (u * (k j)⁻¹)) ⊔ (Z ⊔ (T 0).frame.D (T 3).frame β ⊔ (T 0).frame.K (k j • place g p) (χ j))) +
          (T 0).frame.unit * τ ^ 2 * volume.real {h | 0 < ψ 0 h ∧ ∀ j, χ j (h * (k j)⁻¹) < τ} := by
  refine (eventually_smallSets_forall.2 (eventually_about_lower (ψ 0) o (fun h k => a h (.inr k)) (shift g g δ))).mono fun V v r χ k s => ?_
  let Y (j) := leaves g (ψ 0) ∩ {h | τ ≤ χ j (onLeaf (G.toGt g) h * (k j)⁻¹)}
  have y (j) : MeasurableSet (Y j) :=
    measurable_leaves.inter (measurableSet_le measurable_const ((χ j).continuous.comp ((continuous_onLeaf _).mul continuous_const)).measurable)
  let C (S : Finset (Fin r)) := leaves g (ψ 0) \ ⋃ j ∈ S, Y j
  have c (S) : MeasurableSet (C S) := measurable_leaves.diff (S.measurableSet_biUnion fun j _ => y j)
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun j _ => (excess_tile_le (g := g) n z m o l i (y j) (A := α.about (shift g g δ * (k j)⁻¹))
    (χ := (χ j).about (k j)) (α := α) (fun h k => by linarith [a h (.inl k)]) (fun h m => m.2.trans (Divisor.about_group_apply ..).ge) fun h m h' m' => ?_).trans_eq
    (by rw [← Frame.K_smul])) (excess_pointJets_le (g := g) (p := p) m (c .univ) t.le ?_ ?_))
  · refine le_trans ?_ ((excess_inf_le₂ ..).trans (add_le_add_left (excess_sub_finsetInf_le_sum m .univ _) _))
    refine excess_mono₃ le_rfl ((T.source.sub_inf ..).ge.trans (T.source.sub_mono fun f ⟨h, h'⟩ => ?_))
    have this (S) : T.label.only (eval 0 ⁻¹' C S) (Φ f) - Φ f ∈ T.passive Z ⊔ near T g p ψ := by
      induction S using Finset.induction with
      | empty =>
        refine Submodule.mem_sup_right (mem_near_of_only (a := 0) (by decide) ?_)
        rw [map_sub, only_only (measurable_eval measurable_leaves) (measurable_eval (c _))]; simp [C]
      | insert j S _ ih =>
        convert sub_mem ih (z.only_mem_sup (c S) (Submodule.mem_finsetInf.1 h j (by simp))) using 1
        rw [sub_right_comm, Module.End.mul_apply, sub_only_eq (measurable_eval (c _)) (measurable_eval (y _))]
        congr 3; ext; simp [C]; tauto
    refine (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_right (mem_near_of_along l ?_))).1 (this .univ)
    rw [← Module.End.mul_apply _ Φ, n.commute]; exact n.root (pointJets_eq.symm.trans h')
  · refine (v _ (s j (subset_tsupport _ (t.trans_le m.2).ne')) _ _ (k j) m.1 m' rfl).trans_eq (congrArg _ ?_)
    change onLeaf _ h' * shift g g δ * (onLeaf _ h)⁻¹ = _; simp [onLeaf, shift, mul_assoc]
  · exact fun h m => ⟨m.1, fun j => not_le.1 fun l => m.2 (Set.mem_biUnion (Finset.mem_univ j) ⟨m.1, l⟩)⟩
  · exact measure_ne_top_of_subset (fun h m => subset_tsupport _ m.1.ne') (ψ 0).hasCompactSupport.isCompact.measure_ne_top

end SteinbergRankThree.Rotations
