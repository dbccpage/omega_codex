import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
noncomputable section
namespace SteinbergRankThree.Surface.Ext
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {G : HaarGroup} {P P' P'' : Type}
  [MulAction G P] [MulAction G P'] [MulAction G P''] {S : Surface Ω G P} {S' : Surface Ω' G P'} {S'' : Surface Ω'' G P''} (e : S.Ext S')
  {T T' : Frame Ω G P} {ι : Type} [Finite ι] {ψ : Profile G} {F F' : S.Ground} {x : P}

@[simps emb pt frame] def refl (S : Surface Ω G P) : S.Ext S :=
  ⟨.id Ω, .id G, fun T => T, rfl, rfl, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem disjoint (m : T ∈ S.frames) (m' : T' ∈ S.frames) : Disjoint (e.frame T).sites (e.frame T').sites ↔ Disjoint T.sites T'.sites := by
  rw [e.sites_eq m, e.sites_eq m']

@[simps emb pt frame] def comp (e' : S'.Ext S'') (e : S.Ext S') : S.Ext S'' where
  emb := e'.emb.comp e.emb
  pt := e'.pt.comp e.pt
  frame T := e'.frame (e.frame T)
  bound_eq := e'.bound_eq.trans e.bound_eq
  nhd_eq := e'.nhd_eq.trans e.nhd_eq
  mem m := e'.mem (e.mem m)
  width_eq m := (e'.width_eq (e.mem m)).trans (e.width_eq m)
  sites_eq m := (e'.sites_eq (e.mem m)).trans (e.sites_eq m)
  frame_translate m g := by rw [e.frame_translate m, e'.frame_translate (e.mem m)]
  frame_move m g := by rw [e.frame_move m, e'.frame_move (e.mem m)]
  space_eq m := by simp [e'.space_eq (e.mem m), e.space_eq m]
  K_eq m := by simp [e'.K_eq (e.mem m), e.K_eq m]
  D_eq m m' d := by simp [e'.D_eq (e.mem m) (e.mem m') ((e.disjoint m m').2 d), e.D_eq m m' d]

theorem unit_eq (m : T ∈ S.frames) : (e.frame T).unit = T.unit := by
  simpa [e.space_eq m, e.width_eq m, T.rk_space, T.width_pos.ne'] using (e.frame T).rk_space.symm

theorem fits_iff (m : T ∈ S.frames) : S'.Fits (e.frame T) ψ ↔ S.Fits T ψ :=
  ⟨fun f => ⟨m, e.nhd_eq ▸ f.small, e.bound_eq ▸ e.width_eq m ▸ f.wide⟩, fun f => ⟨e.mem m, e.nhd_eq ▸ f.small, e.bound_eq ▸ e.width_eq m ▸ f.wide⟩⟩

theorem fits (f : S.Fits T ψ) : S'.Fits (e.frame T) ψ := (e.fits_iff f.mem).2 f

theorem wide (f : S.Wide T ψ) : S'.Wide (e.frame T) ψ := ⟨e.mem f.mem, e.bound_eq ▸ e.width_eq f.mem ▸ f.wide⟩

theorem box_eq (m : T ∈ S.frames) (m' : T' ∈ S.frames) (x A B) : (e.frame T).box (e.frame T') (e.pt x) A B = e.emb (T.box T' x A B) := by
  simp [Frame.box, e.K_eq, e.space_eq, m, m']

theorem block_eq {T : ι → Frame Ω G P} (m : ∀ i, T i ∈ S.frames) (ψ x) :
    Frame.block (fun i => e.frame (T i)) ψ (e.pt x) = e.emb (Frame.block T ψ x) := by simp [Frame.block, e.K_eq (m _)]

@[simps const frames] def ground (F : S.Ground) : S'.Ground where
  const := F.const.image e.emb
  frames := e.frame '' F.frames
  rich := F.rich.image _
  subset := Set.image_subset_iff.2 fun _ m => e.mem (F.subset m)
  exists_frame p := have ⟨T, m, w⟩ := F.exists_frame p; ⟨_, ⟨T, m, rfl⟩, (e.width_eq (F.subset m)).trans w⟩
  translate_mem := fun ⟨_, m, r⟩ g => r ▸ ⟨_, F.translate_mem m g, e.frame_translate (F.subset m) g⟩
  move_mem := fun ⟨_, m, r⟩ g => r ▸ ⟨_, F.move_mem m g, e.frame_move (F.subset m) g⟩
  const_space := fun ⟨_, m, r⟩ => r ▸ ⟨_, F.const_space m, (e.space_eq (F.subset m)).symm⟩
  const_D := by
    rintro _ _ ψ ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ d f f'
    have n := F.subset m; have n' := F.subset m'
    rw [e.disjoint n n'] at d
    exact ⟨_, F.const_D m m' d ((e.fits_iff n).1 f) ((e.fits_iff n').1 f'), (e.D_eq n n' d ψ).symm⟩

theorem ground_mono (l : F.GroundLe F') : (e.ground F).GroundLe (e.ground F') := ⟨(SubField.gc _).monotone_l l.const, Set.image_mono l.frames⟩

theorem adjoin_ground (F : S.Ground) (x) : (e.ground F).adjoin (e.pt x) = (F.adjoin x).image e.emb :=
  le_antisymm ((Ground.adjoin_le _).2 ⟨(SubField.gc _).monotone_l (F.const_le_adjoin x),
      fun _ ⟨_, m, r⟩ ψ => r ▸ ⟨_, F.adjoin_K m x ψ, (e.K_eq (F.subset m) ..).symm⟩⟩) <|
    (SubField.gc _).l_le <| F.adjoin_le.2 ⟨(SubField.gc _).le_u ((e.ground F).const_le_adjoin _), fun T m ψ =>
      SubField.preimage_apply.2 (e.K_eq (F.subset m) x ψ ▸ (e.ground F).adjoin_K ⟨T, m, rfl⟩ _ _)⟩

theorem rational_iff : (e.ground F).Rational (e.pt x) ↔ F.Rational x := by
  simp +contextual [Ground.Rational, fun T (m : T ∈ F.frames) => e.K_eq (F.subset m)]

@[simps emb frame] def toHom (F : S.Ground) : F.Hom (e.ground F) where
  emb := e.emb.toPartialFieldEmb _
  frame := e.frame
  const c := ⟨_, c, rfl⟩
  mem m := ⟨_, m, rfl⟩
  width_eq m := (e.width_eq (F.subset m)).trans (one_mul _).symm
  sites_eq m := e.sites_eq (F.subset m)
  frame_translate m := e.frame_translate (F.subset m)
  frame_move m := e.frame_move (F.subset m)
  map_space m := (e.space_eq (F.subset m)).symm
  map_D m m' d _ _ := by simp [e.D_eq (F.subset m) (F.subset m') d]

theorem tendsto_generic : Tendsto e.pt S.generic S'.generic := by
  intro s h
  by_contra n
  obtain ⟨C, c⟩ := S'.excess_special_le h
  obtain ⟨α, c, z⟩ := (c.and thin_ne_zero).exists
  obtain ⟨T, m, w⟩ := S.exists_frame (w := |C| + 1) (by positivity)
  have b : ⨅ y ∉ s, (e.frame T).K y α ≤ ⊥ := by
    rw [← e.emb.map_bot, ← S.iInf_K_generic m (s := {x | e.pt x ∉ s}) (not_eventually.1 n) z]
    simp only [Emb.map_iInf, ← e.K_eq m]
    exact le_iInf₂ fun x n => iInf₂_le (f := fun y (_ : y ∉ s) => (e.frame T).K y α) (e.pt x) n
  have l := (excess_mono₃ le_rfl b).trans (c _ (e.mem m))
  rw [excess_bot₂, le_mul_iff_one_le_left (Frame.rk_pos _), one_le_div (Frame.width_pos _), e.width_eq m] at l
  linarith [le_abs_self C]

theorem comap_generic : S'.generic.comap e.pt = S.generic := by
  refine e.tendsto_generic.le_comap.antisymm' fun s h => ?_
  obtain ⟨_, ⟨n, T, ψ, X, f, rfl⟩, ε, p, h⟩ := S.exists_isMeet h
  have := S.nonempty
  filter_upwards [((S'.isMeet_block (fun i => (e.fits (f i)).toWide) (e.emb X)).eventually_le (half_pos p)).comap e.pt] with x l
  have : rk (Frame.block T ψ x ⊓ X) - ε / 2 ≤ ⨅ y, rk (Frame.block T ψ y ⊓ X) := le_ciInf fun y => by
    simpa only [e.block_eq fun i => (f i).mem, ← Hom.map_inf, Emb.rk_eq, sub_le_iff_le_add] using l (e.pt y)
  exact h x (by linarith)

variable [IsRich Ω']

theorem generic_of_tendsto {z : P'} (h : ∀ (ι : Type) [Finite ι] (T : ι → Frame Ω G P) (ψ X), (∀ i, T i ∈ F.frames) → F.const X →
    Tendsto (fun y => exc (Frame.block T ψ y) X) S.generic (𝓝 (exc (Frame.block (fun i => e.frame (T i)) ψ z) (e.emb X)))) :
    (e.ground F).Generic z := by
  rintro ι _ U ψ _ u ⟨X, c, rfl⟩
  choose T m r using u
  obtain rfl := funext r
  obtain ⟨r, t⟩ := exists_tendsto_excess (fun i => e.mem (F.subset (m i))) ψ (e.emb X)
  rwa [tendsto_nhds_unique (h ι T ψ X m c) ((t.comp e.tendsto_generic).congr (by simp [e.block_eq fun i => F.subset (m i)]))]

theorem generic_iff : (e.ground F).Generic (e.pt x) ↔ F.Generic x := by
  refine ⟨fun h ι _ T ψ X m c => ?_, fun h => e.generic_of_tendsto fun ι _ T ψ X m c => ?_⟩
  · simpa [Function.comp_def, e.block_eq fun i => F.subset (m i)] using
      (h ι _ ψ _ (fun i => ⟨_, m i, rfl⟩) ⟨X, c, rfl⟩).comp e.tendsto_generic
  · simpa [e.block_eq fun i => F.subset (m i)] using h ι T ψ X m c

@[simps toGround pt] def var (v : S.Var) : S'.Var := ⟨e.ground v.toGround, e.pt v.pt, e.generic_iff.2 v.generic⟩

theorem field_var (v : S.Var) : (e.var v).field = v.field.image e.emb := e.adjoin_ground ..

theorem fieldAt_var (v : S.Var) (U : Level G) : (e.var v).fieldAt U = (v.fieldAt U).image e.emb :=
  le_antisymm ((Var.fieldAt_le _).2 ⟨(SubField.gc _).monotone_l (v.const_le_fieldAt U),
      fun _ ⟨_, m, r⟩ _ f => r ▸ ⟨_, v.fieldAt_K m f, (e.K_eq (v.subset m) ..).symm⟩⟩) <|
    (SubField.gc _).l_le <| v.fieldAt_le.2 ⟨(SubField.gc _).le_u ((e.var v).const_le_fieldAt _), fun T m ψ f =>
      SubField.preimage_apply.2 (e.K_eq (v.subset m) v.pt ψ ▸ (e.var v).fieldAt_K ⟨T, m, rfl⟩ f)⟩

end SteinbergRankThree.Surface.Ext
