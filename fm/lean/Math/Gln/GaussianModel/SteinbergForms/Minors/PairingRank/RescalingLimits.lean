import Gln.GaussianModel.SteinbergForms.Cycles.RelationLimits.Main
import Gln.GaussianModel.SteinbergForms.Variety.Limit
import Gln.GaussianModel.SteinbergForms.Variety.Rescaling

noncomputable section
namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter MeasureTheory

variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [Tensor N] [Complete N] [IsRich N] {G : DimGroup} {P Q I ι κ : Type} [MulAction G P] [MulAction G Q]
  [Fintype ι] [Fintype κ] {S : Variety Ω G P} {F : S.Ground} {V : Variety N G Q} {e : G → ℝ} {c : (κ ⊕ κ ≃ ι) → ℝ} {𝒰 : Ultrafilter I} {t : I → Width}

omit [Complete Ω] [Complete N] [IsRich N] in
theorem _root_.SteinbergForms.Frame.IsLim.isLim_map_ultrapower {T : I → Frame Ω G P} {U : Frame (FieldUltrapower 𝒰 Ω) G (I → P)} (h : Frame.IsLim t T U) (j : SitedFieldEmbedding Ω N) :
    Frame.IsLim t (fun i => (T i).map j) (U.map (j.upow 𝒰)) :=
  ⟨h.width, h.sites, have := h.hasLim_space; by simp [h.space], fun x ψ => have := h.hasLim_K x (t · • ψ); by simp [h.K]⟩

theorem alwaysObeys_of_limits [V.Smooth] (h : V.ground.AlwaysObeys e c) (int : Integrable e) (p : ∀ i, (t i).Pos) {W : Variety (FieldUltrapower 𝒰 N) G (I → Q)} (_ : W.Smooth)
    (b : W.bound = V.bound) (n : W.nhd = V.nhd) (F : W.Ground) (lim : F.frames ⊆ limits 𝒰 t fun _ => V) : W.ground.AlwaysObeys e c := by
  have s (i) := (V.rescale_like (p i)).smooth
  refine .of_le (F := F.enlarge ⊤ le_top rich_top) (Ground.IsLim.alwaysObeys (K := fun i => (V.rescale (p i)).ground)
    ⟨fun _ => b.symm, fun _ => n.symm, by simp, fun m => ?_, fun {T T' U U' ψ} m m' l l' d f f' => ?_⟩ int (.of_forall fun i => ?_)) ⟨le_rfl, F.subset⟩ le_rfl int
  · obtain ⟨T, m, l⟩ := lim m
    exact ⟨_, fun i => ⟨_, m i, rfl⟩, fun i => by simp [Frame.rescale, l.width, (p i).isUnit.mul_div_cancel_left], l.sites, l.space, by simp [l.K]⟩
  · simpa using l.D_eq (fun i => V.rescale_limitOf (all := False) (p i)) l' m m' d (b ▸ f.wide) (b ▸ f'.wide)
  have inv (T : Frame N G Q) : (T.rescale (p i)).rescale (p i).inv = T := by
    ext1 <;> simp [Cell.scale_scale (p i), (p i).isUnit.mul_inv_cancel, (p i).isUnit.div_mul_cancel, Frame.rescale, mul_assoc, ← G.vol_mul]
  refine Ground.Hom.alwaysObeys (F' := V.ground) (τ := ⟨t i, .refl _, p i, .id _⟩)
    ⟨.refl _, (·.rescale (p i).inv), id, ?_, fun _ => by simp [Frame.rescale, mul_comm], fun _ => rfl, fun _ _ => Frame.rescale_translate .., fun _ _ => rfl, fun _ => rfl, ?_⟩ rfl rfl rfl int h
  · rintro _ ⟨T, m, rfl⟩; rwa [inv]
  · rintro _ _ ψ ⟨T, -, rfl⟩ ⟨U, -, rfl⟩ - - -
    rw [inv, inv]; exact (Frame.D_rescale ..).trans (congrArg _ (Cell.ext fun _ _ => by simp [p i]; rfl))

variable (F e c) in
def Ground.ObeysOver (j : PartialFieldEmb F.const N) : Prop := ∃ (Q : Type) (_ : MulAction G Q) (V : Variety N G Q) (f : F.Hom V.ground), V.Smooth ∧ V.bound = S.bound ∧
  V.nhd = S.nhd ∧ V.ground.AlwaysObeys e c ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F.const X → f.emb X = j X

theorem Ground.ObeysOver.congr {j k : PartialFieldEmb F.const N} (h : F.ObeysOver e c j) (l : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F.const X → j X = k X) :
    F.ObeysOver e c k := let ⟨Q, _, V, f, s, b, n, h, e⟩ := h; ⟨Q, _, V, f, s, b, n, h, fun x => (e x).trans (l x)⟩

theorem Ground.ObeysOver.limit {j : PartialFieldEmb F.const N} (h : F.ObeysOver e c j) (int : Integrable e) (𝒰 : Ultrafilter I) {τ : I → Scaling G}
    (σ : ∀ i, F.Hom F (τ i)) (aut : ∀ i, (τ i).aut = .refl _) : F.ObeysOver e c (.ulim 𝒰 fun i => j.comp (σ i).emb fun _ _ _ => (σ i).const) := by
  obtain ⟨Q, _, V, f, _, b, n, h, eq⟩ := h
  have l (_ : I) := V.full_limitOf (all := False)
  obtain ⟨W, like, frames⟩ := exists_limit 𝒰 l (fun _ => V.isFull_full) (τ · |>.scale_pos)
  have := like.like.smooth; have := V.full_like.smooth
  have full : V.full.ground.AlwaysObeys e c := .of_le (F := (Ext.ofFull V).ground V.ground) (Ground.Hom.alwaysObeys (F' := V.ground) (τ := 1)
    ⟨.refl _, fun T => T, fun _ => trivial, by simp, by simp, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, by simp⟩ rfl rfl rfl int h)
      (Ground.le_ground _) (fun _ _ X _ => ⟨X, trivial, rfl⟩) int
  let g (i) : F.Hom V.ground (τ i) := f.comp (σ i) le_rfl (one_mul _).symm
  have := (W.exists_frame Width.pos_one).nonempty
  choose! U lim width sites using fun T (m : T ∈ F.frames) => Frame.exists_isLim 𝒰 (T := (g · |>.frame T)) T.width_pos (g · |>.width_eq m) T.countable
    (fun i => ((g i).sites_eq m).le) (T.rk_space ▸ mul_pos T.unit_pos (G.vol_pos T.width_pos) : 0 < rk T.space)
      (.of_forall fun i => by rw [← (g i).map_space m, (g i).emb.rk_eq (F.const_space m)])
  have mem {T} (m : T ∈ F.frames) (i) := V.subset_full ((g i).mem m)
  refine ⟨_, _, W, ⟨.ulim 𝒰 (g · |>.emb), U, fun _ => trivial, fun m => frames.ge ⟨_, mem m, lim _ m⟩, fun m => by simp [width _ m], sites _,
    fun m x => ?_, fun m x => ?_, fun m => by simp [(lim _ m).space, Hom.map_space _ m], fun {T T' ψ} m m' d a a' => ?_⟩, ‹_›, like.bound_eq.trans b, like.nhd_eq.trans n,
    alwaysObeys_of_limits full int (τ · |>.scale_pos) like.like.smooth like.bound_eq like.nhd_eq W.ground frames.le, fun x => by simp [g, eq ((σ _).const x)]⟩
  · exact (lim _ (F.translate_mem m x)).unique (by simpa [Hom.frame_translate _ m, aut] using (lim _ m).translate x)
      ((sites _ (F.translate_mem m x)).trans (sites _ m).symm)
  · exact (lim _ (F.move_mem m x)).unique (by simpa [Hom.frame_move _ m] using (lim _ m).move x) (by simp [sites _ m, sites _ (F.move_mem m x)])
  rw [Scaling.one_app, (lim _ m).D_eq l (lim _ m') (mem m) (mem m') (by rwa [sites _ m, sites _ m']) (b ▸ (width _ m).symm ▸ a.wide) (b ▸ (width _ m').symm ▸ a'.wide)]
  exact congrArg (ulim 𝒰) (funext fun i => ((g i).map_D m m' d a a').trans (congrArg _ (Cell.ext fun _ _ => by simp [aut, (τ i).scale_pos]; rfl)))

end SteinbergForms.Variety
