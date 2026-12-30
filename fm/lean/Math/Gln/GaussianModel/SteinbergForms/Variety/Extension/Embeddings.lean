import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Generation

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {G : DimGroup} {P P' P'' : Type}
  [MulAction G P] [MulAction G P'] [MulAction G P''] {S : Variety Ω G P} {S' : Variety Ω' G P'} {S'' : Variety Ω'' G P''} {T T' : Frame Ω G P}
  {ι : Type} [Finite ι] {X : Ω.Sub ι} {ψ : Cell G} {F F₀ : S.Ground} {F' : S'.Ground} {F'' : S''.Ground} {σ τ ρ : Scaling G}

namespace Scaling

instance instGroup : Group (Scaling G) where
  mul σ τ := ⟨σ.scale * τ.scale, τ.aut.trans σ.aut, σ.scale_pos.mul τ.scale_pos, σ.preserving.comp τ.preserving⟩
  inv τ := ⟨τ.scale⁻¹, τ.aut.symm, τ.scale_pos.inv, .symm τ.aut.toHomeomorph.toMeasurableEquiv τ.preserving⟩
  mul_assoc _ _ _ := Scaling.ext (mul_assoc ..) rfl
  one_mul _ := Scaling.ext (one_mul _) rfl
  mul_one _ := Scaling.ext (mul_one _) rfl
  inv_mul_cancel τ := Scaling.ext τ.scale_pos.isUnit.inv_mul_cancel (DFunLike.ext _ _ τ.aut.symm_apply_apply)

@[simp] theorem mul_scale : (σ * τ).scale = σ.scale * τ.scale := rfl
@[simp] theorem mul_aut (g) : (σ * τ).aut g = σ.aut (τ.aut g) := rfl
@[simp] theorem inv_scale : τ⁻¹.scale = τ.scale⁻¹ := rfl
@[simp] theorem inv_aut : τ⁻¹.aut = τ.aut.symm := rfl
theorem mul_app : (σ * τ).app ψ = σ.app (τ.app ψ) := by ext; simp only [mem_app, mul_scale, div_div]; rfl

end Scaling

namespace Variety.Ground.Hom
variable (f : F.Hom F' τ)

@[simps emb frame] def ofLe (l : F₀.GroundFieldLe F) : F₀.Hom F :=
  ⟨.refl _, fun T => T, fun c => l.const c, fun m => l.frames m, by simp, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, by simp⟩

abbrev refl (F : S.Ground) : F.Hom F := ofLe (.refl F)

@[simps emb frame] def restrict (l : F₀.GroundFieldLe F) : F₀.Hom F' τ :=
  ⟨f.emb.restrict l.const, f.frame, fun c => f.const (l.const c), fun m => f.mem (l.frames m), fun m => f.width_eq (l.frames m),
    fun m => f.sites_eq (l.frames m), fun m => f.frame_translate (l.frames m), fun m => f.frame_move (l.frames m), fun m => f.map_space (l.frames m),
    fun m m' => f.map_D (l.frames m) (l.frames m')⟩

@[simps emb frame] def codRestrict (E : S'.Ground) (c : f.emb.range ≤ E.const) (m : f.frame '' F.frames ⊆ E.frames) : F.Hom E τ :=
  { f with const x := c (f.emb.range_self x), mem x := m ⟨_, x, rfl⟩ }

theorem disjoint (m : T ∈ F.frames) (m' : T' ∈ F.frames) : Disjoint (f.frame T).sites (f.frame T').sites ↔ Disjoint T.sites T'.sites := by
  rw [f.sites_eq m, f.sites_eq m']

theorem unit_eq (m : T ∈ F.frames) : (f.frame T).unit * G.vol τ.scale = T.unit := by
  simpa [← f.map_space m, f.emb.rk_eq (F.const_space m), f.width_eq m, T.rk_space, (G.vol_pos T.width_pos).ne', G.vol_mul, ← mul_assoc] using (f.frame T).rk_space.symm

theorem wide (b : S'.bound ≤ S.bound) (m : T ∈ F.frames) (w : S.Wide T ψ) : S'.Wide (f.frame T) (τ.app ψ) := ⟨F'.subset (f.mem m), by
  rw [f.width_eq m, τ.peak_app, ← mul_smul_comm]
  exact mul_le_mul_of_nonneg_left ((smul_le_smul_of_nonneg_right b (show 0 ≤ ψ.peak from ψ.peak_nonneg)).trans w.wide) τ.scale_pos.le⟩

theorem map_D_wide (m : T ∈ F.frames) (m' : T' ∈ F.frames) (d : Disjoint T.sites T'.sites) (w : S.Wide T ψ) (w' : S.Wide T' ψ) :
    F.const (T.D T' ψ) ∧ f.emb (T.D T' ψ) = (f.frame T).D (f.frame T') (τ.app ψ) := by
  refine cell_induction (p := fun ψ => F.const (T.D T' ψ) ∧ f.emb (T.D T' ψ) = (f.frame T).D (f.frame T') (τ.app ψ)) S.nhd_mem
    (fun _ _ a b => ?_) fun g φ s l => ?_
  · rw [τ.app_sup, Frame.D_sup d, Frame.D_sup ((f.disjoint m m').2 d), ← a.2, ← b.2]
    exact ⟨F.const.inf a.1 b.1, f.emb.map_inf a.1 b.1⟩
  have fits {T} (w : S.Wide T ψ) : S.Fits T φ :=
    ⟨w.mem, s, (smul_le_smul_of_nonneg_left (by simpa using Cell.peak_mono l) S.bound_pos.le).trans w.wide⟩
  rw [τ.app_translate, ← Frame.D_translate_right, ← Frame.D_translate_right, ← f.frame_translate m']
  exact ⟨F.const_D m (F.translate_mem m' g) d (fits w) ((fits w').translate g), f.map_D m (F.translate_mem m' g) d (fits w) ((fits w').translate g)⟩

@[simps frame] def comp (f' : F'.Hom F'' σ) (f : F.Hom F' τ) (b : S'.bound ≤ S.bound) (e : ρ = σ * τ) : F.Hom F'' ρ where
  emb := ⟨f'.emb.toPartialRankEmbedding.comp f.emb.toPartialRankEmbedding fun _ _ _ => f.const, fun g _ c =>
    (congrArg _ (f.emb.map_perm g c)).trans (f'.emb.map_perm g (f.const c))⟩
  frame T := f'.frame (f.frame T)
  const c := f'.const (f.const c)
  mem m := f'.mem (f.mem m)
  width_eq m := by rw [f'.width_eq (f.mem m), f.width_eq m, e, Scaling.mul_scale, mul_assoc]
  sites_eq m := (f'.sites_eq (f.mem m)).trans (f.sites_eq m)
  frame_translate m g := by rw [f.frame_translate m, f'.frame_translate (f.mem m), e, Scaling.mul_aut]
  frame_move m g := by rw [f.frame_move m, f'.frame_move (f.mem m)]
  map_space m := (congrArg _ (f.map_space m)).trans (f'.map_space (f.mem m))
  map_D m m' d a a' := (congrArg _ (f.map_D m m' d a a')).trans <| by
    rw [e, Scaling.mul_app]
    exact (f'.map_D_wide (f.mem m) (f.mem m') ((f.disjoint m m').2 d) (f.wide b m a.toWide) (f.wide b m' a'.toWide)).2

@[simp] theorem comp_emb (f' : F'.Hom F'' σ) (b) (e : ρ = σ * τ) : (f'.comp f b e).emb X = f'.emb (f.emb X) := rfl

@[simps const frames] def image (b : S.bound ≤ S'.bound) : S'.Ground where
  const := f.emb.range
  frames := f.frame '' F.frames
  rich := F.rich.range _
  subset := Set.image_subset_iff.2 fun _ m => F'.subset (f.mem m)
  exists_frame p := have ⟨T, m, w⟩ := F.exists_frame (p.div τ.scale_pos); ⟨_, ⟨T, m, rfl⟩, by rw [f.width_eq m, w, τ.scale_pos.isUnit.mul_div_cancel]⟩
  translate_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, F.translate_mem m (τ.aut.symm g), by simp [f.frame_translate m]⟩
  move_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, F.move_mem m g, f.frame_move m g⟩
  const_space := by rintro _ ⟨T, m, rfl⟩; exact f.map_space m ▸ f.emb.range_self (F.const_space m)
  const_D := by
    rintro _ _ ψ ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ d a a'
    obtain ⟨ψ, rfl⟩ := τ.app_bijective.2 ψ
    have w {T} (m : T ∈ F.frames) (a : S'.Fits (f.frame T) (τ.app ψ)) : S.Wide T ψ := ⟨F.subset m,
      (smul_le_smul_of_nonneg_right b (show 0 ≤ ψ.peak from ψ.peak_nonneg)).trans fun i => by simpa [f.width_eq m, mul_left_comm S'.bound, τ.scale_pos i] using a.wide i⟩
    have h := f.map_D_wide m m' ((f.disjoint m m').1 d) (w m a) (w m' a')
    exact h.2 ▸ f.emb.range_self h.1

theorem image_le (b) : (f.image b).GroundFieldLe F' := ⟨f.emb.range_le.2 fun _ _ _ => f.const, Set.image_subset_iff.2 fun _ => f.mem⟩

end Variety.Ground.Hom
end SteinbergForms
