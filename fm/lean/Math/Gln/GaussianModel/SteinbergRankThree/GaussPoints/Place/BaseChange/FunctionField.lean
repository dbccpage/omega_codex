import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.ConstantChange

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

theorem Surface.Ext.exists_hom_of_frames {Ω Ω₁ Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω₁] [Complete Ω₁] [Tensor Ω'] [Complete Ω'] {G : HaarGroup}
    {P P₁ P' : Type} [MulAction G P] [MulAction G P₁] [MulAction G P'] {S : Surface Ω G P} {S₁ : Surface Ω₁ G P₁} {S' : Surface Ω' G P'}
    {F : S.Ground} {F₁ : S₁.Ground} {F' : S'.Ground} {τ} (e : S.Ext S₁) (inj : e.frame.Injective) (fr : F₁.frames = e.frame '' F.frames)
    (f : F.Hom F' τ) (a : PartialFieldEmb F₁.const Ω') (c : ∀ {ι : Type} [Finite ι] {X : Ω₁.Sub ι}, F₁.const X → F'.const (a X))
    (h : ∀ X : Ω.Sub Unit, F.const X → a (e.emb X) = f.emb X) : ∃ g : F₁.Hom F' τ, g.emb = a ∧ ∀ T, g.frame (e.frame T) = f.frame T := by
  obtain ⟨T₀, -⟩ := F.exists_frame one_pos
  obtain ⟨u, k⟩ : ∃ u : _ → Frame Ω' G P', ∀ T, u (e.frame T) = f.frame T := ⟨_, inj.extend_apply _ fun _ => f.frame T₀⟩
  refine ⟨⟨a, u, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, k⟩ <;> rw [fr]
  · rintro _ ⟨T, m, rfl⟩; exact k T ▸ f.mem m
  · rintro _ ⟨T, m, rfl⟩; rw [k, f.width_eq m, e.width_eq (F.subset m)]
  · rintro _ ⟨T, m, rfl⟩; rw [k, f.sites_eq m, e.sites_eq (F.subset m)]
  · rintro _ ⟨T, m, rfl⟩ g; rw [← e.frame_translate (F.subset m), k, k, f.frame_translate m]
  · rintro _ ⟨T, m, rfl⟩ g; rw [← e.frame_move (F.subset m), k, k, f.frame_move m]
  · rintro _ ⟨T, m, rfl⟩; rw [k, e.space_eq (F.subset m), h _ (F.const_space m), f.map_space m]
  rintro _ _ ψ ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ d p p'
  have n := F.subset m; have n' := F.subset m'
  rw [e.disjoint n n'] at d; rw [e.fits_iff n] at p; rw [e.fits_iff n'] at p'
  rw [k, k, e.D_eq n n' d, h _ (F.const_D m m' d p p'), f.map_D m m' d p p']

namespace Gauss.Over
variable [Datum] {Z : Flow} {K L L' Ω : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] [Tensor L'] [Complete L'] [Tensor Ω] {W : Weil Z}
  {σ : Action Z K} {𝓜 : Model W σ} {ι : Type} [Finite ι] {j : SitedFieldEmbedding K L} {j' : SitedFieldEmbedding K L'} (𝓞 : Over 𝓜 j) (𝓞' : Over 𝓜 j')

def ext : 𝓜.S.Ext 𝓞.S where
  emb := 𝓞.old
  pt := .id _
  frame := (·.map 𝓞.old)
  bound_eq := congrArg (·.bound) 𝓞.toFrames_eq
  nhd_eq := congrArg (·.nhd) 𝓞.toFrames_eq
  mem m := by rw [𝓞.toFrames_eq]; exact ⟨_, m, rfl⟩
  width_eq _ := rfl
  sites_eq _ := rfl
  frame_translate _ _ := rfl
  frame_move _ _ := Frame.map_move ..
  space_eq _ := rfl
  K_eq _ _ _ := rfl
  D_eq _ _ _ _ := Frame.D_map ..

theorem frames_eq_image : 𝓞.v.frames = (·.map 𝓞.old) '' 𝓜.v.frames := by rw [𝓞.frames_eq, 𝓜.frames_eq, 𝓞.toFrames_eq]

theorem map_mem {T} (m : T ∈ 𝓜.v.frames) : T.map 𝓞.old ∈ 𝓞.v.frames := 𝓞.frames_eq_image.ge ⟨T, m, rfl⟩

theorem const_self (X : L.Sub ι) : 𝓞.v.const (𝓞.const X) := 𝓞.const_eq.ge (𝓞.const.range_self X)

theorem const_baseChange {X : 𝓜.Fn.Sub ι} (c : 𝓜.v.const X) : 𝓞.v.const (𝓞.old X) := by
  obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact 𝓞.const_compatibility X ▸ 𝓞.const_self _

theorem baseChange_K (T : Frame 𝓜.Fn 𝔾 𝓜.P) (ψ) : 𝓞.old (T.K 𝓜.v.pt ψ) = (T.map 𝓞.old).K 𝓞.v.pt ψ := by rw [𝓞.pt_eq]; rfl

def toMap : 𝓜.v.Map 𝓞.v where
  emb := 𝓞.old.toPartialFieldEmb _
  bound_le := 𝓞.ext.bound_eq.le
  const := 𝓞.const_baseChange
  frame m := ⟨_, 𝓞.map_mem m, (one_mul _).symm, fun ψ => by rw [Scaling.one_app]; exact 𝓞.baseChange_K _ ψ⟩

def toHom : 𝓜.v.toGround.Hom 𝓞.v.toGround :=
  (𝓞.ext.toHom _).codRestrict _ ((PartialFieldEmb.range_le _).2 fun _ _ _ => 𝓞.const_baseChange) 𝓞.frames_eq_image.ge

theorem mem_subField {N : SubField 𝓞.F} (c : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), N (𝓞.const X))
    (o : ∀ T ∈ 𝓜.v.frames, ∀ ψ, N (𝓞.old (T.K 𝓜.v.pt ψ))) (X : 𝓞.F.Sub ι) : N X := by
  refine 𝓞.v.field_le.2 ⟨𝓞.const_eq.trans_le (𝓞.const.range_le.2 fun _ _ => c), ?_⟩ (𝓞.field_eq.ge trivial)
  rw [𝓞.frames_eq_image]; rintro _ ⟨T, m, rfl⟩ ψ; exact 𝓞.baseChange_K T ψ ▸ o T m ψ

theorem emb_ext (f g : SitedFieldEmbedding 𝓞.F Ω) (c : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), f (𝓞.const X) = g (𝓞.const X))
    (o : ∀ X : 𝓜.Fn.Sub Unit, f (𝓞.old X) = g (𝓞.old X)) (X : 𝓞.F.Sub ι) : f X = g X :=
  𝓞.mem_subField (N := .equalizer f g) c (fun _ _ _ => o _) X

theorem act_original (g) (X : 𝓜.Fn.Sub ι) : 𝓞.v.act g (𝓞.old X) = 𝓞.old (𝓜.v.act g X) := by
  refine PartialFieldEmb.ext_adjoin (((𝓞.v.act g).after 𝓞.old fun _ _ _ => 𝓞.field_eq.ge trivial).toPartialFieldEmb 𝓜.v.field) (𝓞.old.compPartialFieldEmb (𝓜.v.act g))
    (fun X c => (𝓞.v.act_const g (𝓞.const_baseChange c)).trans (congrArg _ (𝓜.v.act_const g c).symm)) (fun ⟨⟨T, m⟩, ψ⟩ => ?_) (𝓜.field_eq.ge trivial)
  change 𝓞.v.act g (𝓞.old (T.K _ ψ)) = 𝓞.old (𝓜.v.act g (T.K _ ψ))
  rw [𝓞.baseChange_K, 𝓞.v.act_K g (𝓞.map_mem m), 𝓜.v.act_K g m, 𝓞.pt_eq]; rfl

section Twisted
variable (φ : W.pairs) (e : SitedFieldEmbedding L L') (h : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), e (j X) = j' (σ φ.1.1 X))
include h

theorem exists_hom : ∃ f : 𝓞.v.toGround.Hom 𝓞'.v.toGround (scaling φ.1), (∀ {ι : Type} [Finite ι] (X : L.Sub ι), f.emb (𝓞.const X) = 𝓞'.const (e X)) ∧
    ∀ T, f.frame (T.map 𝓞.old) = ((𝓜.sym φ).frame T).map 𝓞'.old := by
  obtain ⟨a, k⟩ : ∃ a : PartialFieldEmb 𝓞.v.const 𝓞'.F, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), a (𝓞.const X) = 𝓞'.const (e X) :=
    ⟨(𝓞.const.transfer (𝓞'.const.comp e)).restrict 𝓞.const_eq.le, fun _ => 𝓞.const.transfer_apply (𝓞'.const.comp e)⟩
  obtain ⟨f, rfl, r⟩ := 𝓞.ext.exists_hom_of_frames (Frame.map_injective _) 𝓞.frames_eq_image (𝓞'.toHom.comp (𝓜.sym φ) le_rfl (one_mul _).symm) a
    (fun c => by obtain ⟨X, -, rfl⟩ := 𝓞.const_eq.le c; exact (k X).symm ▸ 𝓞'.const_self _) fun X c => by
      change a (𝓞.old X) = 𝓞'.old ((𝓜.sym φ).emb X)
      rw [𝓜.sym_emb φ c]
      obtain ⟨X, rfl⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le c)
      rw [𝓜.act_const, const_compatibility, const_compatibility, k, h]
  exact ⟨f, k, r⟩

theorem exists_emb : ∃ f : SitedFieldEmbedding 𝓞.F 𝓞'.F, (∀ {ι : Type} [Finite ι] (X : 𝓜.Fn.Sub ι), f (𝓞.old X) = 𝓞'.old (𝓜.act φ X)) ∧
    ∀ {ι : Type} [Finite ι] (X : L.Sub ι), f (𝓞.const X) = 𝓞'.const (e X) := by
  obtain ⟨f, a, b⟩ := 𝓞.exists_hom 𝓞' φ e h
  obtain ⟨τ, c, k⟩ := 𝓞.v.exists_hom 𝓞'.v f
  let g := τ.after (.id _) fun _ _ _ => 𝓞.field_eq.ge trivial
  have const {ι : Type} [Finite ι] (X : L.Sub ι) : g (𝓞.const X) = 𝓞'.const (e X) := (c (𝓞.const_self X)).trans (a X)
  refine ⟨g, fun X => SitedFieldEmbedding.ext_adjoin (g.comp 𝓞.old) (𝓞'.old.comp (𝓜.act φ)) (fun X c => ?_) (fun ⟨⟨T, m⟩, ψ⟩ => ?_) (𝓜.field_eq.ge (X := X) trivial), const⟩
  · obtain ⟨X, rfl⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le c)
    simp only [SitedFieldEmbedding.comp_apply, 𝓜.act_const, const_compatibility, const, h]
  change τ (𝓞.old (T.K _ ψ)) = 𝓞'.old (𝓜.act φ (T.K _ ψ))
  rw [𝓜.act_K φ (𝓜.v.subset m), baseChange_K, baseChange_K, k _ (𝓞.map_mem m), b]

end Twisted

variable (e : SitedFieldEmbedding L L') (h : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), e (j X) = j' X)

include h in
theorem exists_map : ∃ f : SitedFieldEmbedding 𝓞.F 𝓞'.F, (∀ {ι : Type} [Finite ι] (X : 𝓜.Fn.Sub ι), f (𝓞.old X) = 𝓞'.old X) ∧
    ∀ {ι : Type} [Finite ι] (X : L.Sub ι), f (𝓞.const X) = 𝓞'.const (e X) := by
  simpa only [Action.one_apply] using 𝓞.exists_emb 𝓞' 1 e fun X => (h X).trans (congrArg _ (σ.one_apply X).symm)

def map : SitedFieldEmbedding 𝓞.F 𝓞'.F := (𝓞.exists_map 𝓞' e h).choose

@[simp] theorem map_baseChange₂ (X : 𝓜.Fn.Sub ι) : 𝓞.map 𝓞' e h (𝓞.old X) = 𝓞'.old X := (𝓞.exists_map 𝓞' e h).choose_spec.1 X

@[simp] theorem map_const (X : L.Sub ι) : 𝓞.map 𝓞' e h (𝓞.const X) = 𝓞'.const (e X) := (𝓞.exists_map 𝓞' e h).choose_spec.2 X

def varMap : 𝓞.v.Map 𝓞'.v where
  emb := (𝓞.map 𝓞' e h).toPartialFieldEmb _
  bound_le := (𝓞'.ext.bound_eq.trans 𝓞.ext.bound_eq.symm).le
  const c := by obtain ⟨X, rfl⟩ := 𝓞.const.range_apply.1 (𝓞.const_eq.le c); exact (congrArg _ (𝓞.map_const 𝓞' e h X)).mpr (𝓞'.const_self _)
  frame n := by
    obtain ⟨T, m, rfl⟩ := 𝓞.frames_eq_image.le n
    exact ⟨_, 𝓞'.map_mem m, (one_mul _).symm, fun ψ => by rw [Scaling.one_app, ← baseChange_K, ← baseChange_K]; exact 𝓞.map_baseChange₂ 𝓞' e h _⟩

theorem map_act (g) (X : 𝓞.F.Sub ι) : 𝓞.map 𝓞' e h (𝓞.v.act g X) = 𝓞'.v.act g (𝓞.map 𝓞' e h X) :=
  𝓞.emb_ext ((𝓞.map 𝓞' e h).comp ((𝓞.v.act g).after (.id _) fun _ _ _ => 𝓞.field_eq.ge trivial))
    ((𝓞'.v.act g).after (𝓞.map 𝓞' e h) fun _ _ _ => 𝓞'.field_eq.ge trivial) (fun X => by simp [Surface.Var.act_const, const_self])
    (fun X => by simp [act_original]) X

end Gauss.Over
end SteinbergRankThree
