import Gln.GaussianModel.SteinbergForms.Cycles.Ultralimits
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarProperties
import Gln.GaussianModel.SteinbergForms.Variety.Similarity
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Ultraproduct
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Cycle
variable {Ω Ω' Ω₁ Ω₂ : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω₁] [Complete Ω₁] [Tensor Ω₂] [Complete Ω₂] {G : DimGroup}
  {P P' P₁ P₂ ι n : Type} [MulAction G P] [MulAction G P'] [MulAction G P₁] [MulAction G P₂] [Fintype ι] [Finite n] {S : Variety Ω G P}
  {S' : Variety Ω' G P'} {S₁ : Variety Ω₁ G P₁} {S₂ : Variety Ω₂ G P₂} {F : S.Ground} {F' : S'.Ground} {τ : Scaling G} {𝒰 𝒱 : Ultrafilter ℕ}
set_option linter.unusedSectionVars false

namespace Variety

theorem Ext.injOn_frame (e : S.Ext S') : S.frames.InjOn e.frame := fun T m U k h => by
  have inj {X Y : Ω.Sub Unit} (h : e.emb X = e.emb Y) : X = Y := by simpa using h
  have s : T.space = U.space := inj (by rw [← e.space_eq m, h, e.space_eq k])
  have w : T.width = U.width := by rw [← e.width_eq m, h, e.width_eq k]
  refine Frame.ext s (funext₂ fun x ψ => inj (by rw [← e.K_eq m, h, e.K_eq k])) w ?_ (by rw [← e.sites_eq m, h, e.sites_eq k])
  exact mul_right_cancel₀ (G.vol_pos T.width_pos).ne' (by rw [← T.rk_space, s, w, U.rk_space])

theorem Ground.Hom.nonempty_over (f : F.Hom F' τ) (e₁ : S.Ext S₁) (e₂ : S'.Ext S₂) {F₁ : S₁.Ground} {F₂ : S₂.Ground}
    (m₁ : F₁.frames = e₁.frame '' F.frames) (m₂ : F₂.frames = e₂.frame '' F'.frames) (σ : PartialFieldEmb F₁.const Ω₂)
    (c : ∀ {ι : Type} [Finite ι] {X : Ω₁.Sub ι}, F₁.const X → F₂.const (σ X)) (h : ∀ X : Ω.Sub Unit, F.const X → σ (e₁.emb X) = e₂.emb (f.emb X)) :
    Nonempty (F₁.Hom F₂ τ) := by
  have : Nonempty (Frame Ω G P) := (F.exists_frame Width.pos_one).nonempty
  have i {T} (m : T ∈ F.frames) : Function.invFunOn e₁.frame S.frames (e₁.frame T) = T := e₁.injOn_frame.leftInvOn_invFunOn (F.subset m)
  have s {T} (m : T ∈ F.frames) := F'.subset (f.mem m)
  refine ⟨σ, fun U => e₂.frame (f.frame (Function.invFunOn e₁.frame S.frames U)), c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [m₁]
  · rintro _ ⟨T, m, rfl⟩; rw [i m, m₂]; exact ⟨_, f.mem m, rfl⟩
  · rintro _ ⟨T, m, rfl⟩; rw [i m, e₂.width_eq (s m), f.width_eq m, e₁.width_eq (F.subset m)]
  · rintro _ ⟨T, m, rfl⟩; rw [i m, e₂.sites_eq (s m), f.sites_eq m, e₁.sites_eq (F.subset m)]
  · rintro _ ⟨T, m, rfl⟩ g; rw [← e₁.frame_translate (F.subset m), i m, i (F.translate_mem m g), f.frame_translate m, e₂.frame_translate (s m)]
  · rintro _ ⟨T, m, rfl⟩ g; rw [← e₁.frame_move (F.subset m), i m, i (F.move_mem m g), f.frame_move m, e₂.frame_move (s m)]
  · rintro _ ⟨T, m, rfl⟩; rw [i m, e₁.space_eq (F.subset m), h _ (F.const_space m), f.map_space m, e₂.space_eq (s m)]
  · rintro _ _ ψ ⟨T, m, rfl⟩ ⟨U, k, rfl⟩ d a a'
    rw [e₁.sites_eq (F.subset m), e₁.sites_eq (F.subset k)] at d
    have w {T} (m : T ∈ F.frames) (a : S₁.Fits (e₁.frame T) ψ) : S.Fits T ψ :=
      ⟨F.subset m, e₁.nhd_eq ▸ a.small, e₁.bound_eq ▸ e₁.width_eq (F.subset m) ▸ a.wide⟩
    rw [i m, i k, e₁.D_eq (F.subset m) (F.subset k) d, h _ (F.const_D m k d (w m a) (w k a')), f.map_D m k d (w m a) (w k a'),
      e₂.D_eq (s m) (s k) ((f.disjoint m k).2 d)]

structure Ground.Power (F : S.Ground) (𝒰 : Ultrafilter ℕ) where
  variety : Variety (FieldUltrapower 𝒰 Ω) G (ℕ → P)
  ext : S.Ext variety
  emb_eq : ext.emb = udiag 𝒰 Ω
  frames_eq : variety.frames = ext.frame '' S.frames
  K_eq (T x ψ) : (ext.frame T).K x ψ = ulim 𝒰 fun i => T.K (x i) ψ

namespace Ground.Power

instance instNonempty : Nonempty (F.Power 𝒰) := have ⟨S', e, a, _, b, c⟩ := S.exists_ultrapower₃ 𝒰; ⟨S', e, a, b, c⟩

variable (W : F.Power 𝒰)

def ground : W.variety.Ground := (W.ext.ground F).enlarge (F.const.upow 𝒰) (by simpa [W.emb_eq] using SubField.image_udiag_le F.const) (F.rich.upow 𝒰)

theorem like : W.variety.Like S := W.ext.target_like W.frames_eq.le
instance [S.Smooth] : W.variety.Smooth := W.like.smooth

theorem frame {T} (m : T ∈ F.frames) : Frame.IsLim 1 (fun _ => T) (W.ext.frame T) :=
  ⟨by simp [W.ext.width_eq (F.subset m)], fun _ => (W.ext.sites_eq (F.subset m)).ge, by simp [W.ext.space_eq (F.subset m), W.emb_eq], by simp [W.K_eq]⟩

theorem isLim : Ground.IsLim (fun _ => F) W.ground where
  bound_eq _ := W.ext.bound_eq.symm
  nhd_eq _ := W.ext.nhd_eq.symm
  const := rfl
  frames := by rintro _ ⟨T, m, rfl⟩; exact ⟨_, fun _ => m, W.frame m⟩
  D_eq m m' h h' d f f' := by
    simpa using Frame.IsLim.D_eq (S := fun _ => S) (fun _ => (Ext.refl S).limitOf (all := False) (by simp)) h h' (fun i => F.subset (m i))
      (fun i => F.subset (m' i)) d (W.ext.bound_eq ▸ f.wide) (W.ext.bound_eq ▸ f'.wide)

def hom : F.Hom W.ground := { W.ext.toHom F with const c := by simpa [ground, W.emb_eq] using c }

theorem nonempty_hom (W' : F'.Power 𝒰) (f : F.Hom F' τ) : Nonempty (W.ground.Hom W'.ground τ) := by
  have e {ι} [Finite ι] (X : ℕ → Ω.Sub ι) := (PartialFieldEmb.exists_uprod 𝒰 fun _ => f.emb).choose_spec X
  refine f.nonempty_over W.ext W'.ext rfl rfl (PartialFieldEmb.exists_uprod 𝒰 fun _ => f.emb).choose ?_ fun X c => ?_
  · rintro _ _ _ ⟨X, _, c, rfl⟩; erw [e X c]; exact SubField.uprod_ultralimit (.of_forall fun i => f.const (c i))
  · rw [W.emb_eq, W'.emb_eq, ← ulim_const_eq_ultrapowerDiagonal, ← ulim_const_eq_ultrapowerDiagonal]; exact e _ fun _ => c

theorem exists_flatten (W' : W.ground.Power 𝒱) : ∃ (𝒲 : _) (W'' : F.Power 𝒲), Nonempty (W'.ground.Hom W''.ground) := by
  let 𝒲 := (uiter 𝒱 fun _ => 𝒰).map Nat.pairEquiv
  have t : Tendsto Nat.pairEquiv.symm 𝒲 (uiter 𝒱 fun _ => 𝒰) := tendsto_map' (by rw [Equiv.symm_comp_self]; exact tendsto_id)
  obtain ⟨W''⟩ : Nonempty (F.Power 𝒲) := inferInstance
  refine ⟨𝒲, W'', (Hom.refl F).nonempty_over (W'.ext.comp W.ext) W''.ext (Set.image_image ..) rfl
    (((FieldUltraproduct.reindex (fun _ => Ω) t).comp (FieldUltraproduct.flatten 𝒱 (fun _ => 𝒰) fun _ _ => Ω)).toPartialFieldEmb _) (fun c => ?_) fun X _ => ?_⟩
  · obtain ⟨X, _, x, e⟩ := (FieldUltraproduct.uprod_flatten (F := fun _ _ => F.const)).2 c
    change F.const.upow 𝒲 (FieldUltraproduct.reindex (fun _ => Ω) t (FieldUltraproduct.flatten 𝒱 (fun _ => 𝒰) (fun _ _ => Ω) _))
    rw [← e, FieldUltraproduct.reindex_ultralimit]; exact SubField.uprod_ultralimit (.of_forall fun _ => x _)
  · change FieldUltraproduct.reindex _ t (FieldUltraproduct.flatten _ _ _ (W'.ext.emb (W.ext.emb X))) = W''.ext.emb X
    simp only [W.emb_eq, W'.emb_eq, W''.emb_eq, ← ulim_const_eq_ultrapowerDiagonal]; rw [FieldUltraproduct.flatten_ultralimit, FieldUltraproduct.reindex_ultralimit]

theorem exists_tuple {T : Tuple Ω G P ι} (m : ∀ a, T.frame a ∈ F.frames) :
    ∃ T', Tuple.IsLim (𝒰 := 𝒰) (fun _ => F) (fun _ => T) T' ∧ T'.sites = T.sites ∧ ∀ a, T'.frame a ∈ W.ground.frames :=
  ⟨T.map W.hom m, ⟨fun _ => m, fun a => W.frame (m a)⟩, T.map_sites .., fun a => W.hom.mem (m a)⟩

theorem exists_stop {T : Stop Ω G P ι} {v} (s : T.IsSlim F v) :
    ∃ T', Stop.IsLim (fun _ => F) (fun _ => T) T' ∧ T'.sites = T.sites ∧ T'.IsSlim W.ground v :=
  have ⟨T', h, e, m⟩ := W.exists_tuple s.mem
  ⟨⟨T', T.cell⟩, ⟨h, fun _ => rfl⟩, e, m, fun a => h.width 0 a ▸ s.width a, W.ext.nhd_eq ▸ s.small, W.ext.bound_eq ▸ s.peak⟩

theorem exists_path {l : List (Stop Ω G P ι)} {v U} (p : IsPath F v U l) :
    ∃ l', LimPath (fun _ => F) (fun _ => l) l' ∧ IsPath W.ground v U l' ∧ (∀ j, sitesOf (l'.drop j) = sitesOf (l.drop j)) ∧
      ∀ T T', Stop.IsLim (fun _ => F) (fun _ => T) T' → T'.sites = T.sites →
        Stop.IsLim (fun _ => F) (fun _ => l.getLastD T) (l'.getLastD T') ∧ (l'.getLastD T').sites = (l.getLastD T).sites := by
  induction l generalizing U with
  | nil => exact ⟨[], .nil, trivial, by simp +contextual⟩
  | cons T l i =>
    obtain ⟨T', t, e, s⟩ := W.exists_stop p.1; obtain ⟨l', h, q, k, z⟩ := i p.2.2
    exact ⟨_, h.cons t, ⟨s, e ▸ p.2.1, e ▸ q⟩, (fun | 0 => congr($e ∪ $(k 0)) | j + 1 => k j), fun _ _ _ _ => by simpa only [List.getLastD_cons] using z T T' t e⟩

end Ground.Power
end Variety
end SteinbergForms
