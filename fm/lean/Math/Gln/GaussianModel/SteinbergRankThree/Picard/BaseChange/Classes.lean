import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.GenericPoint

noncomputable section

namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Hodge.Variety Filter Topology

variable {Ω Ω' E : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] [Tensor E] [Complete E] [IsRich E] {G : HaarGroup}
  {P P' : Type} [MulAction G P] [MulAction G P'] {S : Surface Ω G P} {S' : Surface Ω' G P'} {T U : Frame Ω G P} {α : Profile G} {ε : ℝ}

theorem Var.Map.cl_act {v : S.Var} {v' : S'.Var} [v.Pointed] [v'.Pointed] (φ : v.Map v') (g y) :
    φ.towerHom.cl ((Map.act v g).towerHom.cl y) = (Map.act v' g).towerHom.cl (φ.towerHom.cl y) := by
  suffices (φ.towerHom.comp (Map.act v g).towerHom).cl = ((Map.act v' g).towerHom.comp φ.towerHom).cl by
    rw [Variety.Hom.cl_comp, Variety.Hom.cl_comp] at this; exact congr($this y)
  refine Variety.Hom.cl_congr fun _ => PartialFieldEmb.ext_adjoin ((Map.act v g).towerHom.compEmb φ.towerHom) (φ.towerHom.compEmb (Map.act v' g).towerHom)
    (fun X c => ?_) fun ⟨⟨T, m⟩, ψ⟩ => ?_ <;> change φ.emb (v.act g _) = v'.act g (φ.emb _)
  · rw [v.act_const g c, v'.act_const g (φ.const c)]
  obtain ⟨U, n, -, e⟩ := φ.frame m
  simp only [v.act_K g m, e, v'.act_K g n, Frame.K_smul, Scaling.one_app]

theorem Var.exists_inverse {v v' : S.Var} [v.Pointed] [v'.Pointed] (l : v.GroundLe v'.toGround) (p : v'.pt = v.pt) (c : v'.const = v.const)
    (h : ∀ U α, v'.tower.Fits U α → ∃ T ∈ v.frames, T.width = U.width ∧ ∀ ε > 0, Into v.const ε (v.pad U α) (v.pad T α)) :
    ∃ χ : Variety.Hom v'.variety v.variety, ∀ y, (Map.ofLe l p).towerHom.cl (χ.cl y) = y := by
  have le : v'.field ≤ v.field := by rw [Var.field, l.adjoin_eq, c, p]; exact sup_le v.const_le le_rfl
  have pad {U α} (f : v'.tower.Fits U α) {ε} (e : 0 < ε) : v.variety.Narrow (v'.pad U α) (U.width + 2 * S.bound * α.peak) ε := by
    obtain ⟨T, m, w, h⟩ := h U α f
    have o := f.over.mono c.le le
    have k : v.tower.Fits T α := { f with mem := m, fits := ⟨v.subset m, f.fits.small, w ▸ f.fits.wide⟩ }
    rw [Var.pad, p] at o ⊢
    exact ⟨o, _, w ▸ k.width, (h ε e).covers v.rich o k.over⟩
  obtain ⟨χ, e⟩ : ∃ χ : Variety.Hom v'.variety v.variety, ∀ A : Ω.Sub Unit, χ.emb A = A := by
    refine ⟨PreHom.toHom ⟨.refl _, (c.le ·), (le ·), fun ε e => ⟨1, ?_⟩⟩ (Map.ofLe l p).towerHom.toPreHom fun _ _ => rfl, fun _ => rfl⟩
    rintro _ w - ⟨ι, _, L, α, x, sum, rfl⟩
    obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (Fintype.card ι)
    have (t : Finset ι) : v.variety.Narrow (∏ i ∈ t, v'.pad (L i) (α i)) (∑ i ∈ t, ((L i).width + 2 * S.bound * (α i).peak)) (∑ _ ∈ t, δ) := by
      induction t using Finset.cons_induction with
      | empty => exact .one le_rfl le_rfl
      | cons i t _ k => simpa only [Finset.prod_cons, Finset.sum_cons] using (pad ⟨x.mem i, x.fits i, x.fixes i, x.ne_zero i⟩ d).mul k
    rw [show Sys.map (PartialFieldEmb.refl _).toPPoint _ = _ from Sys.sys_source _, one_mul]
    exact ((this _).mono sum (by simpa using small.le)).2
  refine ⟨χ, fun y => ?_⟩
  have := Variety.Hom.cl_congr (φ := (Map.ofLe l p).towerHom.comp χ) (φ' := .id _) fun A _ => e A
  rw [Variety.Hom.cl_comp, Variety.Hom.cl_id] at this
  exact congr($this y)

theorem Ext.Under.into_of_copy {e : S.Ext S'} {v : S'.Var} (u : e.Under v) (h : T.IsCopy U) (f : S.Fits T α) (m : U ∈ S.frames) (z : α ≠ 0)
    (p : 0 < ε) : Into v.const ε (v.pad (e.frame T) α) (v.pad (e.frame U) α) := by
  have := T.width_pos; have := Divisor.area_pos.2 z
  obtain ⟨δ, q, eq⟩ : ∃ δ > 0, 200 * T.width ^ 2 * δ = ε * α.area := ⟨ε * α.area / (200 * T.width ^ 2), by positivity, by field_simp⟩
  have pos : 0 < δ * T.width ^ 2 := by positivity
  refine (into_of_nearIso (ε := ε / 2) v.rich (u.nearIso_of_matches f.mem m (h.matches f pos) q le_rfl (by simpa [h.width] using pos.le)) ()
    (by simp) (by simp) ?_ ?_).mono (by linarith)
  · rw [S'.exc_K (e.fits ⟨m, f.small, h.width ▸ f.wide⟩)]; exact mul_pos (Frame.unit_pos _) this
  · rw [S'.exc_K (e.fits f), Frame.rk_space, e.width_eq f.mem]; linear_combination (e.frame T).unit / 2 * eq

omit [IsRich Ω] in
variable (S) in
theorem exists_var_over (j : SitedFieldEmbedding Ω E) : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (P' : Type) (_ : MulAction G P')
    (S' : Surface N G P') (e : S.Ext S') (i : SitedFieldEmbedding E N) (v : S'.Var), e.emb = i.comp j ∧ v.const = i.range ∧ v.frames = e.frame '' S.frames ∧
      ∀ T ψ, (∀ x, T.K x ψ = ⊥) → ∀ x, (e.frame T).K x ψ = ⊥ := by
  obtain ⟨R, a, rfl, -, map, all, -⟩ := S.exists_map j
  obtain ⟨𝒰, u⟩ := Ultrafilter.exists_le R.generic
  obtain ⟨S', e, emb, -, -, K⟩ := R.exists_ultrapower₄ 𝒰
  refine ⟨_, _, _, inferInstance, _, _, S', e.comp a, e.emb, ⟨e.ground R.ground, id, Ground.generic_iff.2 ?_⟩, rfl, rfl,
    (congrArg _ all).trans (Set.image_image ..), fun T ψ h x => by simp [K, map, h]⟩
  rintro k U ψ _ f ⟨X, -, rfl⟩ y
  choose T m r using fun i => (f i).1
  obtain rfl := funext r
  have lim (T : Frame E G P) (x : P → P) (ψ) : HasLim fun i => T.K (x i) ψ := .of_on T.countable fun _ => T.on_K ..
  have t (y : P → P) : Tendsto (fun x => exc (Frame.block T ψ (y x)) X) 𝒰 (𝓝 (exc (Frame.block (fun i => e.frame (T i)) ψ y) (e.emb X))) := by
    simpa [emb, Frame.block, K] using tendsto_exc_ultralimit 𝒰 (fun x => pi fun i => (T i).K (y x) (ψ i)) fun _ => X
  refine le_of_forall_pos_le_add fun ε p => le_of_tendsto_of_tendsto (t y) ((t _).add_const ε) (u ?_)
  exact mem_iInf_of_mem k <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem (fun i => (e.fits_iff (m i)).1 (f i).2) <|
    mem_iInf_of_mem X <| mem_iInf_of_mem ε <| mem_iInf_of_mem p fun _ h => h _

open Descent in
theorem exists_base {B : Base G} (C : B.Over) (f : B.v.toGround.Hom S.full.ground) (b : S.bound = B.S.bound) (j : SitedFieldEmbedding Ω E) (l : SitedFieldEmbedding C.k E)
    (comm : ∀ X : B.k.Sub Unit, l (C.base X) = j (f.emb (B.const X))) :
    ∃ (A : Base G) (i : SitedFieldEmbedding E A.k) (h : S.ground.Hom A.v.toGround) (φ : C.SurfaceClass → A.SurfaceClass), Nullstellensatz.FlatExt i ∧
      (∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), h.emb X = A.const (i (j X))) ∧ A.v.frames = h.frame '' S.frames ∧
      (∀ y, C.IsTrue y → A.IsTrue (φ y)) ∧ ∀ g y z, φ y ⬝ A.act g (φ z) = y ⬝ C.act g z := by
  obtain ⟨N, _, _, _, Q, _, R, e, i, w, emb, const, all, bot⟩ := S.full.exists_var_over j
  have mem {ι : Type} [Finite ι] (X : E.Sub ι) : w.const (i X) := const.ge (i.range_self X)
  have u : e.Under w := ⟨e.emb.range_le.2 fun _ _ X => emb ▸ mem (j X), fun m => all.ge ⟨_, m, rfl⟩⟩
  let a := e.comp (.ofFull S)
  have le := (a.ground S.ground).le_enlarge w.const u.const w.rich
  have sub : ((a.ground S.ground).enlarge w.const u.const w.rich).GroundLe w.toGround :=
    ⟨le_rfl, Set.image_subset_iff.2 fun _ m => u.frames (S.subset_full m)⟩
  let v : R.Var := ⟨_, _, w.generic.anti sub⟩
  have := (a.isChange S.ground).pointed inferInstance
  have : v.Pointed := le.pointed
  have : w.Pointed := Ground.GroundLe.pointed (F := v.toGround) sub
  let A : Base G := ⟨E, N, Q, R, v, fun n => (S.connected n).imp fun _ h _ p => have ⟨T, m, r, z⟩ := h _ p
    ⟨_, ⟨T, m, rfl⟩, (a.width_eq m).trans r, bot _ _ z⟩, i, const⟩
  obtain ⟨χ, inv⟩ := v.exists_inverse (v' := w) sub rfl rfl fun _ α f => by
    obtain ⟨U, ⟨T, m, c⟩, rfl⟩ := all.le f.mem
    exact ⟨_, ⟨T, m, rfl⟩, by rw [a.width_eq m, e.width_eq ⟨T, m, c⟩, c.width],
      fun _ => u.into_of_copy c.symm ((e.fits_iff ⟨T, m, c⟩).1 f.fits) (S.subset_full m) f.ne_zero⟩
  let σ := (C.const.transfer (i.comp l)).restrict C.const_eq.le
  have app {ι : Type} [Finite ι] (X : C.k.Sub ι) : σ (C.const X) = i (l X) := C.const.transfer_apply (i.comp l)
  obtain ⟨h, -⟩ := C.ground.exists_between (F'' := w.toGround) (Ground.Hom.comp { e.toHom S.full.ground with
    const _ := u.const (e.emb.range_self _), mem := u.frames } f b.le (one_mul _).symm) C.bound_eq C.nhd_eq C.frames_eq σ
    (fun c => by obtain ⟨X, -, rfl⟩ := C.const_eq.le c; exact (app X).symm ▸ mem _) fun c => by
      obtain ⟨X, -, rfl⟩ := B.const_eq.le c
      exact congr(σ $(C.ground_const X)).trans (((app _).trans congr(i $(comm X))).trans congr($emb (f.emb (B.const X))).symm)
  have ψ : C.v.Map w := .ofHom h (e.bound_eq.trans (b.trans C.bound_eq.symm)).le
  generalize Var.Map.ofLe (v := v) (v' := w) sub rfl = θ at inv
  have dot (y z) : χ.cl y ⬝ z = y ⬝ θ.towerHom.cl z := by simpa [inv] using (θ.towerHom.cl_dot (χ.cl y) z).symm
  have H : χ.cl (ψ.towerHom.cl C.H) = v.H := θ.towerHom.cl_injective (by simp [inv])
  refine ⟨A, .id _, { a.toHom S.ground with const _ := u.const (e.emb.range_self _) }, χ.cl.comp ψ.towerHom.cl, .refl _, fun X => congr($emb X), rfl,
    fun y t => t.map (A' := A) _ H ?_ fun n => χ.nef (ψ.towerHom.nef n), fun g y z => (dot ..).trans ?_⟩
  · change v.H ⬝ χ.cl (ψ.towerHom.cl y) = _
    rw [← H, dot, inv, Variety.Hom.cl_dot]; simp
  · change ψ.towerHom.cl y ⬝ θ.towerHom.cl ((Var.Map.act v g).towerHom.cl (χ.cl (ψ.towerHom.cl z))) = _
    rw [θ.cl_act, inv, ← ψ.cl_act]; simp [Base.act]

end SteinbergRankThree.Surface
