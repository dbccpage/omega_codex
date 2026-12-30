import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety
import Gln.GaussianModel.SteinbergForms.Variety.BaseChange.OverFunctionField
import Gln.GaussianModel.SteinbergForms.Variety.Similarity

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Variety

variable {G : DimGroup}

namespace Variety
variable {Ω Ω' N : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor N] [Complete N] {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Variety Ω G P} {S' : Variety Ω' G P'}

theorem exists_variety_ultrapower_generic [IsRich Ω] (S : Variety Ω G P) : ∃ (S' : Variety (FieldUltrapower (.of S.generic) Ω) G (P → P)) (e : S.Ext S'),
    e.emb = udiag _ Ω ∧ (e.ground S.ground).Generic id := by
  obtain ⟨S', e, emb, -, -, K⟩ := S.exists_ultrapower₃ (.of S.generic)
  refine ⟨S', e, emb, Ground.generic_iff.2 ?_⟩
  rintro k U ψ _ f ⟨X, -, rfl⟩ y
  choose T m r using fun i => (f i).1
  obtain rfl := funext r
  have _ (T : Frame Ω G P) (x : P → P) (ψ) : HasLim fun i => T.K (x i) ψ := .of_on T.countable fun _ => T.on_K ..
  have t (y : P → P) : Tendsto (fun x => exc (Frame.block T ψ (y x)) X) (Ultrafilter.of S.generic)
      (𝓝 (exc (Frame.block (fun i => e.frame (T i)) ψ y) (e.emb X))) := by
    simpa [emb, Frame.block, K] using tendsto_exc_ultralimit (.of S.generic) (fun x => pi fun i => (T i).K (y x) (ψ i)) fun _ => X
  exact le_of_forall_pos_le_add fun ε p => le_of_tendsto_of_tendsto (t y) ((t id).add_const ε) <| Ultrafilter.of_le S.generic <|
    mem_iInf_of_mem k <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem (fun i => (e.fits_iff (m i)).1 (f i).2) <|
      mem_iInf_of_mem X <| mem_iInf_of_mem ε <| mem_iInf_of_mem p fun _ h => h _

theorem Ext.exists_point [IsRich N] (e : S.Ext S') (i : e.frame.Injective) (F : S.Ground) (v : S'.Var) (fr : v.frames = e.frame '' F.frames)
    (x : SitedFieldEmbedding Ω N) (ρ : PartialFieldEmb v.const N) (h : ∀ X : Ω.Sub Unit, F.const X → ρ (e.emb X) = x X) :
    ∃ (𝒰 : Ultrafilter P) (y : PartialFieldEmb v.field (FieldUltrapower 𝒰 N)), ∀ {ι : Type} [Finite ι] {X : Ω'.Sub ι}, v.const X → y X = udiag 𝒰 N (ρ X) := by
  obtain ⟨S₁, a, rfl, -⟩ := S.exists_map x
  obtain ⟨S₂, b, d, g⟩ := S₁.exists_variety_ultrapower_generic
  obtain ⟨f, r, -⟩ := e.exists_lift i fr (((b.comp a).toHom F).codRestrict (b.ground S₁.ground)
    ((PartialFieldEmb.range_le _).2 fun _ _ X _ => ⟨a.emb X, trivial, rfl⟩) (Set.image_subset_iff.2 fun _ m => ⟨_, a.mem (F.subset m), rfl⟩))
    (b.emb.compPartialFieldEmb ρ) ((PartialFieldEmb.range_le _).2 fun _ _ X _ => ⟨ρ X, trivial, rfl⟩) fun X c => congrArg (b.emb ·) (h X c)
  obtain ⟨y, c, -⟩ := v.exists_hom ⟨_, _, g⟩ f
  exact ⟨_, y, fun k => by rw [c k, r, ← d]; rfl⟩

end Variety

namespace Functions
variable {Φ Φ' : Type} [Group Φ] [TopologicalSpace Φ] [Group Φ'] [TopologicalSpace Φ'] {E E' Fn Fn' : Lin} [Tensor E] [Complete E] [Tensor E']
  [Complete E'] [Tensor Fn] [Complete Fn] [Tensor Fn'] [Complete Fn'] {𝓕 : Functions G Φ E Fn} {𝓕' : Functions G Φ' E' Fn'}

variable (𝓕 Φ' E') in
structure Larger where
  incl : SitedFieldEmbedding E E'
  proj : Φ' →ₜ* Φ
  base : Action Φ' E'
  base_incl {ι : Type} [Finite ι] (φ) (X : E.Sub ι) : base φ (incl X) = incl (𝓕.base (proj φ) X)
  exists_translate (g) : ∃ φ, (∀ {ι : Type} [Finite ι] (X : E'.Sub ι), base φ X = X) ∧ 𝓕.act (proj φ) = 𝓕.translate g ∧
    (𝓕.scaling (proj φ)).scale = 1 ∧ ∀ u, (𝓕.scaling (proj φ)).aut u = g⁻¹ * u * g
  Fr : Width → Φ'
  continuous_Fr : Continuous Fr
  Fr_add (s t) : Fr (s + t) = Fr s * Fr t
  Fr_comm (s φ) : Fr s * φ = φ * Fr s
  proj_Fr (s) : proj (Fr s) = 𝓕.Fr s

structure Framed.Extends (𝓜 : 𝓕.Framed) (𝓜' : 𝓕'.Framed) (L : 𝓕.Larger Φ' E') extends 𝓜.S.Ext 𝓜'.S where
  frames_eq : 𝓜'.S.frames = frame '' 𝓜.S.frames
  injective : frame.Injective
  bijective : Function.Bijective pt
  pt_generic : pt 𝓜.v.pt = 𝓜'.v.pt
  base_eq : 𝓕'.base = L.base
  Fr_eq : 𝓕'.Fr = L.Fr
  scaling_eq (φ) : 𝓕'.scaling φ = 𝓕.scaling (L.proj φ)
  emb_const {ι : Type} [Finite ι] (X : E.Sub ι) : emb (𝓕.const X) = 𝓕'.const (L.incl X)
  emb_act {ι : Type} [Finite ι] (φ) (X : Fn.Sub ι) : emb (𝓕.act (L.proj φ) X) = 𝓕'.act φ (emb X)
  emb_translate {ι : Type} [Finite ι] (g) (X : Fn.Sub ι) : emb (𝓕.translate g X) = 𝓕'.translate g (emb X)
  frame_sym (φ T) : frame ((𝓜.sym (L.proj φ)).frame T) = (𝓜'.sym φ).frame (frame T)

theorem Framed.Extends.like {𝓜 : 𝓕.Framed} {𝓜' : 𝓕'.Framed} {L} (e : 𝓜.Extends 𝓜' L) : 𝓜'.S.Like 𝓜.S := e.target_like e.frames_eq.le

theorem Framed.exists_extends [IsRich Fn] [IsRich E'] (𝓜 : 𝓕.Framed) (L : 𝓕.Larger Φ' E') :
    ∃ (Fn' : Lin) (_ : Tensor Fn') (_ : Complete Fn') (_ : IsRich Fn') (𝓕' : Functions G Φ' E' Fn') (𝓜' : 𝓕'.Framed), Nonempty (𝓜.Extends 𝓜' L) := by
  obtain ⟨N, _, _, rich, S, e, i, v, pt, inj, fr, const, frames, generic, top, comm⟩ :=
    𝓜.v.exists_extend 𝓜.frames_eq 𝓜.field_eq ((𝓕.const.transfer L.incl).restrict 𝓜.const_eq.le)
  replace comm {ι : Type} [Finite ι] (X : E.Sub ι) : e.emb (𝓕.const X) = i (L.incl X) :=
    (comm (𝓜.const_eq.ge (𝓕.const.range_self X))).trans (congrArg _ (𝓕.const.transfer_apply _))
  have image : v.frames = e.frame '' 𝓜.v.frames := by rw [frames, fr, 𝓜.frames_eq]
  have ker {T} (m : T ∈ 𝓜.S.frames) (ψ) : (e.frame T).K v.pt ψ = e.emb (T.K 𝓜.v.pt ψ) := generic ▸ e.K_eq m _ ψ
  have mem {T} (φ) (m : T ∈ 𝓜.S.frames) := 𝓜.v.subset ((𝓜.sym φ).mem (𝓜.frames_eq.ge m))
  have gen {p : N.Sub Unit → Prop} (k : ∀ X, p (e.emb X)) (q : v.frames × Cell G) : p (q.1.1.K v.pt q.2) := by
    obtain ⟨T, m, r⟩ := fr.le (v.subset q.1.2); rw [← r, ker m]; exact k _
  have ext (a b : SitedFieldEmbedding N N) (h : ∀ {ι : Type} [Finite ι] (X : E'.Sub ι), a (i X) = b (i X)) (k : ∀ X : Fn.Sub Unit, a (e.emb X) = b (e.emb X))
      {ι : Type} [Finite ι] (X : N.Sub ι) : a X = b X :=
    SitedFieldEmbedding.ext_adjoin a b (fun _ c => by obtain ⟨X, -, rfl⟩ := const.le c; exact h X) (gen (p := fun X => a X = b X) k) (top.ge trivial)
  have (φ : Φ') : ∃ (s : v.toGround.Hom v.toGround (𝓕.scaling (L.proj φ))) (ρ : SitedFieldEmbedding N N),
      (∀ T, s.frame (e.frame T) = e.frame ((𝓜.sym (L.proj φ)).frame T)) ∧
      (∀ {ι : Type} [Finite ι] {X : N.Sub ι}, v.const X → ρ X = s.emb X) ∧ (∀ {ι : Type} [Finite ι] (X : E'.Sub ι), ρ (i X) = i (L.base φ X)) ∧
        ∀ T ∈ v.frames, ∀ ψ, ρ (T.K v.pt ψ) = (s.frame T).K v.pt ((𝓕.scaling (L.proj φ)).app ψ) := by
    let g := (e.toHom 𝓜.v.toGround).codRestrict v.toGround ((PartialFieldEmb.range_le _).2 fun _ _ _ c => by
      obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact const.ge ⟨_, trivial, (comm X).symm⟩) image.ge
    obtain ⟨s, a, b⟩ := e.exists_lift (F' := v.toGround) inj image (g.comp (𝓜.sym (L.proj φ)) le_rfl (one_mul _).symm)
      ((i.transfer (i.comp (L.base φ))).restrict const.le) ((PartialFieldEmb.range_le _).2 fun _ _ _ _ => const.ge (i.range_self _)) fun _ c => by
        obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c
        change i.transfer (i.comp (L.base φ)) (e.emb (𝓕.const X)) = e.emb ((𝓜.sym _).emb (𝓕.const X))
        rw [𝓜.sym_emb _ (X := 𝓕.const X) c]; simp [comm, L.base_incl]
    obtain ⟨ρ, c, k⟩ := v.exists_hom v s
    exact ⟨s, ρ.after (.id _) fun _ _ _ => top.ge trivial, b, c,
      fun X => (c (const.ge (i.range_self X))).trans (congr($a (i X)).trans (i.transfer_apply (X := X) (i.comp (L.base φ)))), k⟩
  choose sym ρ frame emb new kernel using this
  have old (φ) {ι : Type} [Finite ι] (X : Fn.Sub ι) : ρ φ (e.emb X) = e.emb (𝓕.act (L.proj φ) X) := by
    refine SitedFieldEmbedding.ext_adjoin ((ρ φ).comp e.emb) (e.emb.comp (𝓕.act _)) (fun _ c => ?_) (fun ⟨⟨T, n⟩, ψ⟩ => ?_) (𝓜.field_eq.ge trivial)
    · obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; simp [comm, new, L.base_incl]
    have m := 𝓜.v.subset n
    change ρ φ (e.emb _) = e.emb (𝓕.act _ _)
    rw [← ker m, kernel φ _ (frames.ge (e.mem m)), frame, ker (mem _ m), 𝓜.act_K _ m]
  let act : Action Φ' N := ⟨ρ, ext (ρ 1) (.id _) (by simp [new]) (by simp [old]),
    fun a b => ext (ρ (a * b)) ((ρ b).comp (ρ a)) (by simp [new, L.base.mul_apply]) (by simp [old, 𝓕.act.mul_apply]),
    fun _ => SitedFieldEmbedding.continuous_adjoin ρ (fun _ c => by
      obtain ⟨X, -, rfl⟩ := const.le c
      exact (i.continuous.comp (L.base.continuous X)).congr fun φ => (new φ X).symm)
      (gen (p := fun X => Continuous (ρ · X)) fun X => (e.emb.continuous.comp ((𝓕.act.continuous X).comp (map_continuous L.proj))).congr
        fun φ => (old φ X).symm) (top.ge trivial)⟩
  choose γ fixes moves inner using L.exists_translate
  let translate : Action G N := ⟨(ρ <| γ ·), ext (ρ _) (.id _) (by simp [new, fixes]) (by simp [old, moves]),
    fun a b => ext (ρ _) ((ρ _).comp (ρ _)) (by simp [new, fixes]) (by simp [old, moves, 𝓕.translate.mul_apply]),
    fun _ => SitedFieldEmbedding.continuous_adjoin (ρ <| γ ·) (fun _ c => by
      obtain ⟨X, -, rfl⟩ := const.le c
      exact (continuous_const (y := i X)).congr fun g => by simp [new, fixes])
      (gen (p := fun X => Continuous fun g => ρ (γ g) X) fun X => (e.emb.continuous.comp (𝓕.translate.continuous X)).congr
        fun g => by simp [old, moves]) (top.ge trivial)⟩
  refine ⟨N, _, inferInstance, rich, {
    const := i, base := L.base, act, translate, scaling φ := 𝓕.scaling (L.proj φ), Fr := L.Fr
    continuous_Fr := L.continuous_Fr, Fr_add := L.Fr_add, Fr_comm := L.Fr_comm, scale_Fr := by simp [L.proj_Fr], aut_Fr := by simp [L.proj_Fr]
    swaps := (Nullstellensatz.Constants.swaps_baseConstants v.rich.swaps).mono const.le (top.ge.trans v.field_le_overfield_const)
    act_const φ := new φ
    translate_const g X := by simp [translate, new, fixes]
    scale_mul := by simp [𝓕.scale_mul]
    aut_mul := by simp [𝓕.aut_mul]
    continuous_scale := 𝓕.continuous_scale.comp (map_continuous L.proj)
    continuous_aut := 𝓕.continuous_aut.comp ((map_continuous L.proj).prodMap continuous_id)
    act_translate φ g := ext ((ρ φ).comp (ρ _)) ((ρ _).comp (ρ φ)) (by simp [new, fixes]) (by simp [old, moves, 𝓕.act_translate])
    exists_translate g := ⟨γ g, rfl, inner g⟩
    enough := ?_ }, {
    P := 𝓜.P, S, v, sym, const_eq := const, frames_eq := frames, field_eq := top
    sym_emb φ _ c := (emb φ c).symm
    act_K φ m := kernel φ _ (frames.ge m)
    translate_K g n ψ := ?_ },
    ⟨⟨e, fr, inj, (show id = ⇑e.pt from (funext pt).symm) ▸ Function.bijective_id, generic.symm, rfl, rfl, fun _ => rfl, comm,
      fun φ X => (old φ X).symm, fun g X => by simp [translate, old, moves], fun φ T => (frame φ T).symm⟩⟩⟩
  · obtain ⟨I, 𝒰, x, h⟩ := 𝓕.enough
    obtain ⟨𝒱, y, k⟩ := e.exists_point inj _ v image ((SitedFieldEmbedding.uprod 𝒰 fun _ => L.incl).comp x) ((i.transfer (udiag 𝒰 E')).restrict const.le) fun _ c => by
      obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c
      have r : x (𝓕.const X) = udiag 𝒰 E X := congr($h X)
      simp [comm, r]
    exact ⟨_, _, (FieldUltraproduct.flatten 𝒱 (fun _ => 𝒰) fun _ _ => E').comp (y.after (.id _) fun _ _ _ => top.ge trivial), by
      ext1 _ _ X; apply (FieldUltraproduct.iterate 𝒱 (fun _ => 𝒰) fun _ _ => E').eq_iff.1
      refine (FieldUltraproduct.iterate_flatten _).trans ((k (const.ge (i.range_self X))).trans ?_)
      simpa using (FieldUltraproduct.iterate_ultralimit (𝒰 := 𝒱) (𝒱 := fun _ => 𝒰) (M := fun _ _ => E') fun _ => X).symm⟩
  · obtain ⟨T, m, rfl⟩ := fr.le n
    change ρ _ _ = _
    rw [Frame.K_smul, ker m, ker m, old, moves, 𝓜.translate_K g m, T.K_smul]

end Functions
end SteinbergForms
