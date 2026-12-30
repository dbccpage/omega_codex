import Gln.GaussianModel.SteinbergForms.Model.Defs
import Gln.GaussianModel.SteinbergForms.Model.FreeComposita
import Gln.GaussianModel.SteinbergForms.Variety.BaseChange
import Gln.GaussianModel.SteinbergForms.Variety.Entropy

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Variety

variable {E E' : Lin} [Tensor E] [Complete E] [Tensor E'] [Complete E'] [IsRich E] [IsRich E']

set_option maxHeartbeats 400000 in
theorem Functions.Framed.exists_of_isFree {G : DimGroup} {Φ Φ' : Type} [Group Φ] [TopologicalSpace Φ] [Group Φ'] [TopologicalSpace Φ'] {Fn Fn' : Lin}
    [Tensor Fn] [Complete Fn] [IsRich Fn] [Tensor Fn'] [Complete Fn'] [IsRich Fn'] {𝓕 : Functions G Φ E Fn} {𝓕' : Functions G Φ' E' Fn'} (𝓜 : 𝓕.Framed)
    (L : 𝓕.Larger Φ' E') (j : SitedFieldEmbedding Fn Fn') (free : IsFree L.incl 𝓕.const 𝓕'.const j) (gen : 𝓕'.const.range ⊔ j.range = ⊤) (base : 𝓕'.base = L.base)
    (Fr : 𝓕'.Fr = L.Fr) (scaling : ∀ φ, 𝓕'.scaling φ = 𝓕.scaling (L.proj φ))
    (act : ∀ {ι : Type} [Finite ι] (φ) (X : Fn.Sub ι), j (𝓕.act (L.proj φ) X) = 𝓕'.act φ (j X))
    (translate : ∀ {ι : Type} [Finite ι] (g) (X : Fn.Sub ι), j (𝓕.translate g X) = 𝓕'.translate g (j X)) :
    ∃ (𝓜' : 𝓕'.Framed) (e : 𝓜.Extends 𝓜' L), e.emb = j := by
  obtain ⟨S, e, rfl, pt, map, frames, -⟩ := 𝓜.S.exists_map j
  have inj : e.frame.Injective := map ▸ fun T U r =>
    Frame.ext (e.emb.eq_iff.1 congr(($r).space)) (funext₂ fun x ψ => e.emb.eq_iff.1 congr(($r).K x ψ)) congr(($r).width) congr(($r).unit) congr(($r).sites)
  have le : (e.ground 𝓜.v.toGround).const ≤ 𝓕'.const.range := by
    rintro _ _ _ ⟨_, c, rfl⟩; obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact ⟨_, trivial, (free.agree X).symm⟩
  let F := (e.ground 𝓜.v.toGround).enlarge _ le (rich_top.image 𝓕'.const)
  have lift {N : Lin} [Tensor N] [Complete N] {S' : Variety N G 𝓜.P} {F' : S'.Ground} {τ} (f : 𝓜.v.toGround.Hom F' τ) (i : SitedFieldEmbedding E' N)
      (l : ∀ ⦃ι : Type⦄ [Finite ι] (X : E'.Sub ι), F'.const (i X)) (h : ∀ X : E.Sub Unit, f.emb (𝓕.const X) = i (L.incl X)) :
      ∃ g : F.Hom F' τ, (∀ {ι : Type} [Finite ι] (X : E'.Sub ι), g.emb (𝓕'.const X) = i X) ∧ ∀ T, g.frame (e.frame T) = f.frame T := by
    obtain ⟨g, a, b⟩ := e.exists_lift (F' := F) inj rfl f (𝓕'.const.transfer i) ((PartialFieldEmb.range_le _).2 fun _ _ _ _ => l _) fun _ c => by
      obtain ⟨X, rfl⟩ := 𝓕.const.range_apply.1 (𝓜.const_eq.le c)
      rw [free.agree, h]; exact 𝓕'.const.transfer_apply i
    exact ⟨g, fun X => congr($a (𝓕'.const X)).trans (𝓕'.const.transfer_apply i), b⟩
  have generic : F.Generic (e.pt 𝓜.v.pt) := by
    obtain ⟨N, _, _, _, S', e', i, v, -, -, fr, const, frames', pt, -, comm⟩ :=
      𝓜.v.exists_extend 𝓜.frames_eq 𝓜.field_eq ((𝓕.const.transfer L.incl).restrict 𝓜.const_eq.le)
    replace comm {ι : Type} [Finite ι] (X : E.Sub ι) : e'.emb (𝓕.const X) = i (L.incl X) :=
      (comm (𝓜.const_eq.ge (𝓕.const.range_self X))).trans (congrArg _ (𝓕.const.transfer_apply _))
    obtain ⟨f, a, b⟩ := lift ((e'.toHom 𝓜.v.toGround).codRestrict v.toGround ((PartialFieldEmb.range_le _).2 fun _ _ _ c => by
      obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact const.ge ⟨_, trivial, (comm X).symm⟩) (by rw [frames', fr, 𝓜.frames_eq]; rfl)) i
        (fun _ _ X => const.ge (i.range_self X)) comm
    refine Ground.generic_iff.2 fun N U ψ X h c y => ?_
    have sup := f.iSup_excess_block (fun i => (h i).1) (fun i => (h i).2) (fun i => f.fits_frame (h i).1
      (by rw [e'.nhd_eq, ← e.nhd_eq]; exact (h i).2.small) (by rw [e'.bound_eq, ← e.bound_eq]; exact (h i).2.wide)) c
    choose T m r using fun i => (h i).1
    obtain rfl := funext r
    obtain ⟨X, rfl⟩ := 𝓕'.const.range_apply.1 c
    have m i := 𝓜.v.subset (m i)
    have b (T) : f.frame (e.frame T) = e'.frame T := b T
    simp only [a, b, Scaling.one_app] at sup
    rw [← v.generic.excess_block_eq_iSup (fun i => frames'.ge (e'.mem (m i))) (fun i => e'.fits ((e.fits_iff (m i)).1 (h i).2)) (const.ge (i.range_self X)), pt,
      e'.block_eq m] at sup
    rw [e.block_eq m]
    have z (A) : ZeroEntropy 𝓕.const.range A := by rw [← 𝓜.const_eq]; exact fun _ => (𝓜.v.noEntropy (A := A) (𝓜.field_eq.ge trivial)).direct
    have key := free.generic (a' := i) (b' := e'.emb) comm z (Frame.block T ψ 𝓜.v.pt) X
    rw [excess_swap₂ _ (i X), excess_swap₂ _ (𝓕'.const X), sup] at key
    simp only [Emb.rk_eq, sub_le_sub_iff_right, add_le_add_iff_right] at key
    refine le_trans ?_ key
    exact le_ciSup (f := fun y => exc (Frame.block (fun i => e.frame (T i)) ψ y) (𝓕'.const X))
      ⟨exc ⊤ (𝓕'.const X), Set.forall_mem_range.2 fun _ => excess_mono₃ le_top le_rfl⟩ y
  let v : S.Var := ⟨F, _, generic⟩
  have (φ : Φ') : ∃ g : F.Hom F (𝓕'.scaling φ), (∀ {ι : Type} [Finite ι] (X : E'.Sub ι), g.emb (𝓕'.const X) = 𝓕'.const (L.base φ X)) ∧
      ∀ T, g.frame (e.frame T) = e.frame ((𝓜.sym (L.proj φ)).frame T) := by
    rw [scaling]
    exact lift (((e.toHom 𝓜.v.toGround).codRestrict F le le_rfl).comp (𝓜.sym (L.proj φ)) le_rfl (one_mul _).symm) (𝓕'.const.comp (L.base φ))
      (fun _ _ _ => 𝓕'.const.range_self _) fun X => by
        change e.emb ((𝓜.sym _).emb (𝓕.const X)) = _
        rw [𝓜.sym_emb _ (𝓜.const_eq.ge (𝓕.const.range_self X))]; simp [free.agree, L.base_incl]
  choose sym emb frame using this
  have top : v.field = ⊤ := top_unique <| gen.ge.trans <| sup_le v.const_le <| e.emb.range_le.2 fun _ _ X =>
    (Ground.le_enlarge _ _ le _).adjoin_le _ ((e.adjoin_ground _ 𝓜.v.pt).ge ⟨X, 𝓜.field_eq.ge trivial, rfl⟩)
  refine ⟨⟨𝓜.P, S, v, rfl, (congrArg _ 𝓜.frames_eq).trans frames.symm, top, fun g k ψ => ?_, sym, fun φ _ c => ?_, fun φ k ψ => ?_⟩,
    ⟨e, frames, inj, (show id = ⇑e.pt from (funext pt).symm) ▸ Function.bijective_id, rfl, base, Fr, scaling, free.agree, act, translate,
      fun φ T => (frame φ T).symm⟩, rfl⟩
  · obtain ⟨T, m, rfl⟩ := frames.le k
    rw [Frame.K_smul, e.K_eq m, e.K_eq m, ← translate, 𝓜.translate_K g m, T.K_smul]
  · obtain ⟨X, rfl⟩ := 𝓕'.const.range_apply.1 c
    rw [𝓕'.act_const, base]; exact emb φ X
  · obtain ⟨T, m, rfl⟩ := frames.le k
    rw [frame, e.K_eq m, e.K_eq (𝓜.v.subset ((𝓜.sym _).mem (𝓜.frames_eq.ge m))), ← act, 𝓜.act_K _ m, scaling]

open GaussianFoundations.Integers GaussianFoundations.Motives

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {ι : Type} [Finite ι]

namespace Scope

structure IsConstantExtension₃ (𝔰 : Scope C E) (𝔱 : Scope C E') : Prop where
  const : 𝔰.incl.range ≤ 𝔱.incl.range
  patterns : 𝔰.patterns = 𝔱.patterns

namespace IsConstantExtension₃
set_option linter.unusedSectionVars false
variable {𝔰 : Scope C E} {𝔱 : Scope C E'} (h : 𝔰.IsConstantExtension₃ 𝔱)
include h

theorem exists_incl : ∃ j : SitedFieldEmbedding E E', ∀ {ι : Type} [Finite ι] (X : E.Sub ι), 𝔱.incl (j X) = 𝔰.incl X :=
  𝔱.incl.exists_lift 𝔰.incl (𝔰.incl.range_le.1 h.const)

def incl : SitedFieldEmbedding E E' := h.exists_incl.choose

@[simp] theorem incl_incl (X : E.Sub ι) : 𝔱.incl (h.incl X) = 𝔰.incl X := h.exists_incl.choose_spec X

theorem exists_far : ∃ j : SitedFieldEmbedding 𝔰.Far 𝔱.Far, ∀ {ι : Type} [Finite ι] (X : 𝔰.Far.Sub ι), 𝔱.emb (j X) = 𝔰.emb X :=
  𝔱.emb.exists_lift 𝔰.emb <| 𝔰.emb.range_le.1 <| 𝔰.range_emb.trans_le <| SubField.adjoin_le.2
    ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ X => 𝔱.emb.range_apply.2 ⟨𝔱.const (h.incl X), by simp⟩,
      fun q => 𝔱.emb.range_apply.2 ⟨_, 𝔱.emb_coord (⟨q.1, h.patterns.le q.1.2⟩, q.2)⟩⟩

def far : SitedFieldEmbedding 𝔰.Far 𝔱.Far := h.exists_far.choose

@[simp] theorem emb_far (X : 𝔰.Far.Sub ι) : 𝔱.emb (h.far X) = 𝔰.emb X := h.exists_far.choose_spec X
@[simp] theorem far_const (X : E.Sub ι) : h.far (𝔰.const X) = 𝔱.const (h.incl X) := 𝔱.emb.eq_iff.1 (by simp)
@[simp] theorem far_coord (q) : h.far (𝔰.coord q) = 𝔱.coord (⟨q.1, h.patterns.le q.1.2⟩, q.2) := 𝔱.emb.eq_iff.1 (by simp)
@[simp] theorem base_incl (u) (X : E.Sub ι) : 𝔱.base u (h.incl X) = h.incl (𝔰.base u X) := 𝔱.incl.eq_iff.1 (by simp)

theorem sym_le : 𝔱.Sym ≤ 𝔰.Sym := by
  rintro φ ⟨σ, a⟩
  obtain ⟨τ, e⟩ := h.far.exists_lift (σ.comp h.far) fun _ _ _ => (𝔰.generates ▸ SubField.adjoin_le.2
    ⟨𝔰.const.range_le.2 fun _ _ X => h.far.range_apply.2 ⟨𝔰.const (𝔰.base φ.1 X), by simp [a.const]⟩,
      fun q => h.far.range_apply.2 ⟨𝔰.coord (q.1, (⟨φ.2, a.unit⟩ : CM.units)⁻¹ * q.2.1, q.2.2 + C.Z.pos φ.1.1), by simp [a.coord]⟩⟩ :
        ⊤ ≤ h.far.range.preimage (σ.comp h.far)) trivial
  exact ⟨τ, a.unit, a.modulus_eq, fun X => h.far.eq_iff.1 (by simp [e, a.const]), fun q => h.far.eq_iff.1 (by simp [e, a.coord])⟩

@[simps incl] def larger : 𝔰.functions.Larger 𝔱.Sym E' where
  incl := h.incl
  proj := ⟨Subgroup.inclusion h.sym_le, continuous_inclusion h.sym_le⟩
  base := 𝔱.functions.base
  base_incl φ := h.base_incl φ.1.1
  exists_translate := Full.isOpenQuotientMap_toGc.surjective.forall.2 fun g => ⟨𝔱.ofNormOne g, 𝔱.base.one_apply, (𝔰.translate_toGc g).symm,
    show TrueCover.Triple.scale (C := C) (1, g.1) = 1 by ext i; fin_cases i <;> simp, fun u => (LeafGroup.conj_val (Full.toG g)⁻¹ u).trans (by simp)⟩
  Fr := 𝔱.Fr
  continuous_Fr := 𝔱.functions.continuous_Fr
  Fr_add := 𝔱.functions.Fr_add
  Fr_comm := 𝔱.functions.Fr_comm
  proj_Fr _ := rfl

@[simp] theorem coe_proj (φ) : (h.larger.proj φ).1 = φ.1 := rfl

theorem far_act (φ) (X : 𝔰.Far.Sub ι) : h.far (𝔰.act (h.larger.proj φ) X) = 𝔱.act φ (h.far X) :=
  𝔰.ext (h.far.comp (𝔰.act _)) ((𝔱.act φ).comp h.far) (by simp) (by simp) X

theorem isFree : IsFree h.incl 𝔰.const 𝔱.const h.far := by
  obtain ⟨x, a, b⟩ := 𝔰.exists_point (g := id) (Ultrafilter.of_le _)
  obtain ⟨y, c, d⟩ := 𝔱.exists_point (g := id) (Ultrafilter.of_le _)
  have v (p l) : h.incl (𝔰.value p l) = 𝔱.value ⟨p, h.patterns.le p.2⟩ l := 𝔱.incl.eq_iff.1 (by simp)
  rw [← IsFree.map_iff y, show y.comp 𝔱.const = udiag _ _ from SitedFieldEmbedding.ext fun _ _ => c,
    show y.comp h.far = (h.incl.upow _).comp x from SitedFieldEmbedding.ext fun _ _ => 𝔰.ext _ _ (by simp [a, c]) (by simp [b, d, v])]
  exact .upow h.incl x a

theorem exists_model (𝓜 : Model 𝔰) : ∃ (𝓜' : Model 𝔱) (e : 𝓜.Extends 𝓜' h.larger), e.emb = h.far :=
  𝓜.exists_of_isFree (𝓕' := 𝔱.functions) h.larger h.far h.isFree (top_unique <| 𝔱.generates.ge.trans <| SubField.adjoin_le.2 ⟨le_sup_left, fun q =>
    SubField.sup_right (h.far.range_apply.2 ⟨_, h.far_coord (⟨q.1, h.patterns.ge q.1.2⟩, q.2)⟩)⟩) rfl rfl (fun _ => rfl) h.far_act <|
      Full.isOpenQuotientMap_toGc.surjective.forall.2 fun g X => by
        rw [functions_translate, functions_translate, translate_toGc, translate_toGc]; exact h.far_act (𝔱.ofNormOne g) X

end IsConstantExtension₃
end Scope
end SteinbergForms
