import Gln.GaussianModel.SteinbergForms.Model.ConstantExtension
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FibreSplitting

noncomputable section
namespace SteinbergForms.Functions.Framed.Extends
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Variety
variable {G : DimGroup} {Φ Φ' : Type} [Group Φ] [TopologicalSpace Φ] [Group Φ'] [TopologicalSpace Φ'] {E E' Fn Fn' : Lin} [Tensor E] [Complete E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] [Tensor Fn'] [Complete Fn'] {𝓕 : Functions G Φ E Fn} {𝓕' : Functions G Φ' E' Fn'} {𝓜 : 𝓕.Framed} {𝓜' : 𝓕'.Framed} {L : 𝓕.Larger Φ' E'}
  (e' : 𝓜.Extends 𝓜' L)

theorem range_sup_range : 𝓕'.const.range ⊔ e'.emb.range = ⊤ := top_unique <| 𝓜'.field_eq.ge.trans <| SubField.adjoin_le.2 ⟨𝓜'.const_eq.trans_le le_sup_left, fun ⟨⟨_, m⟩, ψ⟩ => by
  obtain ⟨T, k, rfl⟩ := e'.frames_eq.le (𝓜'.v.subset m)
  exact SubField.sup_right (e'.emb.range_apply.2 ⟨_, (e'.pt_generic ▸ e'.K_eq k _ ψ).symm⟩)⟩

theorem isFree [IsRich E] [IsRich E'] [IsRich Fn] [IsRich Fn'] : IsFree L.incl 𝓕.const 𝓕'.const e'.emb := by
  obtain ⟨Ω, _, _, _, k, j, free⟩ : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (_ : IsRich Ω) (k : SitedFieldEmbedding E' Ω) (j : _), IsFree L.incl 𝓕.const k j :=
    let ⟨_, _, x, e⟩ := 𝓕.enough; ⟨_, _, inferInstance, inferInstance, _, _, IsFree.upow L.incl x fun X => congr($e X)⟩
  obtain ⟨S, e, rfl, pt, map, frames, -⟩ := 𝓜.S.exists_map j
  have inj : e.frame.Injective := map ▸ fun T U r =>
    Frame.ext (e.emb.eq_iff.1 congr(($r).space)) (funext₂ fun x ψ => e.emb.eq_iff.1 congr(($r).K x ψ)) congr(($r).width) congr(($r).unit) congr(($r).sites)
  have le : (e.ground 𝓜.v.toGround).const ≤ k.range := by
    rintro _ _ _ ⟨_, c, rfl⟩; obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact ⟨_, trivial, (free.agree X).symm⟩
  let F := (e.ground 𝓜.v.toGround).enlarge _ le (rich_top.image k)
  obtain ⟨f, a, b⟩ := e.exists_lift (F' := F) inj rfl ((e'.toHom 𝓜.v.toGround).codRestrict 𝓜'.v.toGround ((PartialFieldEmb.range_le _).2 fun _ _ _ c => by
      obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact 𝓜'.const_eq.ge ⟨_, trivial, (e'.emb_const X).symm⟩) (by rw [𝓜'.frames_eq, e'.frames_eq, 𝓜.frames_eq]; rfl))
    (k.transfer 𝓕'.const) ((PartialFieldEmb.range_le _).2 fun _ _ _ _ => 𝓜'.const_eq.ge (𝓕'.const.range_self _)) fun _ c => by
      obtain ⟨X, rfl⟩ := 𝓕.const.range_apply.1 (𝓜.const_eq.le c)
      rw [free.agree]; exact (k.transfer_apply _).trans (e'.emb_const X).symm
  replace a {ι : Type} [Finite ι] (X : E'.Sub ι) : f.emb (k X) = 𝓕'.const X := congr($a (k X)).trans (k.transfer_apply _)
  have b (T) : f.frame (e.frame T) = e'.frame T := b T
  have generic : F.Generic (e.pt 𝓜.v.pt) := by
    refine Ground.generic_iff.2 fun N U ψ X h c y => ?_
    have sup := f.iSup_excess_block (fun i => (h i).1) (fun i => (h i).2) (fun i => f.fits_frame (h i).1
      (by rw [e'.nhd_eq, ← e.nhd_eq]; exact (h i).2.small) (by rw [e'.bound_eq, ← e.bound_eq]; exact (h i).2.wide)) c
    choose T m r using fun i => (h i).1
    obtain rfl := funext r
    obtain ⟨X, rfl⟩ := k.range_apply.1 c
    have m i := 𝓜.v.subset (m i)
    simp only [a, b, Scaling.one_app] at sup
    rw [← 𝓜'.v.generic.excess_block_eq_iSup (fun i => 𝓜'.frames_eq.ge (e'.mem (m i))) (fun i => e'.fits ((e.fits_iff (m i)).1 (h i).2)) (𝓜'.const_eq.ge (𝓕'.const.range_self X)),
      ← e'.pt_generic, e'.block_eq m] at sup
    rw [e.block_eq m]
    have z (A) : ZeroEntropy 𝓕.const.range A := by rw [← 𝓜.const_eq]; exact fun _ => (𝓜.v.noEntropy (A := A) (𝓜.field_eq.ge trivial)).direct
    have key := free.generic (a' := 𝓕'.const) (b' := e'.emb) e'.emb_const z (Frame.block T ψ 𝓜.v.pt) X
    rw [excess_swap₂ _ (𝓕'.const X), excess_swap₂ _ (k X), sup] at key
    simp only [Emb.rk_eq, sub_le_sub_iff_right, add_le_add_iff_right] at key
    refine le_trans ?_ key
    exact le_ciSup (f := fun y => exc (Frame.block (fun i => e.frame (T i)) ψ y) (k X))
      ⟨exc ⊤ (k X), Set.forall_mem_range.2 fun _ => excess_mono₃ le_top le_rfl⟩ y
  let v : S.Var := ⟨F, _, generic⟩
  let σ := Sections.onField (v := v) f
  have const {ι : Type} [Finite ι] (X : E'.Sub ι) : v.field (k X) ∧ σ (k X) = 𝓕'.const X :=
    ⟨v.const_le (k.range_self X), (Sections.onField_const (v := v) f (k.range_self X)).trans (a X)⟩
  have ker (p : 𝓜.v.frames × Cell G) := e.K_eq (𝓜.v.subset p.1.2) 𝓜.v.pt p.2
  have mem {ι : Type} [Finite ι] (A : Fn.Sub ι) : v.field (e.emb A) := (𝓜.field_eq.ge.trans (SubField.adjoin_le.2 ⟨fun _ _ _ c => v.const_le (le ⟨_, c, rfl⟩),
    fun p => show v.field (e.emb _) from ker p ▸ v.field_K ⟨_, p.1.2, rfl⟩ _⟩) : ⊤ ≤ v.field.preimage e.emb) trivial
  have eq {ι : Type} [Finite ι] (A : Fn.Sub ι) : σ (e.emb A) = e'.emb A := SitedFieldEmbedding.ext_adjoin (σ.after e.emb fun _ _ => mem) e'.emb (fun _ c => by
    obtain ⟨X, rfl⟩ := 𝓕.const.range_apply.1 (𝓜.const_eq.le c)
    exact (congrArg (σ ·) (free.agree X)).trans ((const _).2.trans (e'.emb_const X).symm)) (fun p => (congrArg (σ ·) (ker p).symm).trans
      ((Sections.onField_K (v := v) f ⟨_, p.1.2, rfl⟩ _).trans (by rw [b, ← e'.pt_generic, e'.K_eq (𝓜.v.subset p.1.2)]))) (𝓜.field_eq.ge trivial)
  exact ⟨e'.emb_const, fun A s _ p => (free.imitate A s p).imp fun _ h C m => by rw [← eq, ← (const C).2, σ.exc_apply_apply (const C).1 (mem A)]; exact h C m⟩

end SteinbergForms.Functions.Framed.Extends
