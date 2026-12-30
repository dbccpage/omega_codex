import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.Defs
import Gln.GaussianModel.RankTwo.Points.Values.Symmetry
import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.GroundFieldChange

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Descent Points Points.Stable

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {S : GenericSurface Ω} {A B : Coeff S} {t : ℝ} {ι : Type} [Finite ι]

theorem field_eq (A : Coeff S) : A.surf.V.field = (Fun.const A.k).range.adjoin fun m => fn S A.f (S.member m) := by
  obtain ⟨e, h⟩ := S.exists_toMap A.f
  simpa only [Change.spanning, h, Surf.const_eq] using e.spanning.generate.symm

theorem const_mem (A : Coeff S) (X : A.k.Sub ι) : A.surf.V.const (Fun.const _ X) := A.surf.const_eq ▸ ⟨X, trivial, rfl⟩

theorem fn_mem (A : Coeff S) (X : Ω.Sub ι) : A.surf.V.field (fn S A.f X) := 
  let ⟨e, h⟩ := S.exists_toMap A.f; (congrArg A.surf.V.field.Mem (h ι X)).mp (e.field trivial)

theorem map_mem (e : A.Hom B) {X : (Fun A.k).Sub ι} (x : A.surf.V.field X) : B.surf.V.field (Fun.map e.emb X) :=
  e.ground.change.toChange_apply X ▸ e.ground.change.toChange.field x

theorem map_fn (e : A.Hom B) (X : Ω.Sub ι) : Fun.map e.emb (fn S A.f X) = fn S B.f X := Fun.map_map e.comm _

theorem ext_field (σ τ : PartialFieldEmb A.surf.V.field L) (c : ∀ (ι : Type) [Finite ι] (X : A.k.Sub ι), σ (Fun.const _ X) = τ (Fun.const _ X))
    (f : ∀ X : Ω.Sub Unit, σ (fn S A.f X) = τ (fn S A.f X)) {X : (Fun A.k).Sub ι} (x : A.surf.V.field X) : σ X = τ X :=
  PartialFieldEmb.ext_adjoin (σ.restrict (field_eq A).ge) (τ.restrict (field_eq A).ge) (fun X (x : (Fun.const A.k).range X) => let ⟨X, _, e⟩ := x; e ▸ c _ X)
    (fun _ => f _) ((field_eq A).le x)

theorem exists_dilation (σ : SitedFieldEmbedding A.k B.k) (p : 0 < t) (e : σ.comp A.f = B.f.comp (Symmetry.act S (.of t t)).const) : ∃ d : Dilation A B t, d.emb = σ := by
  let C : Coeff S := ⟨B.k, B.f.comp (Symmetry.act S (.of t t)).const⟩
  have same : SameType (.refl (Fun.const B.k).range) (fun m => fnOver S C.f (S.member m)) fun m => fnOver S B.f (S.member (m * .of t t)) := by
    rintro α _ p m _ ⟨K, -, rfl⟩
    have := Fintype.ofFinite α
    have h := (Symmetry.act S (.of t t)).mean_exc_block_eq_comp_member (f := B.f) p m K
    rw [Sample.limitMean_excess_block, Sample.limitMean_excess_block] at h
    simpa [excess_eq_rank_sub_rank_inf₂, fnOver, C] using! h.symm
  obtain ⟨τ, c, g⟩ := same.exists_emb
  refine ⟨⟨p, σ, τ.comp ((Fun.map σ).toPartialFieldEmb _) fun _ _ _ x => (field_eq C).le (map_mem (⟨σ, e⟩ : A.Hom C) x), fun X => ?_, fun X => ?_⟩, rfl⟩
  · exact (congrArg (τ ·) (show Fun.map σ (Fun.const _ X) = Fun.const _ (σ X) by simp)).trans (c (Fun.const _ (σ X)) ⟨_, trivial, rfl⟩)
  change τ (Fun.map σ (fn S A.f X)) = _
  rw [map_fn (⟨σ, e⟩ : A.Hom C) X]
  refine PartialFieldEmb.ext_adjoin (X := X) (τ.comp (((Fun.map C.f).comp S.toFun).toPartialFieldEmb _) fun _ _ X _ => (field_eq C).le (fn_mem C X))
    ((((Fun.map B.f).comp S.toFun).comp (S.act (.of t t))).toPartialFieldEmb _) (fun X x => ?_) (fun m => (g m).trans (congrArg (fn S B.f) S.act_member.symm)) (S.generate.ge trivial)
  exact ((congrArg (τ ·) (fnOver_const S C.f x)).trans (c _ ⟨_, trivial, rfl⟩)).trans ((Symmetry.act S (.of t t)).fnOver_emb x).symm

namespace Dilation
variable (d : Dilation A B t) {X : (Fun A.k).Sub ι}

theorem const (x : A.surf.V.const X) : B.surf.V.const (d.map X) := by
  obtain ⟨X, -, rfl⟩ := A.surf.const_eq.le x
  exact (congrArg B.surf.V.const.Mem (d.map_const X)).mpr (const_mem ..)

theorem field (x : A.surf.V.field X) : B.surf.V.field (d.map X) :=
  (d.map.restrict (field_eq A).ge).mem_of_adjoin (fun _ c => B.surf.V.le (d.const (A.surf.const_eq.ge c)))
    (fun m => (congrArg B.surf.V.field.Mem (d.map_fn (S.member m))).mpr (fn_mem ..)) ((field_eq A).le x)

theorem over_sys {X : Sys (Fun A.k)} (x : X.Over A.surf.V.const A.surf.V.field) : (d.sys X).Over B.surf.V.const B.surf.V.field :=
  x.map d.map A.surf.V.le (fun _ => d.const) fun _ => d.field

end Dilation
end RankTwoForms.Same.Cuts
