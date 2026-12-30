import Gln.GaussianModel.RankTwo.BaseChange.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.UltraproductTypes
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.VarietyImage

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] {X : Ω.Sub ι}

instance Members.isRich_const (S : Members Ω) : IsRich S.const.lin :=
  ⟨.of_image S.const.incl (by rw [← SitedFieldEmbedding.range, SubField.range_incl]; exact S.rich)⟩

namespace Presurface
variable (S : Presurface Ω)

theorem exists_toFun : ∃ σ : SitedFieldEmbedding Ω (Fun S.const.lin), (∀ (ι : Type) [Finite ι] (X : S.const.lin.Sub ι), σ (S.const.incl X) = Fun.const _ X) ∧
    ∀ m, σ (S.member m) = ulim _ fun n => S.const.toLin (S.value (S.generic n) m) := by
  have t : TendsToType (hyperfilter ℕ) (fun _ => S.const.toLin) (fun n m => S.const.toLin (S.value (S.generic n) m)) S.member := fun α _ p g K c => by
    refine ((S.tendsto p g K c).mono_left Nat.hyperfilter_le_atTop).congr fun n => ?_
    exact (SameType.of_emb (j := S.const.toLin) (A := S.value (S.generic n)) S.const.toLin le_rfl (S.const_value _)
      (fun _ _ => rfl) (fun _ => rfl) p g K c).symm
  obtain ⟨σ, a, b⟩ := (Generic.sameType_ultralimit t).exists_emb
  exact ⟨σ.after (.id Ω) fun _ _ _ => by rw [S.generate]; trivial, fun _ _ X => by simp [a _ (S.const.incl_mem X)], b⟩

@[irreducible] def toFun : SitedFieldEmbedding Ω (Fun S.const.lin) := S.exists_toFun.choose

@[simp] theorem toFun_incl (X : S.const.lin.Sub ι) : S.toFun (S.const.incl X) = Fun.const _ X := by
  unfold toFun; exact S.exists_toFun.choose_spec.1 ι X

theorem toFun_const (c : S.const X) : S.toFun X = Fun.const _ (S.const.toLin X) := by rw [← toFun_incl, SubField.incl_toLin c]

theorem toFun_member (m) : S.toFun (S.member m) = ulim _ fun n => S.const.toLin (S.value (S.generic n) m) := by
  unfold toFun; exact S.exists_toFun.choose_spec.2 m

end Presurface

namespace GenericSurface
variable (S : GenericSurface Ω)

omit [Complete Ω] in
theorem subsheaf (h : S.Formula X) : S.variety.Subsheaf X := ⟨trivial, S.bdl_height_emb_of_formula h⟩

def surf : Surf S.const.lin where
  V := S.variety.push S.toFun
  const_eq := SubField.ext fun _ _ Y => ⟨fun ⟨X, x, e⟩ => ⟨_, trivial, (S.toFun_const x).symm.trans e⟩,
    fun ⟨X, _, e⟩ => ⟨_, S.const.incl_mem X, (S.toFun_incl X).trans e⟩⟩
  dense := by
    rintro ι _ _ ⟨X, -, rfl⟩
    have x : S.const.adjoin S.member X := by rw [S.generate]; trivial
    refine map_mem_closure S.toFun.continuous (SubField.adjoin_iff_span.1 x) fun Y y => ⟨⟨Y, trivial, rfl⟩, fun i => ?_⟩
    exact (congrArg (Bdl (L := S.line.L)).Mem ((S.height i).push_emb S.toFun Y)).mpr ((S.subsheaf y).2 i)

theorem surf_const : S.surf.V.const = S.const.image S.toFun := rfl
theorem surf_field : S.surf.V.field = S.toFun.range := rfl
theorem surf_height (i) (X : Ω.Sub ι) : (S.surf.V.height i).emb (S.toFun X) = (S.height i).emb X := Height.push_emb ..

def toSurf : Change S.variety S.surf.V where
  toPartialFieldEmb := S.toFun.toPartialFieldEmb _
  const c := ⟨_, c, rfl⟩
  field c := ⟨_, c, rfl⟩
  generate _ h := by rintro ι _ _ ⟨X, x, rfl⟩; exact h ι X x
  rawHull _ _ _ := unnormalisedHull_emb _ le_top (fun _ => Iff.rfl) trivial trivial _
  bdl i _ := (congrArg Bdl.Mem (S.surf_height i _)).to_iff
  ht i _ _ := congrArg ht (S.surf_height i _)
  skew := by intros; exact congrArg _ (S.surf_height ..)

@[simp] theorem toSurf_apply (X : Ω.Sub ι) : S.toSurf.toPartialFieldEmb X = S.toFun X := rfl

theorem toSurf_const (X : S.const.lin.Sub ι) : S.toSurf.toPartialFieldEmb (S.const.incl X) = Fun.const _ X := S.toFun_incl X

theorem toSurf_member (m) : Fun.map S.const.incl (S.toSurf.toPartialFieldEmb (S.member m)) = ulim _ fun n => S.value (S.generic n) m := by
  simp [S.toFun_member]

end GenericSurface
end RankTwoForms
