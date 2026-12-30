import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.UniqueBaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ConstantExtension
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ClosedExtension

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers
open Grand (Arith)
open Grand.Variety (Consts Serves emb)
open Grand.Volume (Exact const_iff)

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {K E : Type} [OpField K] [OpField E] [Consts K E] [Serves K E]

instance instExactRangeToLinEmb : Exact (emb K E).toLin.range := ⟨(hasProducts_iff.1 Products.out).1.image _, OpHom.sameConstants_iff.1 Serves.out⟩

theorem IsGeneric.of_change (c : Change (Op F.sqConsts.lin) (Op F.Sq) K E) : IsGeneric (emb K E).toLin.range ((toOp E).comp c.hom).toSitedFieldEmbedding := by
  refine .of_shadow (fun _ _ X x => ?_) fun a m x ε p => ?_
  · obtain ⟨X, rfl⟩ := F.sqConsts.exists_incl x
    have e : (emb K E).toLin.comp ((toOp K).comp c.j).toSitedFieldEmbedding = ((toOp E).comp c.hom).toSitedFieldEmbedding.comp (OpHom.ofFEmb F.sqConsts.incl).toSitedFieldEmbedding := by
      rw [OpHom.toLin, ← OpHom.toFEmb_comp, ← OpHom.toFEmb_comp]
      exact congrArg _ (DFunLike.ext _ _ fun a => congrArg (toOp E) ((congrArg (emb K E) (ofOp_toOp (c.j a))).trans (c.const a).symm))
    rw [OpHom.toFEmb_ofFEmb] at e
    exact (SitedFieldEmbedding.range_apply _).2 ⟨_, congr($e X)⟩
  obtain ⟨a, rfl⟩ := toOp_surjective a
  obtain ⟨a, rfl⟩ := (OpHom.range_toLin _).1 m
  obtain ⟨b, big, le⟩ := c.shadow a {x} ε p
  exact ⟨_, (const_iff _).2 ⟨b, rfl⟩, by simpa using big, by rw [OpHom.ofFEmb_toFEmb, OpHom.comp_apply, ← map_mul, OpHom.rank_map]; exact le x (by simp)⟩

variable (F) in
theorem exists_closed : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (_ : Products Ω) (k : SubField Ω) (σ : SitedFieldEmbedding F.Sq Ω), Exact k ∧ IsGeneric k σ ∧ IsClosure k k := by
  have := (Exact.rich F.sqConsts).isRich_lin
  obtain ⟨k, _, _, _, j, closed⟩ := Tuples.exists_closed_extension F.sqConsts.lin
  obtain ⟨E, _, _, _, c, -⟩ := exists_change (F := Op F.Sq) (OpHom.ofFEmb j)
  refine ⟨_, _, inferInstance, inferInstance, _, _, inferInstance, .of_change c, ?_⟩
  suffices e : (emb (Op k) E).toLin.range = ((toOp E).comp (emb (Op k) E)).toSitedFieldEmbedding.range from
    e ▸ Nullstellensatz.Imaginaries.isClosure_range Products.out.rich closed _
  refine (OpHom.range_toLin_le _ fun a => (SitedFieldEmbedding.range_apply _).2 ⟨_, OpHom.toFEmb_graph _ a⟩).antisymm ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ?_)
  refine (SitedFieldEmbedding.range_apply _).2 ⟨(toOp (Op k)).toSitedFieldEmbedding X, ?_⟩
  rw [← SitedFieldEmbedding.comp_apply, OpHom.toLin, ← OpHom.toFEmb_comp]
  exact congrArg (OpHom.toSitedFieldEmbedding · X) (DFunLike.ext _ _ fun a => congrArg (fun a => toOp E (emb (Op k) E a)) (ofOp_toOp a))

end FormsAsCovers.Summit.Closed
