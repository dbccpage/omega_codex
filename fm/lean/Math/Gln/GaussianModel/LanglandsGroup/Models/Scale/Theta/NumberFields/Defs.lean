import Gln.GaussianModel.Foundations.Motives.NumberFields.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Defs

noncomputable section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields
namespace LanglandsGroupTheory.AnyScale.Fields
open NumberField Filter Finset
open Ideles (Place)
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L]

@[simps] def conjLine {𝓜 : LargeMatrices K L} (g : K ≃ₐ[ℚ] K) (X : Line 𝓜) : Line 𝓜 where
  pts := X.pts.map g.toEquiv.toEmbedding
  mark b := X.mark (g.symm b)
  off _ := X.off _
  neutral _ := X.neutral _
  mark_eq_top h := X.mark_eq_top (mt mem_map_equiv.2 h)

end LanglandsGroupTheory.AnyScale.Fields
