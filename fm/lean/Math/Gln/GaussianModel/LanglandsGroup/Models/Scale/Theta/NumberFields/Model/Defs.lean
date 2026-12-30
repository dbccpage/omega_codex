import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Defs

open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields
namespace LanglandsGroupTheory.AnyScale.Fields
variable {K : Type} [Field K] [NumberField K] {L L₀ : Lin} [World L] [World L₀]

structure Scaling (𝓜 : LargeMatrices K L) (V : Ideles.Place K → L₀.Div) extends Emb L L₀ where
  ht_le {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (toFun X) ∧ ht (toFun X) ≤ ht X
  distAt_le : ∃ d > (0 : ℝ), ∀ t > (0 : ℝ), ∀ 𝔭 (X Y : L.Sub Unit), distAt (t • V 𝔭) (toFun X) (toFun Y) ≤ distAt ((d * t) • 𝓜.div (some 𝔭)) X Y

instance {𝓜 : LargeMatrices K L} {V : Ideles.Place K → L₀.Div} : CoeFun (Scaling 𝓜 V) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L₀.Sub ι :=
  ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

end LanglandsGroupTheory.AnyScale.Fields
