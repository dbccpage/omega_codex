import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.Foundations.Galois.Defs

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois Maass

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι]

def AlgOver (k : SubField Ω) (X : Ω.Sub ι) : Prop :=
  ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω'), IsGaloisExt (k.image j) N ∧ N (j X)

def AlgClosedIn (k F : SubField Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, F X → AlgOver k X → k X

end

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, World (L i)]

def heightField (P : (I → ℝ) → Prop) : SubField (FieldUltraproduct 𝒰 L) :=
  sInf {F | ∀ (ι : Type) [Finite ι] (X : ∀ i, (L i).Sub ι) [HasLim X], (∀ i, Bdl (X i)) → P (fun i => ht (X i)) → F (ulim 𝒰 X)}

def smallHeights (w : I → ℝ) : SubField (FieldUltraproduct 𝒰 L) := heightField 𝒰 L (· =o[𝒰] w)

def boundedHeights (w : I → ℝ) : SubField (FieldUltraproduct 𝒰 L) := heightField 𝒰 L (· =O[𝒰] w)

end FormsAsCovers.Tuples
