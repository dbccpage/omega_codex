import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Defs
import Gln.GaussianModel.SteinbergForms.ConstantLabels.GroundFields
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Defs
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace SteinbergForms.GroundField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms SteinbergRankThree

variable [SteinbergRankThree.Datum] {O : Origin} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} (𝔊 𝔊' : GroundField S 𝒱) {k K : Lin} [Tensor k] [Tensor K]

structure Hom where
  emb : SitedFieldEmbedding 𝔊.K 𝔊'.K
  isScalingEmbedding₂ : IsScalingEmbedding emb 1
  map_hat {ι : Type} [Finite ι] (X : (FieldUltrapower 𝒱 S.L).Sub ι) : emb (𝔊.deep.hat X) = 𝔊'.deep.hat X
  num_eq : 𝔊'.deep.num = 𝔊.deep.num
  map_ordMap {ι : S.τ.outer 𝒱 → Type} (R : Chart ι) (a) : emb.onMap (ordMap 𝔊.K R a) = ordMap 𝔊'.K R a

structure Contains (e : PartialFieldEmb (constants O.L) k) where
  emb : SitedFieldEmbedding k 𝔊.K
  trivialValuation : IsTrivialValuationOn emb
  emb_base {ι : Type} [Finite ι] {X : O.L.Sub ι} : Neutral X → emb (e X) = 𝔊.const X

def AbsoluteConstantsInExtension : Prop := ∀ ⦃k : Lin⦄ [Tensor k] [Complete k] [IsRich k] ⦃e : PartialFieldEmb (constants O.L) k⦄, AbsoluteOver e →
  ∃ 𝔊' : GroundField S 𝒱, Nonempty (𝔊.Hom 𝔊') ∧ Nonempty (𝔊'.Contains e)

structure Enlarged {Z : GaussianFoundations.Flow} {Θ : Integers.Theta O.L} {N : Cover Θ Z} [Complete k] (𝓔 : Constants.Enlargement N k K)
    extends 𝔊.Contains 𝓔.base where
  point : Point K 𝔊.K
  point_const {ι : Type} [Finite ι] (X : k.Sub ι) : point (𝓔.const X) = emb X
  point_old {ι : Type} [Finite ι] {A : O.L.Sub ι} : N.field A → point (𝓔.old A) = 𝔊.leg N A

end SteinbergForms.GroundField
