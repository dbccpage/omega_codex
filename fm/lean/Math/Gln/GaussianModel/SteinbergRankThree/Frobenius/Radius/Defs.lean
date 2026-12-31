import Gln.GaussianModel.SteinbergRankThree.Frobenius.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Defs

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms RankTwoForms.ValuedField Gauss

def Gauss.Fibre.Pt.IsLimit {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} (ζ : B.Pt) : Prop :=
  ∀ (A : F.Sub Unit) (s : Finset (B.κ.Sub Unit)), ∀ ε > (0 : ℝ), ∃ C, k C ∧ ∀ Y ∈ s, |exc Y (B.c C) - ζ.type (A, Y)| ≤ ε

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes}
  {x : Frobenius.Prime W} {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k}

structure Frobenius.Radius.Link (η : Valuation 𝒞 x) (old : SitedFieldEmbedding 𝓕.Fn F) (ζ : B.Pt) where
  const : SitedFieldEmbedding η.L F
  const_eq : k = const.range
  emb : SitedFieldEmbedding F η.Ω
  emb_compatibility {ι : Type} [Finite ι] (A : 𝓕.Fn.Sub ι) : emb (old A) = η.emb A
  emb_const {ι : Type} [Finite ι] (X : η.L.Sub ι) : emb (const X) = η.incl X
  exc_eq {ι : Type} [Finite ι] (A A' : F.Sub ι) : exc (red (emb A)) (red (emb A')) = exc (ζ.x A) (ζ.x A')
  packings : B.HasPackings
  limit : ζ.IsLimit
  congruence (A : 𝓕.Fn.Sub Unit) : red (η.emb (𝓕.act x.S A)) = red (η.emb A)

end SteinbergRankThree
