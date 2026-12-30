import Gln.GaussianModel.SteinbergRankThree.Picard.AdicFields
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.BoundedMultiplicity
import Gln.GaussianModel.SteinbergRankThree.Lamination.Main

noncomputable section

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] (A : Base 𝔾)

structure LaminationFrames [AdicField σ K] (ξ : SitedFieldEmbedding A.k K) where
  label : Lam.Label K Half.Hs Γ G
  S : Surface K 𝔾 Lam.Point
  frames_eq : S.frames = Lam.frames K
  boxed : S.Boxed
  bound_eq : A.S.bound = S.bound
  nhd_eq : A.S.nhd = S.nhd
  hom : A.v.toGround.Hom S.full.ground
  hom_emb {ι : Type} [Finite ι] (X : A.k.Sub ι) : hom.emb (A.const X) = ξ X

variable {A} in
def Over.Adic (B : A.Over) (ξ : SitedFieldEmbedding A.k K) : Prop := ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (j : SitedFieldEmbedding K F) (i : SitedFieldEmbedding B.k F),
  Picard.Adic j ∧ i.comp B.base = j.comp ξ

def OfType {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℝ 𝓗] (v : 𝔾 → 𝓗) (y : A.SurfaceClass) : Prop :=
  ∃ C, ∀ c, ‖Finsupp.linearCombination ℝ (A.act · y) c‖ ≤ C * ‖Finsupp.linearCombination ℝ v c‖

end SteinbergRankThree.Descent.Base

namespace SteinbergRankThree.Picard
open MeasureTheory

variable [Datum] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℝ 𝓗]

structure Smoothing where
  ψ : G → ℝ
  continuous : Continuous ψ
  compact : HasCompactSupport ψ
  symm (u) : ψ u⁻¹ = ψ u
  value : ℝ
  ne_zero : value ≠ 0

structure Smoothing.IsEigen (s : Smoothing) (v : 𝔾 → 𝓗) : Prop where
  continuous : Continuous v
  eq : ∫ u, s.ψ u • v (G.toGt u) = s.value • v 1

end SteinbergRankThree.Picard
