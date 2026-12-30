import Gln.GaussianModel.SteinbergRankThree.Surface.Ultraproduct
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (𝒰 : Ultrafilter ℕ) {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} (v : S.Var)

structure RescaledFrameLimit where
  t : ℕ → ℝ
  one_le (n) : 1 ≤ t n
  label : Lam.Label K Half.Hs Γ G
  S₀ : Surface K 𝔾 Lam.Point
  lam : S₀.frames = Lam.frames K
  boxed : S₀.Boxed
  S₁ : Surface (FieldUltrapower 𝒰 K) 𝔾 (ℕ → Lam.Point)
  bound_eq : S₁.bound = S₀.bound
  nhd_eq : S₁.nhd = S₀.nhd
  frames_eq : S₁.frames = {U | ∃ T, (∀ n, T n ∈ S₀.frames) ∧ Frame.IsLim t T U}
  j : SitedFieldEmbedding (FieldUltrapower 𝒰 K) Ω
  hom : S₁.ground.Hom v.toGround
  hom_emb {ι : Type} [Finite ι] (X : (FieldUltrapower 𝒰 K).Sub ι) : hom.emb X = j X
  onto : v.frames ⊆ hom.frame '' S₁.frames

end SteinbergRankThree.Picard
