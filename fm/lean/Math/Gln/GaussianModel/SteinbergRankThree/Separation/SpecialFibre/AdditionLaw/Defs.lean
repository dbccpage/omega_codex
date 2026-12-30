import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Statements

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations Lin.Sub

variable [Datum] {K : Lin} [Tensor K] (𝒞 : Coords K) (good : Val K → CMPoint → Prop)

def Translation : Prop := ∀ a, ∀ ε > 0, ∃ (n : ℕ) (w : Fin n → RealAddress) (R₀ : ℝ), ∀ P y, good P y → ∀ v,
  ∃ X : P.L.Res.Sub (Fin n × Unit ⊕ Unit), ∀ R ≥ R₀, ∀ u,
    mean R (fun t => dist (P.red (𝒞.val a y 0 (u + t + v))) (X.relImage (pi fun j => P.red (𝒞.val a y 0 (u + t + re (w j)))))) ≤ ε

end SteinbergRankThree.Separation.Coords
