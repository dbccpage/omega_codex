import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.TensorProduct

namespace RankTwoForms.Integers.Frames
open GaussianFoundations ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ]

def Semistable (T : Set Site) (B : K.Mod κ) (J : K.Sub (ι × κ)) (r δ θ : ℝ) (M : α → K.Mod ι) : Prop :=
  ∀ Y ≤ univ.sup M, Lies Tᶜ Y → twist θ (univ.sup M) ≤ Y → len (univ.sup M ⊡ B) (Y ⊡ B ⊔ sub J) ≤ r * ∑ a, len (M a) Y + δ * θ

end RankTwoForms.Integers.Frames
