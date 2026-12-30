import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.Foundations.Mean

noncomputable section

namespace SteinbergForms.Pure

open GaussianFoundations RankTwoForms ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] (w : Weight P)

def Balanced (Q : K.Sub Unit) (A : P → K.Sub Unit) (μ : ℝ) (Λ : K.Mod Unit) (t ε : ℝ) : Prop :=
  ∀ B ≤ Λ, μ * (len B (twist t Λ) / rk Q - t * ε) ≤ w fun y => len B (twist t Λ ⊔ sub (A y))

structure Generates (Q : K.Sub Unit) (A : P → K.Sub Unit) (μ : ℝ) (M : P → K.Mod Unit) (B : K.Mod Unit) (C ε δ η : ℝ) : Prop where
  le : B ≤ sub Q
  within : B ≲ ball 0
  inside : (w fun y => gens B (M y ⊔ sub (A y))) ≤ η * μ
  onto (B') : gens B B' ≤ δ * rk Q → (w fun y => gens (twist C (M y)) (B' ⊔ sub (A y))) ≤ ε * μ

end SteinbergForms.Pure
