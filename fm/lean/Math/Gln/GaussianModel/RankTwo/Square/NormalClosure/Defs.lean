import Gln.GaussianModel.Foundations.CurveSquare.Main
import Gln.GaussianModel.Foundations.Graphs.Heights.Main
import Gln.GaussianModel.Foundations.Graphs.Boxes.Main
import Gln.GaussianModel.Foundations.Graphs.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Main
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main
import Gln.GaussianModel.Foundations.Fibres.Main
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.RankTwo.BaseField.OverIntegers
import Gln.GaussianModel.RankTwo.Square.Boxes

noncomputable section
namespace RankTwoForms
open GaussianFoundations
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L}

open Classical in
def Integers.Theta.Over.pull (O : Θ.Over) (φ : Posn → ℝ) (z : O.Z) : ℝ := if m : z ∈ O.part.S then classDeg * φ (O.posn ⟨z, m⟩) else 0

structure Square.Normal (O : Θ.Over) (c : Curve L posFlow) where
  big : Curve L O.Z
  arithmetic : big.Arithmetic
  const_eq : big.C = c.C
  alg_le : c.Alg ≤ big.Alg
  field_eq : Integers.fieldOf big.A = O.N.field
  tr_eq {ι : Type} [Finite ι] {X : L.Sub ι} (u) : big.Alg X → big.tr u X = O.N.act u X
  K_eq {φ : Posn → ℝ} (k) : IsProfile (φ ∘ posFlow.out) → c.K k (φ ∘ posFlow.out) = big.K k (O.pull φ)
  binomial {a b : ℝ} : 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ c (a + b) a b = 0
  copies : HasCopies L

end RankTwoForms
