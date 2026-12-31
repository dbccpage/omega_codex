import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.Main
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.ThreePoints

namespace RankTwoForms
open GaussianFoundations Maass Integers.Pascal
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {W : AllFields τ L}

theorem Square.models (Q : Square Θ) [Q.Swaps] (same : ∀ p, Θ.primes.div p = W.primes.div p) (s) : Q.Models W s :=
  open Classical in (Q.models_three same).of_three same s

end RankTwoForms
