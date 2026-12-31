import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Main
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.Main
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Units.Main
import Gln.GaussianModel.RankTwo.Square.Crossings.Orbit

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Maass Integers.Pascal
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {W : AllFields τ L}

theorem Square.models_three [HasCopies L] [DecidableEq Fld] (Q : Square Θ) [Q.Swaps] (same : ∀ p, Θ.primes.div p = W.primes.div p) :
    Q.Models W {none, some 0, some 1} :=
  (nonempty_tangents Q).elim (Matching.models same)

end RankTwoForms
