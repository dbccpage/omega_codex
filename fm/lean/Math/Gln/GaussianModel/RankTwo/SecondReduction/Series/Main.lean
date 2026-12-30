import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Composition
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Saturated.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Main
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Main

namespace RankTwoForms.Integers
open GaussianFoundations Maass

theorem HugePrime.series {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [GaussianFoundations.Integers.Large L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Swaps]
    {W : AllFields τ L} (Φ : HugePrime Q W) (same : ∀ p, Θ.primes.div p = W.primes.div p) : Series.Claim Φ :=
  have := Series.smooths Φ fun D => Φ.nonempty_plain (Q.models same) D
  Series.claim

end RankTwoForms.Integers
