import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.MembersAreEntries
import Gln.GaussianModel.RankTwo.Square.Crossings.Orbit
import Gln.GaussianModel.RankTwo.Square.FarImages.Main

namespace RankTwoForms.Square
open GaussianFoundations Maass Planes

theorem hasMembers {τ : Scale} {L : Lin} [World L] [HasCopies L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} (Q : Square Θ)
    (same : ∀ p, Θ.primes.div p = W.primes.div p) (Y : Coordinate W) : Q.HasMembers Y := hasMembers_of_taylor Y same Q

end RankTwoForms.Square
