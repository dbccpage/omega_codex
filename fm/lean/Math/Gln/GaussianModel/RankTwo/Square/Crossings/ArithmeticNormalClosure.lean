import Gln.GaussianModel.RankTwo.Square.Defs
import Gln.GaussianModel.Foundations.Motives.Crossings.Main

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers Filter
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ)

theorem lipschitz_code : Orbits.Lipschitz (π := rayPrimes) Θ.primes Q.curve.A := funext Q.code ▸ Θ.lipschitz.family

instance arith : GaussianFoundations.Crossings.Arith Q.normal.big := have := GaussianFoundations.Zeros.riemann Main.riemann; GaussianFoundations.Crossings.arith Q.normal.arithmetic

theorem curve_binomial : GaussianFoundations.Crossings.Binomial Q.curve := fun _ _ => Q.normal.binomial

end RankTwoForms.Square
