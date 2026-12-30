import Gln.GaussianModel.Foundations.Moduli.Crossings.Primes
import Gln.GaussianModel.Foundations.Motives.Crossings.LocalBounds
import Gln.GaussianModel.Foundations.RiemannHypothesisAndCodes

namespace GaussianFoundations.Moduli
variable [PrimePowers]

instance infinitelyMany : InfinitelyMany := ⟨fun c => Crossings.infinite c⟩

instance counted [CountsOnce] : Counted := ⟨fun _ r => have := Zeros.riemann Main.riemann; Crossings.almostAll r⟩

end GaussianFoundations.Moduli
