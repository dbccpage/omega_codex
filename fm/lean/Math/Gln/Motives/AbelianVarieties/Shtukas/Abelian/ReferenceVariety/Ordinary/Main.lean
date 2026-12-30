import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Ordinary.Density
import Gln.Motives.AbelianVarieties.Weights.Main

namespace ShtukaTheory.Abelian.Reference

theorem ordinaryTheorem (ℓ : ℕ) [Fact ℓ.Prime] : OrdinaryTheorem ℓ := Ordinary.of_theoremA (Weights.mostPrimesBoundEveryPrime_five ℓ)

end ShtukaTheory.Abelian.Reference
