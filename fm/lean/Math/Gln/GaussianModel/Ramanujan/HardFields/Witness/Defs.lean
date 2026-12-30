import Gln.GaussianModel.Ramanujan.HardFields.FarMatrices.Defs
import Gln.GaussianModel.Ramanujan.Field.Defs

namespace RamanujanBound.HardFields

open GaussianFoundations

variable {ι : Type} [Fintype ι]

def HasWitness (p : ℕ) (ε : ℝ) (𝓛 : Finset (Matrix ι ι ℤ)) : Prop :=
  ∃ (L : Lin) (_ : Ranked L) (_ : HasChar L p) (S S' : L.Sub ι), (∀ w ∈ 𝓛, ∀ x ∈ S, (fun i => ∑ j, w i j • x j) ∈ S') ∧
    ε * Fintype.card ι ^ 2 ≤ exc (S.right ι) (S'.left ι)

end RamanujanBound.HardFields
