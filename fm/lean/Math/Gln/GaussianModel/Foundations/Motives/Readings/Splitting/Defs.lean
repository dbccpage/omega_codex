import Gln.GaussianModel.Foundations.Motives.Readings.ExistenceClasses
import Gln.GaussianModel.Foundations.ChargedBits.Charge

namespace GaussianFoundations.Motives

class GaussianBits : Prop where
  out : ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (B : Statement.BitPermutationGraphs L),
    (∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ)) ∧ (Neutral : Class L).HasSwaps ∧ HasReadings L

end GaussianFoundations.Motives
