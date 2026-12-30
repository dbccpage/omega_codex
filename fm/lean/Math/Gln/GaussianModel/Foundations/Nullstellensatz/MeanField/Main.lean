import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.Example
import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.FlatSpecialisation
import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.ClosedSystems
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main

namespace GaussianFoundations.Nullstellensatz

theorem theorem62 : FlatVariationalPrinciple := theorem62_of theorem61

theorem theorem63 : ExistsFlatSpecialisation := theorem63_of theorem61

theorem theoremA : MaximalRankOfSolutions := theoremA_of theorem62 theorem63

theorem corollary641 : ConsistentSystemHasFlatSolution := corollary641_of theorem63

theorem corollary642 : SolutionOfApproximateSolutions := corollary642_of theorem63

theorem corollary643 : SubspacesOfConstantSums := corollary643_of theorem63

end GaussianFoundations.Nullstellensatz
