import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Newton
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.GaloisGroupOfLimit
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Example
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Main

namespace GaussianFoundations.Nullstellensatz

theorem theoremB : TheoremB := Hensel.theoremB_of prop86

theorem theorem89 : GaloisGroupOfUltraproduct := Hensel.theorem89_of theoremB

theorem theorem89Closed : UltraproductSeparablyClosed := Hensel.theorem89Closed_of theoremB

end GaussianFoundations.Nullstellensatz
