import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.CoboundaryLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.CrystallineLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.PeriodLimit
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.SenOperatorBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.DistinctWeightsLimit

namespace PeriodModule
variable (p : ℕ) [Fact p.Prime]

theorem locPerM : Classicality.T.LocPer p :=
  locPer p (FramedDeformation.CrystallineBox.torsionCrystallineLiu_holds p) (EichlerShimuraIwahori.torsionLimitEigenvalues_holds p) (EichlerShimuraIwahori.cpT p) (EichlerShimuraIwahori.laws_holds p) (NonPolarizableAndCovers.weightSetLimit_holds p) (NonPolarizableAndCovers.senCrystallineLattices_holds p) (PhiModuleTheory.T.deRhamBasis_laws p)
theorem etaLimM : Classicality.T.EtaLim p := etaLim p (EichlerShimuraIwahori.laws_holds p) (EichlerShimuraIwahori.slope1T p)
theorem perFinM : Classicality.T.PerFin p := perFin p (etaLimM p) (wCrisK1_holds p) (periodLimit_holds p) (w2m_holds p)

end PeriodModule
