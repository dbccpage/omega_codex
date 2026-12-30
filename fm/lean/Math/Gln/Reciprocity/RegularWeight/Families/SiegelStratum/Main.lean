import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.VanishingAtPrimes
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.WeightCounting
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.UnitProductFormula
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.InteriorPrime
import Gln.Reciprocity.RegularWeight.Families.Classicality.BinomialInterpolation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.TripleExactSequence
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.QuasiIsomorphismBaseChange
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.SiegelStratum.UnitaryStratum
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.SiegelStratum.Towers

namespace Classicality
theorem zMid_of (hS : T.SiegelDataOfZigzag) : T.AutomorphicCellExistence :=
  zMidOf_holds baseEx_holds degreeWindowOverBase_holds famEx_holds (pStep_holds uFacts_holds) siegelToInteriorPrime_holds ShMain.gSide ShMain.uSide pSide_holds concreteClassicality
    hS zigzagExtendsBase_holds IntegralDuality.siegel_stratum_unitary extEx_holds extExB_holds towerBaseRingChange_holds brF_holds monoA_holds locIw_holds
    ptsId_holds coef_holds twMaps_holds ShMain.twOf towerLongExactSequence_holds twLaw_holds
theorem a2Core_of (hS : T.SiegelDataOfZigzag) (h1 : T.UpB) (h2 : T.CenEx) (h3 : T.GenericElementExists) (h4 : T.SiegelStratumTorsion) (h5 : T.BdZ) (h6 : T.LimitPointsOfSidonDirection) : T.A2Core :=
  a2CoreOf_holds (zMid_of hS) h1 h2 h3 h4 h5 h6 monoA_holds
theorem zMid_thm : T.AutomorphicCellExistence := zMid_of IntegralDuality.siegel_data_of_zigzag
end Classicality
