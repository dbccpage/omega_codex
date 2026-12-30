import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Assembly
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.EulerProductBound
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.OrderOfGrowth
import Gln.Results.Clauses.LFunctions.Poles.Main
import Gln.Results.Clauses.LFunctions.RankinSelberg.Main
import Gln.Results.Clauses.LFunctions.LanglandsLifts.Main
import Gln.Results.Clauses.LFunctions.SerreFactors.Main
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.grand_riemann_hypothesis_holds : MainClauses.ArithmeticGeometry.Grand :=
  MainClauses.ArithmeticGeometry.Grand.glue MainClauses.ArithmeticGeometry.Grand.euler MainClauses.ArithmeticGeometry.Grand.order TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds (Collection.Top.langlandsGroup.2.1.imp fun _ h => h.1)
    MainClauses.ArithmeticGeometry.poles_main.2.1 MainClauses.ArithmeticGeometry.pairs MainClauses.ArithmeticGeometry.grand_riemann_langlands_lFunctions_holds MainClauses.ArithmeticGeometry.poles_main.1 MainClauses.ArithmeticGeometry.serreFactors.1
