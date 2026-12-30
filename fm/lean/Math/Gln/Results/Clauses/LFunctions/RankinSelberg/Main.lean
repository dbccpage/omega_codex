import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.pairs : MainClauses.ArithmeticGeometry.Pairs := MainClauses.ArithmeticGeometry.pairs_of (Collection.Top.langlandsGroup.2.1.imp fun _ h => h.1)
