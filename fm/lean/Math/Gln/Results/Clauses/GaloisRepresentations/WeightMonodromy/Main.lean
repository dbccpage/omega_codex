import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.FontaineMazurEquivalences
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.ConjugatePrimes
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.ArithmeticRepresentations
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.result : MainClauses.ArithmeticGeometry.Words ∧ MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.Result :=
  ⟨words, words.1, fun F _ => Etale.nonempty_equiv F, Etale.nonempty_ringEquiv, geometric_of st_move arithmetic, arithmetic, fontaineMazur⟩
