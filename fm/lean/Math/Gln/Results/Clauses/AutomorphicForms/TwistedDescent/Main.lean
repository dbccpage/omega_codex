import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.CocycleSplitting
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.TateTheorem
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.CliffordObstruction
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.TwistExtension
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.InvariantParameter
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.InvariantCuspForm
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.FiniteOrderCharacters
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.UnitaryCase
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.GeneralCase
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Twist in
theorem MainClauses.ArithmeticGeometry.twistedDescent : Words ∧ Transfers ∧ Twist.Tate ∧ Twist.Descent :=
  have t := tate s_split
  ⟨words, transfers_holds, t, descent transfers_holds (s_unitary transfers_holds (s_group t s_clifford) (s_invariant transfers_holds) (s_fixed transfers_holds)
    (s_character exactOperations.2.2.2.1))⟩
