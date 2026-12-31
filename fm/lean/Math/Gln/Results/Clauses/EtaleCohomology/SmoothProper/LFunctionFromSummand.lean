import Gln.Results.Clauses.EtaleCohomology.SmoothProper.TraceAdditivity
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.EulerCharacteristic
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.FrobeniusPolynomials
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.GeometricPure
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.RationalCompatibleSystems
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.AbstractNumberField
import Gln.Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Gln.Results.Clauses.EtaleCohomology.Mixed.LongExactSequence
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.Filtrations
import Gln.Results.Clauses.EtaleCohomology.Mixed.InverseLimits
import Gln.Results.Clauses.EtaleCohomology.Mixed.Excision
import Gln.Results.Clauses.EtaleCohomology.Mixed.ChangeOfCoefficients
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.BaseChange
import Gln.Results.Clauses.EtaleCohomology.Mixed.Devissage

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

theorem lFunctions_of_summand (s : St_Summand) (m : St_Modification) : SmoothProperLFunctions :=
  have t := towerLimitLaws_holds filt
  have h := hrs subs
  have r := rels subs h (longExactSequence_of_openClosedFunctorLaws subs h) extLaws t
  have e := eulerCharacteristic additive t r h (excisionOverField_of_steps baseChange_laws (chg subs h) r (exc subs h)) (devissage baseChange_laws m)
  lFunctions_of (hasseWeilSerre_of (motive s) (frobenius (motive s) e separate) system)

end MainClauses.ArithmeticGeometry.Proper
