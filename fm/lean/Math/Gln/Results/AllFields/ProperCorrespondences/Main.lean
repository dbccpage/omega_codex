import Gln.Results.AllFields.ProperCorrespondences.EliminationOfIndeterminacy
import Gln.Results.AllFields.ProperCorrespondences.HironakaChowLemma
import Gln.Results.AllFields.ProperCorrespondences.BlowUpTowers
import Gln.Results.AllFields.ProperCorrespondences.TraceMap
import Gln.Results.AllFields.ProperCorrespondences.PoincareDuality
import Gln.Results.AllFields.ProperCorrespondences.DiagonalClass
import Gln.Results.AllFields.ProperCorrespondences.InverseAndDirectImages
import Gln.Results.AllFields.ProperCorrespondences.AlgebraicFamilies
import Gln.Results.AllFields.ProperCorrespondences.BlowUpSquare
import Gln.Results.AllFields.ProperCorrespondences.SelfIntersection
import Gln.Results.AllFields.ProperCorrespondences.Multisections
import Gln.Results.AllFields.ProperCorrespondences.BlowUpFormula
import Gln.Results.AllFields.ProperCorrespondences.Motive
import Gln.Results.AllFields.ProperCorrespondences.DualityAndExamples
import Gln.Results.AllFields.ProperCorrespondences.Roofs
import Gln.Results.AllFields.ProperCorrespondences.Endomorphisms
import Gln.Results.AllFields.ProperMotives.TwistsAndSubquotients
import Gln.Results.AllFields.ProperMotives.AlgebraicCorrespondences
import Gln.Results.AllFields.ProperMotives.GoodReduction

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.ProperChow

theorem result : Result :=
  have t := traceMap geo
  have p := perfect geo t
  have c := calculus geo t p
  have a := algebraic geo c
  have m := motive geo (tower (integral_reach ideal top)) multi (square p) c (linear geo p diagonal c) blow a
  have e := examples geo c
  have s := motives (traces geo c a m)
  ⟨duality geo t p c, e, hasMotive geo c a m, roofs geo c a m, traces geo c a m, s, endomorphisms s e, fun F _ _ => ⟨Rest.Proj.traces F, Complete.duality F,
    fun a ε rec L => ⟨endomorphismsOver s e a ε rec L F, Complete.motives a ε rec L F, Complete.twists a ε rec L F, Complete.subquotients a ε rec L F,
      Complete.goodReduction a ε rec L F⟩⟩⟩

end MainClauses.ArithmeticGeometry.ProperChow
