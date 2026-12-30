import Gln.Results.AllFields.ProperMotives.EquivariantChowLemma
import Gln.Results.AllFields.ProperMotives.EquivariantModification
import Gln.Results.AllFields.ProperMotives.PeriodicDevissage
import Gln.Results.AllFields.ProperMotives.FiniteOrderDevissage
import Gln.Results.AllFields.ProperMotives.TraceVanishing
import Gln.Results.AllFields.ProperMotives.EulerLefschetzNumbers
import Gln.Results.AllFields.ProperMotives.PeriodicTraces
import Gln.Results.AllFields.ProperMotives.CompatibleSystems
import Gln.Results.AllFields.ProperMotives.TwistsAndSubquotients
import Gln.Results.AllFields.ProperMotives.AlgebraicCorrespondences
import Gln.Results.AllFields.ProperMotives.GoodReduction

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Complete

theorem result : Result :=
  have t := traces (euler (free finiteness) (periodic (finite (modify chow))))
  ⟨endomorphisms t, t, fun F _ _ => ⟨Rest.Proj.traces F, duality F, fun a ε rec L =>
    ⟨Rest.Proj.endomorphisms L F, endomorphismsOver t a ε rec L F, motives a ε rec L F, twists a ε rec L F, subquotients a ε rec L F, goodReduction a ε rec L F⟩⟩⟩

end MainClauses.ArithmeticGeometry.Complete
