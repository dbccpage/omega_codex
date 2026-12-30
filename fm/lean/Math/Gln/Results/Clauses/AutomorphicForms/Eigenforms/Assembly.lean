import Gln.Results.Clauses.AutomorphicForms.Eigenforms.TemperedBounds
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.CuspidalSpectrum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Eigen

theorem glue (a : St_centre) (b : St_casimir) (c : St_local) (d : St_artin) : Result :=
  have E := GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers
  have R := Collection.Top.langlandsGroup.2.2.ramanujan
  ⟨words, fun k _ n pos =>
    have F := forms pos (E.1.fields k).foundations E.2.free.spectrum
    have S := spectrum a E.2 pos
    ⟨F, tempered R pos (E.1.fields k) F S (c a k n pos) b, S, hecke R pos, (E.1.fields k).ramanujan.2, c a k n pos, d k n⟩, E.1.maass⟩

end MainClauses.ArithmeticGeometry.Eigen
