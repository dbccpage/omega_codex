import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.LawsAssembly
import Gln.Results.Clauses.EllipticCurves.SatoTate.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Joint

theorem s_laws : St_laws := fun full =>
  have N := GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers
  ⟨curves N.2 N.1 Law.result.1.1 full, newforms N.2 full, dihedralNewforms N.2⟩

end MainClauses.ArithmeticGeometry.Joint
