import Gln.Results.Clauses.AutomorphicForms.Newforms.Assembly
import Gln.Results.Clauses.AutomorphicForms.Newforms.LevelArtinConductor
import Gln.Results.Clauses.AutomorphicForms.Newforms.DualParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.newforms : MainClauses.ArithmeticGeometry.Newform.LocalGlobal :=
  MainClauses.ArithmeticGeometry.Newform.glue (Collection.Top.langlandsGroup.2.1.imp fun _ => And.left) (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free.classical
    ((GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).1.fields ℚ) MainClauses.ArithmeticGeometry.Newform.s_level MainClauses.ArithmeticGeometry.Newform.s_dual
