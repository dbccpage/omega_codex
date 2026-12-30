import Gln.Results.Clauses.AutomorphicForms.MaassForms.Main
import Gln.Results.Clauses.AutomorphicForms.MaassForms.InfinitesimalCharacter
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Conjugates
import Gln.Results.Clauses.AutomorphicForms.MaassForms.IntegralStructure
import Gln.Results.Clauses.AutomorphicForms.MaassForms.DihedralNewform
import Gln.Results.Clauses.AutomorphicForms.MaassForms.HolomorphicForms
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Corollaries
import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic

theorem more : MaassFormsComplements :=
  have ⟨R, F⟩ := GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers
  ⟨s_characters result R F, s_conjugates result R F, s_integral result R F, s_dihedral result R F, s_holomorphic F deligne_main,
    algebraic result (s_integral result R F), maassForms result⟩

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
