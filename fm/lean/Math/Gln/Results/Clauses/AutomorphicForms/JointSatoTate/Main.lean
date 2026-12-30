import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Chebotarev
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.MeansOverPlaces
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.FullImageCriterion
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Moments
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.NormalisedTwist
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Laws
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.AlgebraicSums
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.EllipticImage
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.NewformImage
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Main
import Gln.Results.Clauses.EllipticCurves.SatoTate.Main
import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.Main
import Gln.Results.Clauses.LFunctions.Poles.Main
import Gln.Results.Clauses.AutomorphicForms.Newforms.Main
import Gln.Results.Clauses.LFunctions.Varieties.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Joint

theorem result : Result ∧ Law.Result ∧ Law.Newforms ∧ GrandRiemannWithPoles :=
  have N := GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers
  ⟨glue globalCorrespondence MainClauses.ArithmeticGeometry.newforms s_means s_full (s_moments cusp_form_definitions_comparison_holds galois_rep_definitions_comparison_holds N) (s_twists cusp_form_definitions_comparison_holds galois_rep_definitions_comparison_holds N poles_main.2.2.2.1) s_laws
    (s_groups globalCorrespondence cusp_form_definitions_comparison_holds N.2)
    (s_algebraic cusp_form_definitions_comparison_holds galois_rep_definitions_comparison_holds N.1 SatoTateMaximalCompact.result.2.2.2.1 SatoTateMaximalCompact.result.2.2.2.2.2 Variety.result.2.2.2.1)
    (fun L _ _ _ _ T S => ⟨s_elliptic cusp_form_definitions_comparison_holds N.2 Law.result.1.1 L T S, s_modular MainClauses.ArithmeticGeometry.newforms L T S⟩) (s_sums globalCorrespondence cusp_form_definitions_comparison_holds),
    Law.result.1, Law.newforms, poles_main.2.1⟩

end MainClauses.ArithmeticGeometry.Joint
