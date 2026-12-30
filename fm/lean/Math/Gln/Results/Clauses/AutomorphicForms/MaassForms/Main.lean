import Gln.Results.Clauses.AutomorphicForms.MaassForms.Oldforms
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Laplacian
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Spaces
import Gln.Results.Clauses.AutomorphicForms.MaassForms.FourierExpansion
import Gln.Results.Clauses.AutomorphicForms.MaassForms.HeckeRelations
import Gln.Results.Clauses.AutomorphicForms.MaassForms.EulerProduct
import Gln.Results.Clauses.AutomorphicForms.MaassForms.FiniteImage
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Newforms
import Gln.Results.Clauses.AutomorphicForms.Newforms.Main
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Main
import Gln.Results.Fronts.EigenvalueOneQuarter

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic

theorem result : Result := by
  obtain ⟨R, F⟩ := GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers
  have w (N) (pos : N > 0) (χ : DirichletCharacter ℂ N) : DefinitionsAgree χ := wordings R F.free s_laplacian s_spaces s_expansion s_relation pos
  have co (t N) (χ : DirichletCharacter ℂ N) (f b e η) (h : GeneralLinearForms.MainStatements₂.Classical2.Normal (.maass t) χ f b e η) : Coefficients χ t f b e :=
    coefficients R F.free s_expansion s_relation s_series (w N h.pos χ) h
  refine ⟨pureMotives.1, fun N pos χ => ⟨w N pos χ, eigenvalues R F.free (w N pos χ)⟩, s_systems R F.free, co,
    fun κ N χ f a h => source R F s_inflation s_finite (w N h.pos χ) newforms co h,
    converse R F s_inflation s_finite Collection.EigenvalueOneQuarter.frobenius_exists w, ?_, newforms.1, s_inflation.1⟩
  obtain ⟨N, χ, a, φ, h⟩ := F.free.classical.examples.quarter
  have W := w N (Nat.pos_of_ne_zero h.2.1.2.1) χ
  obtain ⟨⟨f, rfl, -⟩, -⟩ := W.down _ φ (.inr ⟨h.2.1, h.1.2.2⟩)
  obtain ⟨M, ψ, g, b, e, η, new, -⟩ := F.free.classical.newforms.atkinLehner.source (((W.eigenforms f a).2 0).2 (by simpa using h))
  exact ⟨M, ψ, g, b, e, η, new⟩

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
