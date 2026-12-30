import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.TwoLaws
import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.ArtinLaw
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Law

theorem newforms_of (M : GeneralLinearForms.MainStatements₂.AllFieldsComplements) : Newforms := by
  refine ⟨fun κ N χ f b e η h => ⟨Forms.laws M h, Forms.artinLaw M h⟩, ?_⟩
  have := M.free.elliptic.first.1
  obtain ⟨N, g, b, η, h, -⟩ := Elliptic.Rational.exists_newform (.refl ℚ) M.free.classical (M.fields ℚ).classical (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℚ)
  exact ⟨N, 1, g, b, 0, η, h⟩

theorem newforms : Newforms := newforms_of (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2

end MainClauses.ArithmeticGeometry.Law
