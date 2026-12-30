import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ReciprocityTotallyRealCM
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ReciprocityAdmissible
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ExistenceStatementTautology

theorem ReciprocityAllWeights.AdmissibleFields₃.one_of_two (h : ReciprocityAllWeights.AdmissibleFields₃.LanglandsReciprocityAdmissibleFields) : ReciprocityAllWeights.AdmissibleFields₃.LanglandsReciprocityTotallyRealCM := ⟨h.1, fun F _ k => h.2 F (ReciprocityAllWeights.AdmissibleFields₃.fields.realOrCM F k)⟩
