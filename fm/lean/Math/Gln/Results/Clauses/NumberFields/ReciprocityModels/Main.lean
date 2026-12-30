import Gln.Results.Clauses.NumberFields.ReciprocityModels.Hypotheses
import Gln.Results.Clauses.NumberFields.ReciprocityModels.CuspForms
import Gln.Results.Clauses.NumberFields.ReciprocityModels.LocalFactors
import Gln.Results.Clauses.NumberFields.ReciprocityModels.GlobalFactors
import Gln.Results.Clauses.NumberFields.ReciprocityModels.RamanujanGrandRiemann
import Gln.Results.Clauses.NumberFields.ReciprocityModels.GaloisComparison
import Gln.Results.Clauses.NumberFields.ReciprocityModels.ArtinRepresentations
import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicReciprocity

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Model

theorem MainClauses.ArithmeticGeometry.models : MainClauses.ArithmeticGeometry.Models := glue inputs s_forms s_local s_global s_transfer s_galois s_artin s_grand

theorem MainClauses.ArithmeticGeometry.modelsAdic : MainClauses.ArithmeticGeometry.ModelsAdic := ⟨MainClauses.ArithmeticGeometry.models, fun _ _ _ L F _ _ ℓ r _ ι => adic inputs (s_forms inputs) L F ℓ r ι⟩
