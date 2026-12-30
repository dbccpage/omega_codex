import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.StrongArtinConditional
import Gln.ArtinConjecture.AllFields.EveryField.Main

theorem ReciprocityAllWeights.strongArtin_induction_baseChange_forall_numberField : ArtinAllFields.EF.Head ∧ ArtinSoluble.H.FunctorialityForClass fun _ _ => True := ⟨ArtinAllFields.EF.heads.2, ReciprocityAllWeights.forall_numberField_of_strongArtin ArtinAllFields.EF.heads.2⟩
