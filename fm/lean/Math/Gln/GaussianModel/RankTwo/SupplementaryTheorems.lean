import Gln.GaussianModel.RankTwo.CombinedTheorems
import Gln.Reciprocity.AllWeights.Assembly.MainTheorems.AllTheoremsAndComplements
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ExistenceTheorem
import Gln.Reciprocity.LocalLanglands.Compatibility.AttachedParameter

set_option autoImplicit false

namespace Collection.Top

theorem godementJacquet : LocalLanglandsTheory.GodementJacquet ∧ LocalLanglandsTheory.GodementJacquetRec := LocalLanglandsTheory.godementJacquet

theorem pairFactors : LocalLanglandsTheory.PairFactors := LocalLanglandsTheory.pairFactors_of_claim (GeneralLinearForms.Langlands.completedLFunctionComparison_of_transfers transfers)

theorem attached : ∃ D : LocalLanglandsTheory.Datum, D.IsLanglands ∧ ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k],
    (∀ A : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.Unit A → ∃ ρ : D.Z → LocalLanglandsTheory.Mat (AutomorphicTensorProduct.rank A), LocalLanglandsTheory.IsAttachedParameter A D ρ ∧ LocalLanglandsTheory.Compatible A D ρ) ∧
    ∀ (n : ℕ) (ρ : D.Z → LocalLanglandsTheory.Mat n), D.IsRep (LocalLanglandsTheory.inc k) ρ → ∃ A : AutomorphicTensorProduct.Isob k, LocalLanglandsTheory.IsAttachedParameter A D ρ ∧ LocalLanglandsTheory.Compatible A D ρ :=
  langlandsGroup.2.1.imp fun D h => ⟨h.1, fun k _ => LocalLanglandsTheory.attached D h.1 k⟩

theorem weightMonodromy : ReciprocityAllWeights.EtaleCohomologyOfVarieties.OverPAdicFields ∧ ReciprocityAllWeights.EtaleCohomologyOfVarieties.JannsenOverPAdicFields ∧ ReciprocityAllWeights.EtaleCohomologyOfVarieties.PureAtAllPlaces ∧
    ReciprocityAllWeights.EtaleCohomologyOfVarieties.JannsenOverNumberFields ∧ ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamOverPAdicFields ∧ ReciprocityAllWeights.EtaleCohomologyOfVarieties.PotentiallySemistableOverPadicFields :=
  ReciprocityAllWeights.EtaleCohomologyOfVarieties.WeightMonodromyCohomology.whole

theorem faltingsDeRham : ReciprocityAllWeights.EtaleCohomologyOfVarieties.FaltingsDeRham := ReciprocityAllWeights.EtaleCohomologyOfVarieties.faltingsDeRham

theorem admissibleFields : ReciprocityAllWeights.AdmissibleFields₃.LanglandsReciprocityTotallyRealCM ∧ ReciprocityAllWeights.AdmissibleFields₃.LanglandsReciprocityAdmissibleFields :=
  ⟨ReciprocityAllWeights.AdmissibleFields₃.theoremOne ReciprocityAllWeights.AdmissibleFields₃.claim, ReciprocityAllWeights.AdmissibleFields₃.theoremTwo ReciprocityAllWeights.AdmissibleFields₃.claim⟩

end Collection.Top
