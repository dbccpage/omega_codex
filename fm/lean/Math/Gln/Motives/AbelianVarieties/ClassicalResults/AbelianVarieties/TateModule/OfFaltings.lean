import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.HomologyAndWeil
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian

theorem abelian_inputs_of_faltings (hF : MainClauses.AbelianCuspForms.Faltings) (hk : StKernel) (hr : StRosati) (hw : StWeilRestriction) :
    ShtukaTheory.Abelian.NumberFieldAbelianVarietyTheorems := by
  intro K _ _
  refine ⟨hw K, fun A => ?_⟩
  have hA := (MainClauses.AbelianCuspForms.premises_of_faltings MainClauses.AbelianCuspForms.fromFermatFiles hF).1 K (MainClauses.AbelianCuspForms.Bridge.toCol A)
  refine ⟨homology A, fun φ _ => weil A φ, ?_, ?_, ?_, ?_⟩
  · intro ℓ _ n ρ S φ _ f hf
    exact hk K A ℓ n ρ S φ f hf
  · intro ℓ _ n ρ S
    exact hA.semisimple (MainClauses.AbelianCuspForms.Bridge.tateToCol S)
  · intro ℓ _ n ρ S u hu
    exact hA.tate (MainClauses.AbelianCuspForms.Bridge.tateToCol S) u hu
  · intro ℓ _ n ρ S
    exact hr K A ℓ n ρ S

end AbelianMotives.ClassicalResults₂
