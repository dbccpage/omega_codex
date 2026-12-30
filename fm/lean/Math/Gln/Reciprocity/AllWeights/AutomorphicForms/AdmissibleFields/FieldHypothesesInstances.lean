import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.HodgeTateWeights
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.CuspFormOfTrace

open NumberField

namespace ReciprocityAllWeights.AdmissibleFields₃

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Parameters

variable [Borrowed] [Correspondence] [Modularity] [Inputs.EllipticCurves] {F : CharactersWithLocalConditions.Fld} [NumberField F]

theorem At.ofRealOrCM (fields : Fields) (transfers : Transfers) (h : IsTotallyReal F ∨ IsCMField F) : At F :=
  .of_form_of_realOrCM fields transfers h fun _ _ σ _ _ _ => exists_form_of_trace σ fields transfers (fields.realOrCM F h)

theorem At.ofAdmissible (fields : Fields) (transfers : Transfers) (exact : Exact) (h : SolubleTowers.Admissible F) : At F :=
  .of_form_of_admissible fields transfers exact h fun _ _ σ _ _ _ => exists_form_of_trace σ fields transfers h

end ReciprocityAllWeights.AdmissibleFields₃
