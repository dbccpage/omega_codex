import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.WeylCriterionMean

set_option autoImplicit false

noncomputable section

open MeasureTheory FontaineMazurTheory.SatoTate

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem st_weyl : St_Zar → St_Tens → St_Compact → St_Weyl := by
  intro hZ hT hC F K m _ _ _ _ _ _ _ _ j x hj inj h
  letI := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  haveI : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) := ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩
  refine ⟨Measure.haarMeasure ⊤, inferInstance, this, fun f hf cl => ?_⟩
  refine WeylCriterionMean.criterion (M := fun a s => HasNaturalMean (fun 𝔭 => a (x 𝔭)) s) _ hZ hT hC
    ⟨fun c => .const c, fun ha hb => ha.add hb, fun c ha => ha.const_mul c, fun ha => .of_near fun ε hε => ?_⟩ j hj inj h f hf cl
  obtain ⟨b, t, hb, ht, near⟩ := ha ε hε
  exact ⟨_, t, hb, ht, .of_forall fun 𝔭 => near _⟩

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
