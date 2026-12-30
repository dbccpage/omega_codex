import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.FaithfulTensorNonvanishing
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality

set_option autoImplicit false

open MeasureTheory
open GeneralLinearForms.Unique.CharP (orthonormal)

namespace MainClauses.ArithmeticGeometry.Name

theorem s_tensor : St_tensor := by
  intro G n d j r inj irr
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  haveI : IsProbabilityMeasure μ := ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩
  obtain ⟨a, b, h⟩ := Tensor.meets μ j r inj (((orthonormal μ irr irr).trans (if_pos rfl)).trans_ne one_ne_zero)
  refine ⟨a, b, fun s e t ht hs => (h s e t hs).imp fun i hi => ?_⟩
  by_contra ne
  exact hi ((orthonormal μ (ht i) irr).trans (if_neg fun x => ne x.symm))

end MainClauses.ArithmeticGeometry.Name
