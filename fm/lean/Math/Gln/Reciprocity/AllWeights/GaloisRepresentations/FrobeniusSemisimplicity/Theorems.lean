import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrongCompatibility
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Main

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Parameters

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

theorem all_of [Borrowed] [Inputs.EllipticCurves] [c : Correspondence] [Modularity] :
    FrobeniusSemisimplicity ∧ ForTateTwists ∧ StrongCompatibility ∧ StrongIndependence :=
  have e : Exactness := fun _ _ i _ _ _ _ _ _ h => LocalGlobalCompatibility.isExact_of_isCompatible c.supercuspidal i h
  ⟨frobeniusSemisimplicity_of, forTateTwists_of, strongCompatibility_of frobeniusSemisimplicity_of e,
    strongIndependence_of frobeniusSemisimplicity_of e⟩

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
