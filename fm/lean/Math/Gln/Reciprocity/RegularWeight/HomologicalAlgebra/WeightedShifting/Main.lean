import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.IntegralEntries
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.Main
namespace WeightedShifting
theorem hGx_holds : ∀ n, 0 < n → HGx n := hGx_van fun [IwahoriModel.Rank] => NearbyCycles.vanishing
theorem intS_holds : ∀ s n, 0 < n → NonPolarizableAndCovers.J.InteriorClassesShiftFamilies s n := interior_of_vanishing fun [IwahoriModel.Rank] => NearbyCycles.vanishing
theorem interiorAllDegreesAnyWeight_holds : ∀ n, 0 < n → InteriorAllDegreesAnyWeight n := interiorAllDegreesAnyWeight_van fun [IwahoriModel.Rank] => NearbyCycles.vanishing
end WeightedShifting
