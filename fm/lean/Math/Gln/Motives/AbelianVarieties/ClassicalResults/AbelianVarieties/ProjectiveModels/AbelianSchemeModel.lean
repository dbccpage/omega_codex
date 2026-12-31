import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.Smoothness
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.MultiplicationEtale
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.IntegralFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.Cv

theorem wModel_of : WModel := fun _ _ _ _ _ _ _ X j G hg hj =>
  { pos := hg
    homog := hj.homog
    has_on := wHasOn_of hj
    exists_has := fun φ _ => wExistsHas_of VersalFamily.coords hj φ
    has_iff := wHasIff_of VersalFamily.coords hj
    has_map := wHasMap_of
    cover := wCover_of VersalFamily.coords
    smooth := pre_smooth hj
    dim := fun φ _ => pre_dim hj φ
    div := pre_div X j G
    integral := fun φ _ _ ι Q => pre_integral X j G φ ι Q }

end AbelianMotives.ClassicalResults₂.Cv
