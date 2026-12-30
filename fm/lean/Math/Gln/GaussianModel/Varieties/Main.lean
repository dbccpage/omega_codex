import Gln.GaussianModel.Varieties.PointCounts.Main
import Gln.GaussianModel.Varieties.PointCounts.IntegralModel
import Gln.GaussianModel.Varieties.Pascal.Existence
import Gln.GaussianModel.Varieties.Tate.Main

namespace GaussianVarieties
open Statement Ground

theorem holds [Ground] : Holds := ⟨germs, gal, Weil.acts.theorem1, germs_const, isLocallyConstant_gal, Count.theorem2, Count.theorem3⟩

theorem theorems : Theorems := let ⟨g⟩ := nonempty_ground; ⟨g.toSetting, holds⟩

theorem varieties : Varieties := ⟨fun X Y => ⟨_, _, _, Weil.isProduct_segre X Y⟩, fun _ _ _ => Count.exists_general⟩

theorem hasseWeil : HasseWeil := Tate.hasseWeil theorems

end GaussianVarieties
