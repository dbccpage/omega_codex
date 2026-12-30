import Gln.GaussianModel.MaassForms.HardSubspace.Scales.Cube
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.SubspaceOnBits

namespace Maass.HardSubspace₂.Scales
open GaussianFoundations Filter

instance hasScales [HasFlags] : HasScales where
  out := by
    obtain ⟨c, p, long⟩ := exists_long
    obtain ⟨c', p', j₀, met⟩ := exists_neutral_met p
    refine ⟨c', p', (218736 / c) ^ 5, j₀, fun K _ _ R n ε e => ?_⟩
    obtain ⟨J, long, ⟨g, cube⟩, big⟩ := ((long (Option R)).and ((exists_cube p n e).and (R.eventually_all.2 fun r _ => eventually_gt_atTop r.level))).exists
    refine (long K (·.elim g fun r => letters r J)).imp' fun L _ s h => ?_
    choose y h using h
    exact ⟨cube L _ (h none), fun r m o => met L r J _ s (h (some ⟨r, m⟩)) o (big r m)⟩

end Maass.HardSubspace₂.Scales
