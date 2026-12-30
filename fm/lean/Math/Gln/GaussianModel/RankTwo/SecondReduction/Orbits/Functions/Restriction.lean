import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.RestrictionToSubfield

namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Leaf

variable {τ : Scale} {F : Lin} [Tensor F] [Complete F] [IsRich F] {𝒜 : Polys τ F} {Z : Cover 𝒜 Motives.Qbar} {N N' : SubField F}

theorem Standard.within (s : Z.Standard) (m : Z.Moves N) (k : Z.Moves N') (h : (lineOf 𝒜).Within N') : Leaf.Within (s.leaf m) N' := ⟨h, k.tiny, k.apart⟩

end RankTwoForms.Integers.Orbits.Cover
