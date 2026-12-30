import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.Assembly
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.Branches
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.Cramer

namespace ShtukaTheory.Abelian.Patch.Standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} {P : Patch X}

theorem infiniteRadius (S : P.Standard) : P.InfiniteRadius := Peak.PeakedThetaConclusion.infiniteRadius S (Peak.branches S)

theorem hasPeaks (S : P.Standard) (B : X.Basic) : P.HasPeaks :=
  Peak.PeakedThetaConclusion.hasPeaks S (Peak.branches S) B fun _ h => Peak.cramer (S.generic h)

end ShtukaTheory.Abelian.Patch.Standard
