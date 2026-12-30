import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.ScaleOne
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FirstAveraging.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.WeakRank.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.Main

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Galois Grand FormsAsCovers.Blur

theorem blursTwice {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup L n) : DoubleSmoothing c :=
  Second.blursTwice_of (Second.blursOnce c) (Second.gradesMoved c) (Second.hasStencils c) fun _ m => (Thick.isThick c.generated c.mem m).1

end FormsAsCovers.Summit.Robustness
