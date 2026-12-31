import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.SmallMapsTiled
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Main

namespace SteinbergRankThree.Separation.Coords.IsAlgebraic
open GaussianFoundations Filter

variable [Datum] {K : Lin} [Tensor K] [Complete K] {𝒞 : Coords K} (al : 𝒞.IsAlgebraic)
include al

theorem windows {δ : ℝ} (e : 0 < δ) : ∀ᶠ R₀ in atTop, ∀ᶠ R₁ in atTop, 𝒞.Windows (𝒞.Good δ R₀ R₁) :=
  (realWindows al (al.charts Unit) e).mono fun _ h => h.mono fun _ W => W.windows al al.denominators

theorem noTinyMaps {good} (W : 𝒞.Windows good) : 𝒞.NoTinyMaps good := W.noTinyMaps al (al.thick Unit)

end SteinbergRankThree.Separation.Coords.IsAlgebraic
