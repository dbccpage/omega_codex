import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.Tubes.Main

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Separation

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {𝒞 : Coords K}

theorem Separation.Coords.IsAlgebraic.distinct (al : 𝒞.IsAlgebraic) (law : 𝒞.HasLaw W σ) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ R₀ in atTop, ∀ᶠ R₁ in atTop, 𝒞.Distinct (𝒞.Good δ R₀ R₁) W σ :=
  (al.windows p).mono fun _ h => h.mono fun _ w =>
    have t := Coords.translation al w
    (al.noTinyMaps w).distinct al law (al.charts _) w (Coords.matching al (al.charts _) w t) (Coords.commutes al (al.charts _) w t)

theorem Model.separated (c : 𝓜.HasCoords) (t : 𝓜.ModelHasUniformTests) (i : 𝓜.S.Ideals) : 𝓜.Separated :=
  have ⟨_, al, law, m, r⟩ := c
  separated_of_distinct t i m r fun _ => al.distinct law

end SteinbergRankThree
