import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Model
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.Main

namespace SteinbergRankThree.Model
open GaussianFoundations GaussianFoundations.Galois Maass Filter Separation

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {𝒞 : Coords K}

theorem separated_of_distinct (t : 𝓜.ModelHasUniformTests) (i : 𝓜.S.Ideals) (m : 𝒞.Measures (𝓜.S.generic.comap 𝓜.cm)) (r : 𝓜.Reads 𝒞)
    (A : ∀ δ > 0, ∀ᶠ R₀ in atTop, ∀ᶠ R₁ in atTop, 𝒞.Distinct (𝒞.Good δ R₀ R₁) W σ) : 𝓜.Separated :=
  separated_of_dense t.denseOrbits (i.hasContacts _) m r A

end SteinbergRankThree.Model
