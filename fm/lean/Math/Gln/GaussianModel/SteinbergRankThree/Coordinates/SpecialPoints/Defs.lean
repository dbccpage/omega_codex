import Gln.GaussianModel.SteinbergRankThree.Coordinates.Defs
import Gln.GaussianModel.SteinbergRankThree.Line.PoleFrames
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames

noncomputable section

namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois Maass

variable {F : Type} [Field F] [NumberField F] {v : Ideles.Place F} {K L : Lin} [Tensor K] [Tensor L]

def Ample (𝒰 : Set (Maass.Frame L (Shift v) (Away v))) : Prop :=
  ∀ w > 0, ∀ R : Set Site, R.Countable → ∃ U ∈ 𝒰, U.width = w ∧ Disjoint U.sites R

def Carries (C : Curve K (Shift v) (Away v)) (𝒰 : Set (Maass.Frame L (Shift v) (Away v))) (j : SitedFieldEmbedding L K) (e : ℝ) (t : (Away v)ˣ) : Prop :=
  ∀ U ∈ 𝒰, ∃ T ∈ C.frames, T.width = U.width ∧ T.sites = U.sites ∧ ∀ B, T.K (e • pull t⁻¹ B) = j (U.K B)

end SteinbergRankThree.Line
