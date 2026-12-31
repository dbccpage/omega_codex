import Gln.GaussianModel.RankTwo.Descent.Pairing.Defs
import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.FlatBoxSides
import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.MultiplicityCuts

namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f) {c : Fin 2 → ℝ} {ε : ℝ}

theorem exists_framed (c0 : ∀ i, 0 < c i) (e : 0 < ε) : ∀ᶠ a in atTop, ∀ᶠ p in late, ∃ F, Q.Framed F c a p ε :=
  (box_of_rulers Q.hasRulers c0 e).mono fun _ h => h.mono fun _ ⟨F, b, M, m, h⟩ => ⟨F, b, M, m, fun U _ => h U⟩

end RankTwoForms.Points.Quadrics
