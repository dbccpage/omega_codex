import Gln.GaussianModel.RankTwo.Descent.DirectImageModel
import Gln.GaussianModel.RankTwo.BaseChange.Classes
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Defs

noncomputable section
namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)

abbrev above (U : Set Lattices.Lat) : Weight Q.P := Q.w.restrict (Q.plane ⁻¹' U)

abbrev blockFibre (p : ℝ × ℝ) (a b : ℝ) : Samp K.Res Q.P := (Q.plain (blocksOf p a b)).map red

def HasRect (M : Samp K.Res Q.P) (x : ℝ) (U : Set Lattices.Lat) (a : ℝ) (p : ℝ × ℝ) (α β ε : ℝ) : Prop := ∃ e, e * (Q.above U).mass ≤ ε ∧
  M.HasDoubleCut (Q.above U) (Q.blockFibre p a 0) (Q.blockFibre p 0 a) (α / a * 2 ^ ⌊a / p.1⌋₊) (β / a * 2 ^ ⌊a / p.1⌋₊) x e

structure Typed (s : ℝ × ℝ) (X : Sys (Fun K)) (U : Set Lattices.Lat) (a : ℝ) (p : ℝ × ℝ) (ε : ℝ) : Prop where
  fixed : (S.surf.map f).Fixed X
  degree : (S.surf.map f).degrees X 0 / s.1 + (S.surf.map f).degrees X 1 / s.2 ≤ 3 + ε
  lattice : ∃ M, Q.IsLattice Q.w X M ∧ Q.HasRect (M.map red) X.rank U a p ((1 - ε) * s.1) ((1 - ε) * (2 * s.2)) ε ∧
    Q.HasRect (M.map red) X.rank Uᶜ a p ((1 - ε) * (2 * s.1)) ((1 - ε) * s.2) ε

def IsNearWithin (s : ℝ × ℝ) (U : Set Lattices.Lat) (ε : ℝ) (η : (S.surf.map f).SystemClass₂) : Prop :=
  ∀ᶠ a in atTop, ∀ᶠ p in late, ∃ X X', Q.Typed s X U a p ε ∧ Q.Typed s X' Uᶜ a p ε ∧ dist ((S.surf.map f).cls X) η ≤ ε

def IsNear (s : ℝ × ℝ) (U : Set Lattices.Lat) (η : (S.surf.map f).SystemClass₂) : Prop := ∀ ε > 0, Q.IsNearWithin s U ε η

end RankTwoForms.Points.Quadrics
