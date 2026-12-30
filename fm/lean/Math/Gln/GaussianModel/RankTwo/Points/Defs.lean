import Gln.GaussianModel.RankTwo.Points.Ruled.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Defs
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.Defs
import Gln.GaussianModel.RankTwo.Lattices.SpaceOfLattices

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Filter Topology ValuedField

abbrev skew (δ r : ℝ) : Member := .of δ (δ / r)

def blocks (δ r : ℝ) (j k : ℕ) : Multiset Member := .replicate j (skew δ r) + .replicate k (skew δ r).mirror

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin K)

variable {S f} in
def Sample.Separates (Q : Sample S f) (w : Weight Q.P) (plane : Q.P → Lattices.Lat) : Prop :=
  ∀ ⦃U : Set Lattices.Lat⦄ ⦃ε : ℝ⦄, MeasurableSet U → 0 < ε → ∃ s, Member.total s ≤ ε ∧ ∃ J : Samp K.Res Q.P, J.IsSub ((Q.plain s).map red) ∧
    (w fun z => |2 ^ s.card * J.rank z - U.indicator 1 (plane z)|) ≤ ε

variable {S f} in
def Sample.Balanced (Q : Sample S f) (w : Weight Q.P) : Prop :=
  ∀ (R : ℝ) ⦃ε : ℝ⦄, 0 < ε → ∃ η > 0, ∀ σ > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∃ n : ℕ, n * δ ≤ ε ∧
    ∀ O κ, S.Completes (skew δ r) (skew δ r).mirror σ η O κ →
      ∃ M, Q.IsLattice w (sysOver S f (O * S.prod (blocks δ r n n))) M ∧ ∀ j k : ℕ, j * δ ≤ R → k * δ ≤ R →
        let X := (M * Q.plain (blocks δ r j k)).map red
        X.deficit w (κ * (j * δ) * (k * δ)) ≤ ε * κ * w X.rank

structure Quadrics extends Sample S f where
  w : Weight P
  generic : toSample.IsGeneric w
  plane : P → Lattices.Lat
  law {φ : Lattices.Lat → ℝ} : Measurable φ → Bdd φ → (w fun z => φ (plane z)) = ∫ Λ, φ Λ
  separate : toSample.Separates w plane
  balanced : toSample.Balanced w
  ruled : toSample.Ruled w

variable {S f}

instance (Q : Quadrics S f) : Q.w.IsMean := Q.generic.isMean

end RankTwoForms.Points
