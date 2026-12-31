import Gln.GaussianModel.Ramanujan.Module.Large.Defs
import Gln.GaussianModel.Ramanujan.Variety.ZariskiCovering
import Gln.GaussianModel.Ramanujan.Variety.LocalProperties
import Gln.GaussianModel.Ramanujan.LengthCategory.Defs

noncomputable section
namespace RamanujanBound.Axes

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  (𝔸 : Axes 𝒜 r) {k : Type} [CommRing k] (X : Variety k) [Algebra X.A B]

structure Base where
  deg : X.G →+ G
  injective : Function.Injective deg
  mem {g : X.G} {a : X.A} : a ∈ X.deg g → algebraMap X.A B a ∈ 𝒜 (deg g)
  irr (i) : ∃ n : ℕ, 𝔸.x i ^ n ∈ X.irr • (⊤ : Submodule X.A B)

variable {X}

def Vanishes (J : Ideal X.A) (b : B) : Prop := ∀ i, ∃ n : ℕ, 𝔸.x i ^ n * b ∈ J • (⊤ : Submodule X.A B)

end RamanujanBound.Axes
