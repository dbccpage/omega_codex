import Gln.GaussianModel.RankTwo.Planes.Main
import Gln.GaussianModel.RankTwo.GenericSurface.Main
import Gln.GaussianModel.RankTwo.Square.Main
import Gln.GaussianModel.RankTwo.Points.Main
import Gln.GaussianModel.RankTwo.Points.Consequences
import Gln.GaussianModel.RankTwo.Descent.Main
import Gln.GaussianModel.RankTwo.Multipliers.Main
import Gln.GaussianModel.RankTwo.BaseField.OverIntegers
import Gln.GaussianModel.RankTwo.Lattices.Main
import Gln.GaussianModel.RankTwo.Congruence.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.GenericPlaces.GenericSurface

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Maass Planes Arithmetic Filter

structure Stage where
  τ : Scale
  (L Ω : Lin)
  [world : World L]
  [large : Integers.Large L]
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  W : AllFields τ L
  Θ : Integers.Theta L
  [isOver : Nonempty Θ.Over]
  Q : Square Θ
  Y : Coordinate W
  S : GenericSurface Ω
  R : S.Realises Y
  swaps : Q.Swaps
  same (p) : Θ.primes.div p = W.primes.div p
  moves : Y.Faithful
  finite : Y.sites.Finite
  part : IsPart (⊤ : Galois.SubField Ω)

attribute [instance] Stage.world Stage.large Stage.tensor Stage.complete Stage.isOver

namespace Stage
variable (X : Stage)

theorem hasMass : X.S.HasMass := Points.Main.hasMass X.R X.Q X.same X.moves

def Near : Prop := ∀ 𝒦 t d φ, Tendsto t atTop atTop → Arithmetic.Depths t d → Descent.IsType φ → Nonempty (NearSide X.R (Points.Canonical X.R) X.Q 𝒦 φ t d)

def Far : Prop := ∀ 𝒦 φ, Congruence.HasFarSide X.R X.Θ X.Q 𝒦 φ

end Stage
end RankTwoForms
