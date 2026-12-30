import Gln.GaussianModel.Foundations.Integers.PrimeIntervals
import Gln.GaussianModel.Foundations.Flow.Constructions
import Gln.GaussianModel.Foundations.Integers.ThetaCode
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius
import Gln.GaussianModel.Foundations.Motives.Readings.Defs

namespace GaussianFoundations.Motives
open Filter Topology Integers

def TrueFrobenius {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (N : Cover Θ (.prod GalQ)) : Prop :=
  ∀ U ∈ 𝓝 (1 : GalQ), ∀ᶠ x in likely Θ.primes, ∃ σ, IsFrobenius x.1 σ ∧
    ∀ u ∈ N.act.periods x.2, (Flow.prod GalQ).pos u = Real.log x.1 → σ⁻¹ * Flow.snd GalQ u ∈ U

class NumberFields : Prop where
  out : ∃ (L₀ : Lin) (_ : World L₀) (Θ : Integers.Theta L₀), (Neutral : Class L₀).HasSwaps ∧
    ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] (φ : Ext L₀ L),
      HasReadings L ∧ ∃ N : Cover (Θ.map φ.weak) (.prod GalQ), TrueFrobenius N

end GaussianFoundations.Motives
