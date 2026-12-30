import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.CompactLieGroups
import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.FlagOfRealFunction

namespace GaussianFoundations.Nullstellensatz
open Galois MeasureTheory GaussianFoundations.Flag

class Lemma72 : Prop where
  out {L : Lin} [Tensor L] [Complete L] {T : Type} [TopologicalSpace T] [CompactSpace T] [TopologicalSpace.MetrizableSpace T]
    [MeasurableSpace T] [BorelSpace T] {S : Set Site} {ρ ρ' : RankOneConstantFlag L} (w : Label L (T × T)) :
    IsState S ρ → IsState Sᶜ ρ' → (w.map Prod.fst).In (On S) → (w.map Prod.snd).In (On Sᶜ) → ∃ ν : Measure T, IsProbabilityMeasure ν ∧
      (∀ φ : T × T → ℝ, Continuous φ → (Continuous fun t => pair ρ' (flagOf (w.map Prod.snd) fun s => φ (t, s))) ∧
        pair (times ρ ρ') (flagOf w φ) ≤ ∫ t, pair ρ' (flagOf (w.map Prod.snd) fun s => φ (t, s)) ∂ν) ∧
      ∀ ψ : T → ℝ, Continuous ψ → entropy ρ + ∫ t, ψ t ∂ν ≤ Real.log (∫ t, Real.exp (ψ t) ∂(w.map Prod.fst).law)

end GaussianFoundations.Nullstellensatz
