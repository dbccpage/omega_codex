import Gln.GaussianModel.Foundations.Motives.Limits.RampConvergenceInLaw
import Gln.GaussianModel.Foundations.Motives.Limits.FrobeniusLaw
import Gln.GaussianModel.Foundations.Motives.Limits.TameSequences
import Gln.GaussianModel.Foundations.Motives.Limits.Extensions

namespace GaussianFoundations.Motives
open Filter SubspaceLimitRule
open Integers (placesOver)

example {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) (y z : ℕ → L.SubspaceFlag)
    (a : IsTameFlag (hyperfilter ℕ) y) (b : IsTameFlag (hyperfilter ℕ) z) (τ : GalQ → Aut L) (c : IsLocallyConstant τ) :
    ∃ (Λ : SubspaceLimitRule (hyperfilter ℕ) L L) (Y Z : L.SubspaceFlag), Λ.Tends y Y ∧ Λ.Tends z Z ∧ ∀ p, ∀ Δ > 0, ∀ ε η,
      η < (placesOver D p).real {v | rampDist v (Δ * D.ord p v) (τ (F (p, v)) • Y) Z < ε} →
        ∀ᶠ n in hyperfilter ℕ, η < (placesOver D p).real {v | rampDist v (Δ * D.ord p v) (τ (F (p, v)) • y n) (z n) < ε} := by
  obtain ⟨Λ, a, b, k, g⟩ := ((eventually_tends a).and ((eventually_tends b).and ((eventually_keeps _ F).and
    (c.range_finite.eventually_all.2 fun t _ => SubspaceLimitRule.eventually_const _ (Aut.graph t))))).exists
  refine ⟨Λ, _, _, a, b, fun p Δ d ε η => ?_⟩
  have l := (k.frob p).select c (fun t n v => rampDist v (Δ * D.ord p v) (t • y n) (z n))
    (fun t v => rampDist v (Δ * D.ord p v) (t • Λ.flag y) (Λ.flag z)) fun σ => (k.prime p).law_rampDist (a.aut (g _ ⟨σ, rfl⟩)) b d
  exact l.eventually_lt (S := Set.Iio ε) isOpen_Iio

end GaussianFoundations.Motives
