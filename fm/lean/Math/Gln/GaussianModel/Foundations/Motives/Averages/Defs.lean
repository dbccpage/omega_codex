import Gln.GaussianModel.Foundations.Motives.Averages.Definition
import Gln.GaussianModel.Foundations.Motives.Ramps.Defs

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Places
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

structure IsPart (p : Nat.Primes) (U : Set L.Place) : Prop where
  measurableSet : MeasurableSet U
  exists_div : ∃ V : L.Div, 0 ≤ V ∧ ∀ᵐ v, order V v = U.indicator (D.ord p) v

structure IsMarks {β : Type*} (m : PrimePlace L → β) : Prop where
  finite (p) : (range fun v => m (p, v)).Finite
  isPart (p) (U : Set β) : IsPart D p {v | m (p, v) ∈ U}

structure Avg (w : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) : Prop where
  nonneg (p) : 0 ≤ w p
  pos : 0 < s
  marks : IsMarks D m

variable (L) in
class Averages : Prop extends RampLaws L where
  mean_average {D : PrimeDivisors L Nat.Primes} {w s m} : Avg D w s m → (average D w s m).mean = ∫ ω, (m ω).mean ∂loads D w
  average_aut {D : PrimeDivisors L Nat.Primes} {w s m} (h : Avg D w s m) (τ : Aut L) : average D w s (fun ω => τ • m ω) = τ • average D w s m
  average_perm {D : PrimeDivisors L Nat.Primes} {w s m} (h : Avg D w s m) (g) :
    average D w s (fun ω => (m ω).map (.ofEmb (perm g))) = (average D w s m).map (.ofEmb (perm g))
  on_average {D : PrimeDivisors L Nat.Primes} {w s m S} : Avg D w s m → (∀ ω, (m ω).In (On S ·)) → (average D w s m).In (On S ·)
  average_add_apart {D : PrimeDivisors L Nat.Primes} {w s m m' S} : Avg D w s m → IsMarks D m' → (∀ ω, (m ω).In (On S ·)) →
    (∀ ω, (m' ω).In (On Sᶜ ·)) → average D w s (fun ω => m ω + m' ω) = average D w s m + average D w s m'
  d2_average_le {D : PrimeDivisors L Nat.Primes} {w s m m'} : Avg D w s m → IsMarks D m' →
    d2 (average D w s m) (average D w s m') ≤ ∫ ω, rampDist ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w
  dist_average_le {D : PrimeDivisors L Nat.Primes} {w s m m'} : Avg D w s m → IsMarks D m' →
    dist (average D w s m) (average D w s m') ≤ ∫ ω, rampDist₁ ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w
  excess_average_le {D : PrimeDivisors L Nat.Primes} {w s m m'} {c : PrimePlace L → ℝ} : Avg D w s m → IsMarks D m' → Integrable c (loads D w) →
    excess (average D w s m) (average D w s m') (∫ ω, c ω ∂loads D w) ≤ ∫ ω, excess (m ω) (m' ω) (c ω) ∂loads D w
  convex_cost_average_le {D : PrimeDivisors L Nat.Primes} {w s m m' φ} : Avg D w s m → IsMarks D m' → IsYoung φ → w.degree ≤ 1 →
    cost φ (average D w s m) (average D w s m') ≤ ∫⁻ ω, cost φ (m ω) (m' ω) ∂loads D w
  integral_rampPairing_le {D : PrimeDivisors L Nat.Primes} {w s m} {z : L.SubspaceFlag} : Avg D w s m → z.height ≠ ∞ →
    ∫ ω, response ω.2 (markOrder D w s ω) (m ω) z ∂loads D w ≤ pair (average D w s m) z + z.height.toReal / s
  height_average_ne_top {D : PrimeDivisors L Nat.Primes} {w s m} : Avg D w s m → (average D w s m).height ≠ ∞
  integral_rampPairing_average {D : PrimeDivisors L Nat.Primes} {w s m} : Avg D w s m →
    ∫ ω, response ω.2 (markOrder D w s ω) (m ω) (average D w s m) ∂loads D w = ‖average D w s m‖ ^ 2 + (average D w s m).height.toReal / s
  isBundle_average {D : PrimeDivisors L Nat.Primes} {w s m} (h : Avg D w s m) (t) : Bdl (average D w s m t)
  integral_rampPairing_step {D : PrimeDivisors L Nat.Primes} {w s m} (h : Avg D w s m) (t) :
    ∫ ω, response ω.2 (markOrder D w s ω) (m ω) (ind (average D w s m t)) ∂loads D w =
      (average D w s m).meanOn (average D w s m t) + ht (average D w s m t) / s
  average_congr {D : PrimeDivisors L Nat.Primes} {w w' s s' m m'} : Avg D w s m → Avg D w' s' m' →
    (∀ p, ∀ᵐ v ∂placesOver D p, (s * w p) • m (p, v) = (s' * w' p) • m' (p, v)) → s • average D w s m = s' • average D w' s' m'

export Averages (mean_average average_aut average_perm on_average average_add_apart d2_average_le dist_average_le excess_average_le
  convex_cost_average_le integral_rampPairing_le height_average_ne_top integral_rampPairing_average isBundle_average integral_rampPairing_step average_congr)

end GaussianFoundations.Motives
