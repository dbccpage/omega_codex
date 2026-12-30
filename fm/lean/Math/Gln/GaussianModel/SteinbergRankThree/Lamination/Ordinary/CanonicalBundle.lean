import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {v w : ℝ}

@[fun_prop] theorem isFn_gamma_smul {P : Type} [Leaf P] {𝕜} {f : P → Hs} (h : IsFn 𝕜 f) (γ : Γ) : IsFn 𝕜 fun z => γ • f z := Hs.isFn_sl_smul h _

@[simp] theorem metric_pos (w) (i : σ) (g z) : 0 < metric w i g z := pow_pos (canon_pos z) _

@[simp] theorem canonical_zero : canonical (σ := σ) 0 = 1 := by ext; simp [canonical]

@[simp] theorem metric_zero : metric (σ := σ) 0 = 1 := by ext; simp [metric]

theorem canonical_add (a : 0 ≤ v) (b : 0 ≤ w) : (canonical (σ := σ) (v + w)).Same (canonical v * canonical w) :=
  fun _ => (scaledExponent_add a b).mono fun _ e => by ext; simp [canonical, e, mul_add, pow_add, -inv_pow]

theorem metric_add (a : 0 ≤ v) (b : 0 ≤ w) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, metric (v + w) i g z = metric v i g z * metric w i g z :=
  (scaledExponent_add a b).mono fun _ e => by simp [metric, e, pow_add]

theorem cocycle_polarisation (w) : (polarisation.cocycle (σ := σ) w).Same (canonical (2 * w)) :=
  fun _ => (eventually_exponent_nat_mul 2 w).mono fun i (e : expo (2 * w) i = _) => by ext; simp [canonical, polarisation, e, ← pow_mul, ← mul_assoc]

theorem weight_polarisation (w) : ∀ᶠ i : σ in σ.𝒰, polarisation.weight w i = metric (2 * w) i :=
  (eventually_exponent_nat_mul 2 w).mono fun i (e : expo (2 * w) i = _) => by ext; simp [metric, Polarisation.weight, polarisation, e, pow_mul]

theorem isMetric_canon {H : Type} [TopologicalSpace H] [MeasurableSpace H] : IsMetric fun (_ : σ) (_ : H) => canon := (nef_canon ⊥).isMetric canon_pos

theorem isNef_canon {H : Type} [TopologicalSpace H] [MeasurableSpace H] : IsNef fun (_ : σ) (_ : H) => canon := (nef_canon ⊥).isNef

theorem isMetric_metric (w) : IsMetric (metric (σ := σ) w) := isMetric_canon.power (.expo w)

theorem isNef_metric (w) : IsNef (metric (σ := σ) w) := isNef_canon.power (.expo w)

theorem isWide_metric (h : 0 < w) : IsWide polarisation.ω (metric (σ := σ) w) :=
  (polarisation.isWide (half_pos h)).congr polarisation.ample (isMetric_metric w).1 fun _ _ =>
    (weight_polarisation (w / 2)).mono fun _ e _ _ => by rw [e, mul_div_cancel₀ _ two_ne_zero]

theorem keeps_metric (w) : (canonical (σ := σ) w).Keeps (metric w) := fun γ => .of_forall fun i _ z => by
  simp only [canonical, metric, pow_mul, nnnorm_pow, ← mul_pow, canon_inv_smul]

macro_rules | `(tactic| ordinary) => `(tactic| first
  | ordinary_by isMetric_canon, isNef_canon, isMetric_metric, isNef_metric, keeps_metric
  | (with_reducible exact isWide_metric (by first | positivity | apply_assumption)))

end SteinbergRankThree.Lam
