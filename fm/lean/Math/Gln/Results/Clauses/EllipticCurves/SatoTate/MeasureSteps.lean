import Gln.Results.Clauses.EllipticCurves.SatoTate.Defs
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set

namespace MainClauses.ArithmeticGeometry.Law

def angles : Measure ℝ := ENNReal.ofReal π⁻¹ • volume.restrict (Icc 0 π)

def St_measure : Prop :=
  (angles.map cos = arcsineMeasure ∧ (angles.withDensity fun θ => ENNReal.ofReal (2 * sin θ ^ 2)).map cos = semicircle ∧
    ((2⁻¹ : ENNReal) • (angles + Measure.dirac (π / 2))).map cos = mixed) ∧
  (IsProbabilityMeasure semicircle ∧ IsProbabilityMeasure arcsineMeasure ∧ IsProbabilityMeasure mixed) ∧
  (semicircle (Icc (-1) 1)ᶜ = 0 ∧ arcsineMeasure (Icc (-1) 1)ᶜ = 0 ∧ mixed (Icc (-1) 1)ᶜ = 0) ∧
  (NoAtoms semicircle ∧ NoAtoms arcsineMeasure ∧ mixed.real {0} = 1 / 2 ∧ ∀ t ≠ 0, mixed {t} = 0) ∧
  (∀ a b : ℝ, -2 ≤ a → a ≤ b → b ≤ 2 → semicircle.real (Icc (a / 2) (b / 2)) = ∫ t in a..b, √(4 - t ^ 2) / (2 * π) ∧
    arcsineMeasure.real (Icc (a / 2) (b / 2)) = (arcsin (b / 2) - arcsin (a / 2)) / π ∧
    mixed.real (Icc (a / 2) (b / 2)) = (arcsin (b / 2) - arcsin (a / 2)) / (2 * π) + if a ≤ 0 ∧ 0 ≤ b then 1 / 2 else 0) ∧
  (∀ n : ℕ, ∫ t, (Polynomial.Chebyshev.U ℂ n).eval (t : ℂ) ∂semicircle = (if 0 ∣ n then 1 else 0) ∧
    ∫ t, (Polynomial.Chebyshev.U ℂ n).eval (t : ℂ) ∂arcsineMeasure = (if 2 ∣ n then 1 else 0) ∧
    ∫ t, (Polynomial.Chebyshev.U ℂ n).eval (t : ℂ) ∂mixed = if 4 ∣ n then 1 else 0) ∧
  (∫ t, t ^ 4 ∂semicircle = 1 / 8 ∧ ∫ t, t ^ 4 ∂arcsineMeasure = 3 / 8 ∧ ∫ t, t ^ 4 ∂mixed = 3 / 16) ∧
  (∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → semicircle (Ioo a b) ≠ 0 ∧ arcsineMeasure (Ioo a b) ≠ 0 ∧ mixed (Ioo a b) ≠ 0) ∧
  semicircle.real (Icc (1 / 2) 1) ≠ arcsineMeasure.real (Icc (1 / 2) 1) ∧ semicircle.real (Icc (1 / 2) 1) ≠ mixed.real (Icc (1 / 2) 1)

def St_group : Prop := St_measure → ∀ (G : Subgroup (GL (Fin 2) ℂ)), IsCompact (G : Set (GL (Fin 2) ℂ)) → (∀ k ∈ G, k.val.det = 1) →
  ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (μ : Measure ℝ), ν.map (fun k => k.val.val.trace.re / 2) = μ →
    (μ = semicircle → ∃ g, ∀ k, k ∈ G ↔ g * k * g⁻¹ ∈ SU2) ∧ (μ = arcsineMeasure → ∃ g, ∀ k, k ∈ G ↔ g * k * g⁻¹ ∈ U1) ∧ (μ = mixed → ∃ g, ∀ k, k ∈ G ↔ g * k * g⁻¹ ∈ NormaliserU1)

end MainClauses.ArithmeticGeometry.Law
