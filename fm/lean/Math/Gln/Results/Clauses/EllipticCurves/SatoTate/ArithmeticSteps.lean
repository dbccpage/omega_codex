import Gln.Results.Clauses.EllipticCurves.SatoTate.Statement
import Gln.Results.Clauses.EllipticCurves.SatoTate.MeasureSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic
open GeneralLinearForms.MainStatements₂ (PrimeSum)

namespace MainClauses.ArithmeticGeometry.Law

def Weakly {K : Type} [Field K] [NumberField K] (x : HeightOneSpectrum (𝓞 K) → ℝ) (μ : Measure ℝ) : Prop :=
  (∀ f : ℝ → ℂ, Continuous f → HasNaturalMean (fun v => f (x v)) (∫ t, f t ∂μ)) ∧
    ∀ P : ℂ[X], PrimeSum (fun v => P.eval (x v : ℂ)) fun X => (∫ t, P.eval (t : ℂ) ∂μ) * X

def St_three : Prop := St_measure → GeneralLinearForms.MainStatements₂.Result ∧ GeneralLinearForms.MainStatements₂.AllFieldsComplements →
  (∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic],
    Weakly (normalisedTrace W) semicircle ∨ Weakly (normalisedTrace W) arcsineMeasure ∨ Weakly (normalisedTrace W) mixed) ∧
  (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℚ).IsElliptic ∧ Weakly (normalisedTrace (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℚ)) semicircle

def St_density : Prop := ∀ (K : Type) [Field K] [NumberField K] (x : HeightOneSpectrum (𝓞 K) → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
  (∀ f : ℝ → ℂ, Continuous f → HasNaturalMean (fun v => f (x v)) (∫ t, f t ∂μ)) →
    (∀ t S c, HasDensity S c → (∀ᶠ v in cofinite, v ∈ S → x v = t) → c ≤ μ.real {t}) ∧
    ∀ a b : ℝ, (∀ t, t = a ∨ t = b → μ {t} = 0 ∨ ∃ S, HasDensity S (μ.real {t}) ∧ ∀ᶠ v in cofinite, v ∈ S → x v = t) →
      HasDensity {v | x v ∈ Set.Icc a b} (μ.real (Set.Icc a b))

def St_inert : Prop := ∀ (K : Type) [Field K] [NumberField K] (D : ℤ) (s : AlgebraicClosure K), s ^ 2 = D → s ∉ Set.range (algebraMap K _) →
  ∃ S : Set (HeightOneSpectrum (𝓞 K)), HasDensity S (1 / 2) ∧ ∀ᶠ v in cofinite, v ∈ S → ∃ φ : Gal(AlgebraicClosure K/K), IsFrobenius v φ ∧ φ s = -s

end MainClauses.ArithmeticGeometry.Law
