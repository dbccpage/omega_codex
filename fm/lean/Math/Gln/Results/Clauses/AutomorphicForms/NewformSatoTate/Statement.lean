import Gln.Results.Clauses.EllipticCurves.SatoTate.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.Statement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic
open GeneralLinearForms.MainStatements₂ (PrimeSum Simple)
open GeneralLinearForms.MainStatements₂.Classical2 (Kind Normal Belongs nm)
open GeneralLinearForms.MainStatements₂.Sato2 (IsDihedral Klein)

namespace MainClauses.ArithmeticGeometry.Law

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ)

def eigenvalue (s : ℂ → ℂ) (v : HeightOneSpectrum (𝓞 ℚ)) : ℂ := b (nm v) / (2 * s (χ (nm v)))

structure HeckeLaw (μ : Measure ℝ) : Prop where
  trivial : χ = 1 → (∀ p : ℕ, p.Prime → (b p).im = 0) ∧ Follows (fun v : HeightOneSpectrum (𝓞 ℚ) => (b (nm v)).re / 2) μ
  signed (s : ℂ → ℂ) : (∀ c, s c ^ 2 = c) → (∀ v, (eigenvalue χ b s v).im = 0) ∧ Follows (fun v => (eigenvalue χ b s v).re) μ
  mean (f : ℝ → ℂ) : Continuous f → HasNaturalMean (fun v : HeightOneSpectrum (𝓞 ℚ) => f (‖b (nm v)‖ / 2)) (∫ t, f t ∂μ.map abs)
  density (x y : ℝ) : HasDensity {v : HeightOneSpectrum (𝓞 ℚ) | ‖b (nm v)‖ / 2 ∈ Set.Icc x y} ((μ.map abs).real (Set.Icc x y))

def IndependentOfCharacter : Prop := ∀ (s h : ℂ → ℂ) (f : ℝ → ℂ), (∀ c, s c ^ 2 = c) → Continuous f →
  HasNaturalMean (fun v => h (χ (nm v)) * f (eigenvalue χ b s v).re) ((∑ᶠ u : (ZMod N)ˣ, h (χ u)) / N.totient * ∫ t, f t ∂semicircle)

def ArtinLaw (κ : Kind) (e : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (r : Gal(E/ℚ) →* GL (Fin 2) ℂ), Function.Injective r ∧ Simple (fun σ => (r σ).val) ∧ Belongs κ χ b r e ∧
    (∃ i j, Klein (Gal(E/ℚ) ⧸ Subgroup.center Gal(E/ℚ)) i j) ∧ ∀ F : ℂ → ℂ → ℂ, let m := (∑ σ, F (r σ).val.trace (r σ).val.det) / Module.finrank ℚ E
      HasNaturalMean (fun v : HeightOneSpectrum (𝓞 ℚ) => F (b (nm v)) (χ (nm v))) m ∧ PrimeSum (fun v : HeightOneSpectrum (𝓞 ℚ) => F (b (nm v)) (χ (nm v))) fun X => m * X

def Newforms : Prop :=
  (∀ (κ : Kind) (N : ℕ) (χ : DirichletCharacter ℂ N) f b e η, Normal κ χ f b e η →
    (κ.s ≠ 0 → (¬IsDihedral b → HeckeLaw χ b semicircle ∧ IndependentOfCharacter χ b) ∧ (IsDihedral b → HeckeLaw χ b mixed)) ∧ (κ.s = 0 → ArtinLaw χ b κ e)) ∧
  ∃ (N : ℕ) (χ : DirichletCharacter ℂ N), ∃ f b e η, Normal (.hol 1) χ f b e η

end MainClauses.ArithmeticGeometry.Law
