import Gln.Results.Clauses.EllipticCurves.SatoTate.Defs
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Statement
import Gln.Reciprocity.FontaineMazur.EllipticCurves.Defs
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Statement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic
open GeneralLinearForms.MainStatements₂ (PrimeSum Equidistributed)

namespace MainClauses.ArithmeticGeometry.Law

variable {K : Type} [Field K] [NumberField K]

structure Follows (x : HeightOneSpectrum (𝓞 K) → ℝ) (μ : Measure ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  range (v) : x v ∈ Set.Icc (-1 : ℝ) 1
  mean (f : ℝ → ℂ) : Continuous f → HasNaturalMean (fun v => f (x v)) (∫ t, f t ∂μ)
  density (a b : ℝ) : HasDensity {v | x v ∈ Set.Icc a b} (μ.real (Set.Icc a b))
  error (P : ℂ[X]) : PrimeSum (fun v => P.eval (x v : ℂ)) fun X => (∫ t, P.eval (t : ℂ) ∂μ) * X

def normalisedTrace (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ℝ := traceAt W v / (2 * √(Ideal.absNorm v.asIdeal))

structure HasLaw (W : WeierstrassCurve K) (H : Set (GL (Fin 2) ℂ)) (μ : Measure ℝ) : Prop where
  follows : Follows (normalisedTrace W) μ
  group (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ →+* ℂ) ∧ (∃ ρ, IsTateRep (ℓ := ℓ) W ρ) ∧ ∀ (ι : PadicAlgCl ℓ →+* ℂ) ρ, IsTateRep W ρ → Law ι (cohomology ρ) ∧
    ∀ G, IsMaximalCompact (algebraicGroup ι (cohomology ρ)) G → (∃ g, ∀ k, k ∈ G ↔ g * k * g⁻¹ ∈ H) ∧
      (∀ x : _ → G, AreFrobeniusClasses ι (cohomology ρ) x → ∀ v, IsGood W v → (ℓ : 𝓞 K) ∉ v.asIdeal → (x v).val.val.trace / 2 = normalisedTrace W v) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν], ν.map (fun k => k.val.val.trace.re / 2) = μ

def Curves : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic],
  ((∀ (e : K →+* ℂ) α, ¬HasComplexMultiplier (W.map e) α) → HasLaw W SU2 semicircle) ∧
  ∀ (e : K →+* ℂ) α, HasComplexMultiplier (W.map e) α → (α ∈ Set.range e → HasLaw W U1 arcsineMeasure) ∧ (α ∉ Set.range e → HasLaw W NormaliserU1 mixed)

def Examples : Prop := ((⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℚ).IsElliptic ∧ ∀ (e : ℚ →+* ℂ) α, ¬HasComplexMultiplier ((⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℚ).map e) α) ∧
  ∀ (K : Type) [Field K] [NumberField K], (⟨0, 0, 0, 1, 0⟩ : WeierstrassCurve K).IsElliptic ∧ ∀ e : K →+* ℂ, HasComplexMultiplier ((⟨0, 0, 0, 1, 0⟩ : WeierstrassCurve K).map e) Complex.I

def coefficients {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) : ℂ := M.charpoly.coeff i

def Independence : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (A : AutomorphicTensorProduct.Isob F), IsLAlgebraic A →
  ∃ (Γ : Subgroup (Matrix.unitaryGroup (Fin (AutomorphicTensorProduct.rank A)) ℂ)) (x : HeightOneSpectrum (𝓞 F) → Γ) (μ : Measure (Fin (AutomorphicTensorProduct.rank A) → ℂ)), CompactSpace Γ ∧ IsEquidistributed x ∧ Equidistributed x ∧
    (∀ᶠ v in cofinite, (x v).val.val.charpoly.roots = (AutomorphicTensorProduct.satI A v).map fun α : ℂ => α / ‖α‖) ∧ IsProbabilityMeasure μ ∧
    (∀ f : (Fin (AutomorphicTensorProduct.rank A) → ℂ) → ℂ, Continuous f → HasNaturalMean (fun v => f (coefficients (x v).val.val)) (∫ c, f c ∂μ)) ∧
    (∀ [MeasurableSpace Γ] [BorelSpace Γ] (ν : Measure Γ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν], ν.map (fun k => coefficients k.val.val) = μ) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ σ : PadicAlgCl ℓ ≃+* ℂ,
      (∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin (AutomorphicTensorProduct.rank A)) (PadicAlgCl ℓ), IsGeometric ρ ∧ Matches σ ρ A) ∧
      ∀ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin (AutomorphicTensorProduct.rank A)) (PadicAlgCl ℓ), IsGeometric ρ → Matches σ ρ A → Law σ.toRingHom ρ ∧
        ∀ G, IsMaximalCompact (algebraicGroup σ.toRingHom ρ) G → (Set.range fun k : G => k.val.val.charpoly) = (Set.range fun k : Γ => k.val.val.charpoly) ∧
          ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν], ν.map (fun k => coefficients k.val.val) = μ

def Result : Prop := Curves ∧ Examples ∧ FontaineMazurTheory.SatoTateForEllipticCurves ∧ FontaineMazurTheory.SatoTateWithComplexMultiplication ∧ Independence

end MainClauses.ArithmeticGeometry.Law
