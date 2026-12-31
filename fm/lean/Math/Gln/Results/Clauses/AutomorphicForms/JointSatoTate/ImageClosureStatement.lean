import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Statement

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter FontaineMazurTheory.Elliptic
open FontaineMazurTheory.SatoTate (HasNaturalMean)
open GeneralLinearForms.MainStatements₂.Classical2 (Normal nm)
open GeneralLinearForms.MainStatements₂.Sato2 (Moment Apart IsDihedral)

namespace MainClauses.ArithmeticGeometry.Joint
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI SphI)
open Lift (U)

variable (D : Datum) (k : Fld) [NumberField k]

def FrobeniusClasses : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (A : J → Isob k) (ρ : ∀ i, Rep D k (n i)) (v z z'), (∀ i, IsParameter (A i) (ρ i) ∧ SphI (A i) v) →
  IsFrobenius v z → IsFrobenius v z' → IsConj (toImage (family ρ) z) (toImage (family ρ) z')

def TwoImages (D' : Datum) : Prop := ∀ (n : ℕ) (A : Isob k) (ρ : Rep D k n) (ρ' : Rep D' k n), IsParameter A ρ → IsParameter A ρ' → (Untwisted ρ ↔ Untwisted ρ') ∧
  (Set.range fun x : image ρ => x.val.val.charpoly) = (Set.range fun x : image ρ' => x.val.val.charpoly) ∧
  ∀ [MeasurableSpace (image ρ)] [BorelSpace (image ρ)] (μ : Measure (image ρ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [MeasurableSpace (image ρ')] [BorelSpace (image ρ')] (μ' : Measure (image ρ')) [μ'.IsHaarMeasure] [IsProbabilityMeasure μ'],
    μ.map (fun x => Law.coefficients x.val.val) = μ'.map fun x => Law.coefficients x.val.val

def Products : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (π : J → CF k) (ρ : ∀ i, Rep D k (n i)), (∀ i, IsParameter {π i} (ρ i) ∧ HasNonscalarInfChar (π i) ∧ Moment (satI {π i}) 4 2) →
  (Pairwise fun i j => Apart (satI {π i}) (satI {π j})) → ∀ s : ∀ i, U (n i), (∀ i, (s i).val.det = 1) → s ∈ image (family ρ) ∧
    ∀ (m : ℕ) (τ : Rep D k m), IsSolvable (image τ) → (s, 1) ∈ image ((family ρ).prod τ)

def MixedCurves : Prop := ∀ (K : Type) [Field K] [NumberField K] (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic],
  (∀ (e : K →+* ℂ) α, ¬HasComplexMultiplier (W.map e) α) → (∃ (e : K →+* ℂ), ∃ α, HasComplexMultiplier (W'.map e) α) → ∃ μ, Law.Follows (Law.normalisedTrace W') μ ∧
    ∀ f : ℝ × ℝ → ℂ, Continuous f → HasNaturalMean (fun v => f (Law.normalisedTrace W v, Law.normalisedTrace W' v)) (∫ t, f t ∂Law.semicircle.prod μ)

def Example : Prop := ∃ (N N' : ℕ) (χ : DirichletCharacter ℂ N) (χ' : DirichletCharacter ℂ N'), ∃ f b η f' b' η', Normal (.hol 1) χ f b 0 η ∧ Normal (.hol 11) χ' f' b' 0 η' ∧
  ¬IsDihedral b ∧ ¬IsDihedral b' ∧ ¬Twisted (fun v : RamanujanSelberg.Pl ℚ => b (nm v)) fun v => b' (nm v)

def Further : Prop := GlobalCorrespondence ∧ MixedCurves ∧ Example ∧ ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k],
  FrobeniusClasses D k ∧ Products D k ∧ ∀ D' : Datum, D'.IsLanglands → TwoImages D k D'

end MainClauses.ArithmeticGeometry.Joint
