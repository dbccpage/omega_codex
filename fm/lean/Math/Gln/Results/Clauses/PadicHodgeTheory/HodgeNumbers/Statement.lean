import Gln.Results.Clauses.LFunctions.SerreFactors.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs
import Gln.Reciprocity.AllWeights.Schemes.Bertini.HomogeneousCoordinates
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Statement

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory Complex ReciprocityAllWeights.EtaleCohomologyOfVarieties GeneralLinearForms.MainStatements₂
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Hodge

def cone {R K : Type} [CommRing R] [Field K] {X : Scheme.{0}} {n : ℕ} (e : X ⟶ Space R n) (φ : R →+* K) : Set (Fin (n + 1) → K) :=
  {a | ∃ x : Points (e ≫ Space.π R n) φ, HasCoords (x.1 ≫ e) a}

section

variable {ι : Type} [Fintype ι] (Z : Set (ι → ℂ)) (i : ℕ)

def betti : ℕ := Module.finrank ℂ (DeRham.cohomology Z i)

def hodgeNumber (a : ℕ) : ℕ := Module.finrank ℂ (DeRham.piece Z i a)

def hodgeTypes : Multiset ℤ := ∑ a ∈ Finset.range (i + 1), Multiset.replicate (hodgeNumber Z i a) (a : ℤ)

def HasHodgeDecomposition : Prop :=
  FiniteDimensional ℂ (DeRham.cohomology Z i) ∧ (DeRham.cohomology Z i = ⨆ a, DeRham.piece Z i a) ∧
    betti Z i = ∑ a ∈ Finset.range (i + 1), hodgeNumber Z i a ∧ ∀ a ≤ i, hodgeNumber Z i (i - a) = hodgeNumber Z i a

end

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {n : ℕ} (e : X ⟶ Space k n) (i : ℕ)

def gamma (plus minus : AutomorphicRepresentationsGL.RP k → ℕ) (s : ℂ) : ℂ :=
  (∏ v : AutomorphicRepresentationsGL.RP k, Gammaℝ (s - i / 2) ^ plus v * Gammaℝ (s - i / 2 + 1) ^ minus v *
    ∏ a ∈ Finset.range (i + 1) with 2 * a < i, Gammaℂ (s - a) ^ hodgeNumber (cone e v.1.embedding) i a) *
    ∏ v : AutomorphicRepresentationsGL.CP k, ∏ a ∈ Finset.range (i + 1), Gammaℂ (s - (min a (i - a) : ℕ)) ^ hodgeNumber (cone e v.1.embedding) i a

structure HasHodgeNumbers {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop where
  rank (τ : k →+* ℂ) : r = betti (cone e τ) i
  weights (ε : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) (τ : k →+* ℂ) (h : Multiset ℤ) : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R ε h ↔ h = hodgeTypes (cone e τ) i
  serre (σ : PadicAlgCl ℓ ≃+* ℂ) : HasSerreLFunction σ R i ∧ ∀ D, IsSerreFactors σ R D i → (∀ τ, D.hodge τ = hodgeTypes (cone e τ) i) ∧
    (∀ v, D.plus v + D.minus v = if Even i then hodgeNumber (cone e v.1.embedding) i (i / 2) else 0) ∧ D.gamma i = gamma e i D.plus D.minus

def HodgeTate : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f →
    (∃ (n : ℕ) (e : X ⟶ Space k n), IsClosedImmersion e ∧ e ≫ Space.π k n = f) ∧
    ∀ (n : ℕ) (e : X ⟶ Space k n), IsClosedImmersion e → e ≫ Space.π k n = f → ∀ i : ℕ,
      (∀ τ, HasHodgeDecomposition (cone e τ) i) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        (∃ (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i R) ∧
        Nonempty (CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) ∧ Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧
        ∀ (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i R → HasHodgeNumbers e i R

def Result : Prop := LocalConstantsAreDeligne ∧ HodgeTate

end MainClauses.ArithmeticGeometry.Hodge
