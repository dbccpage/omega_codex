import Gln.Results.Clauses.LFunctions.Growth.SelbergClassDefs
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Statement
import Gln.Results.Clauses.LFunctions.Varieties.Statement
import Gln.Results.Clauses.EllipticCurves.Modularity.Statement
import Gln.Results.Clauses.GaloisRepresentations.Artin.Statement
import Gln.Results.Clauses.Motives.Projectors.Defs
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry Filter Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Growth
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

section
variable {k : Fld} [NumberField k] (A B Y : Isob k)
def exponents : Set ℝ := {x | ∃ π₀ : CF k, π₀.f.Unitary ∧ normTwist x π₀ ∈ A}
def allPoles : Multiset ℂ := A.bind fun π => if h : ∃ z : ℂ, π = normPower k (-z) then {h.choose} else 0

structure IsContinuation (Ξ f : ℂ → ℂ) : Prop where
  product : ∀ s : ℂ, (∀ x ∈ exponents A, 1 - x < s.re) → inverseArchimedeanLFactor A s ≠ 0 ∧ HasProd (fun v => (localLFactorInv A v s)⁻¹) (f s / ((allPoles A).map (s - 1 - ·)).prod)
  gamma : ∀ s, Ξ s * inverseArchimedeanLFactor A s = f s * ((allPoles A).map (s - ·)).prod
  finite : Differentiable ℂ f ∧ OrderLeOne f ∧ RankinSelbergTheory.Poly f
  complete : Differentiable ℂ Ξ ∧ OrderLeOne Ξ ∧ BoundedInStrips Ξ ∧ (A ≠ 0 → ∀ N : ℕ, BoundedInStrips fun s => s ^ N * Ξ s)
  zeros : ∀ s, Ξ s = 0 → ∃ x ∈ exponents A, s.re = 1 / 2 - x

def IsProduct : Prop := (∀ v, finiteParameter (ptV k v) Y = tensorParameterFinite A B v) ∧ (∀ w, realParameter Y w = tensorParameterReal A B w) ∧ ∀ w, complexParameter Y w = tensorParameterComplex A B w
end

def Exponents : Prop := ∀ (k : Fld) [NumberField k], (∀ π : CF k, ∃ x, exponents {π} = {x}) ∧ ∀ A : Isob k, (exponents A).Finite ∧
  (∀ v, exponents A = {x | ∃ a ∈ finiteParameter (ptV k v) A, a.2 = x}) ∧ (AutomorphicTensorProduct.Unit A ↔ exponents A ⊆ {0}) ∧ exponents (dualI A) = -exponents A ∧
  (∀ z, (allPoles A).count z = A.count (normPower k (-z))) ∧ allPoles (dualI A) = (allPoles A).map Neg.neg

def AllSums : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k),
  (∃ Ξ f Ξ' f', IsContinuation A Ξ f ∧ IsContinuation (dualI A) Ξ' f' ∧ ∀ s, Ξ s = epsilon A s * Ξ' (1 - s)) ∧ (∀ᶠ v in cofinite, localEpsilonFactor A v = 1) ∧
  (∀ s, epsilon A s = (A.map fun π => epsilon {π} s).prod) ∧ ∃ (C : ℝ) (η : ℂ), IsConductor A C ∧ η ≠ 0 ∧ ∀ s, epsilon A s = η * (C : ℂ) ^ (1 / 2 - s)

def AllPairs : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), ∃ Y : Isob k, IsProduct A B Y ∧ IsProduct (dualI A) (dualI B) (dualI Y) ∧
  (∀ Y', (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = tensorParameterFinite A B v) → Y' = Y) ∧ AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B ∧ exponents Y = exponents A + exponents B ∧
  ∀ z, (allPoles Y).count z = (A ×ˢ B).countP fun p => normTwist z p.2 = contragredient p.1

abbrev Property : Type := ∀ (k : Fld) [NumberField k], (AutomorphicTensorProduct.Pl k → ℂ → ℂ) → Multiset ℝ → ℕ → Prop

structure IsModerate (k : Fld) [NumberField k] (L : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (T : Multiset ℝ) (n : ℕ) : Prop where
  riemann : ∃ μ C η Λ, Completes L μ T C η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2
  complete : ∀ μ C η Λ, Completes L μ T C η Λ → μ.card = n * Module.finrank ℚ k ∧ OrderLeOne Λ ∧ (0 < n → ∀ N : ℕ, BoundedInStrips fun s => s ^ N * Λ s)
  finite : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ OrderLeOne f ∧ RankinSelbergTheory.Poly f ∧ (∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → HasProd (fun v => (L v s)⁻¹) (f s / (T.map fun τ : ℝ => s - 1 - τ * I).prod)

section
variable (Q : Property) {k : Fld} [NumberField k]
def OfFactors (D : LocalFactors k) (w : ℤ) (m n : ℕ) : Prop := Q k (fun v z => D.linv v (z + w / 2)) (Multiset.replicate m 0) n
def OfGalois (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) : Prop :=
  ∃ m, IsTateMultiplicity (R.comp c.autCongr.symm.toMonoidHom) w m ∧ HasSerreLFunctionWithPoles σ R w m ∧ ∀ D, IsSerreFactors σ R D w → OfFactors Q D w m r
end

structure Families (Q : Property) (k : Fld) [NumberField k] : Prop where
  standard (A : Isob k) : AutomorphicTensorProduct.Unit A → Q k (localLFactorInv A) (poles A) (AutomorphicTensorProduct.rank A)
  rankinSelberg (A B : Isob k) : AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → ∃ T : Multiset ℝ, (∀ t, T.count t = (A ×ˢ B).countP fun p => RankinSelbergTheory.Du p.1.f p.2.f t) ∧
    Q k (fun v => ParameterLFactorInv (tensorParameterFinite A B v)) T (AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B)
  artin (n) (r : CharactersWithLocalConditions.Gal k →* LocalLanglandsTheory.Mat n) (h : IsArtin r) : Q k (fun v => (Artin.atPlace h v).InverseLFactor₂) (Multiset.replicate (Module.finrank ℂ (Artin.invariants r)) 0) n
  elliptic (W : WeierstrassCurve k) [W.IsElliptic] : ∃ A U D f, Elliptic.IsLFunction W A U D f ∧ OfFactors Q D 1 0 2
  variety (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d) : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → ∃ b P, Etale.IsWeilSystem d f b P ∧
    ∀ i, ∃ A U D m, Variety.IsLFunctionOfCohomology d f (P i) (b := b i) i A U D m ∧ OfFactors Q D i m (b i)
  pure (c) (ℓ : ℕ) [Fact ℓ.Prime] (σ r) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) :
    IsGeometric (R.comp (AlgEquiv.autCongr c).symm.toMonoidHom) → IsPure σ R w → OfGalois Q c σ R w
  subquotient (c) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d ℓ : ℕ) [Fact ℓ.Prime] (σ) (i : ℕ) (m : ℤ) (r n) (R R' : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ))
    (T : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R → ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m R R' → IsSubquotient T R' → OfGalois Q c σ T (i + 2 * m)
  projector (c) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d ℓ : ℕ) [Fact ℓ.Prime] (σ) (i : ℕ) (m : ℤ) (u : Projector.Operator f ℓ i) (n)
    (T : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → Projector.IsRealisation u m T → OfGalois Q c σ T (i + 2 * m)

def Result : Prop := Words ∧ Exponents ∧ AllSums ∧ AllPairs ∧ ∀ (k : Fld) [NumberField k], Families IsModerate k

end MainClauses.ArithmeticGeometry.Growth
