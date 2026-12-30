import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement
import Gln.Results.Clauses.GaloisRepresentations.Artin.Statement
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement

set_option autoImplicit false

open NumberField Filter Matrix
open Matrix.GeneralLinearGroup (det)

noncomputable section
namespace MainClauses.ArithmeticGeometry.Formal
open AutomorphicRepresentationsGL LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI satI)

abbrev Rep (k : Fld) (n : ℕ) : Type := Gal(AlgebraicClosure k/k) →* GL (Fin n) ℂ

section
variable {k : Fld} [NumberField k] {n : ℕ} (ρ : Rep k n) (A : Isob k)
def transport (i : Qb ≃ₐ[k] AlgebraicClosure k) : Gal k →* Gal(AlgebraicClosure k/k) := i.autCongr.toMonoidHom.comp k.fixingSubgroupEquiv.toMonoidHom
def IsForm (r : Gal k →* LocalLanglandsTheory.Mat n) : Prop := ∃ i a, ∀ g, r g = (a * ρ (transport i g) * a⁻¹).val
def Corresponds : Prop := ∃ (r : _) (h : IsArtin r), IsForm ρ r ∧ Artin.Corresponds h A
def IsCentral (ω : Hecke k) : Prop := ∃ c : CF k → Hecke k, (∀ π ∈ A, π.f.IsCC (c π)) ∧ ω.χ = (A.map fun π => (c π).χ).prod
def adicRepOfComplex {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) : FunctorialOperations.Rep k ℓ n := (GeneralLinearGroup.map σ.symm.toRingHom).comp ρ

structure Pair : Prop where
  type : AutomorphicTensorProduct.Unit A ∧ Artin.IsArtinType A ∧ AutomorphicTensorProduct.rank A = n
  cuspidal : A.card = 1 ↔ IsIrreducible ρ
  forms (r) (h : IsArtin r) : IsForm ρ r ↔ Artin.Corresponds h A
  classes (ρ' : Rep k n) : Corresponds ρ' A ↔ ∃ a, ∀ g, ρ' g = a * ρ g * a⁻¹
  weak (B) : B = A ↔ ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure k) v, satI B v = (ρ Φ.σ⁻¹).val.charpoly.roots
  euler (v) (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure k) v) (s) : localLFactorInv A v s = Φ.euler (dual ρ) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))

structure Operations : Prop where
  sum (m) (τ : Rep k m) (B) : Corresponds τ B → ∃ t : Rep k (n + m), (∀ g, (t g).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (ρ g).val 0 0 (τ g).val)) ∧ Corresponds t (A + B)
  tensor (m) (τ : Rep k m) (B) : Corresponds τ B → ∃ t, IsTensor ρ τ t ∧ Continuous t ∧ ∀ Y, Corresponds t Y ↔ FunctorialOperations.IsProduct A B Y
  dual : Corresponds (dual ρ) (dualI A)
  lift (m) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) : FunctorialOperations.IsAlgebraic r → Continuous (r.comp ρ) ∧ ∀ Y, Corresponds (r.comp ρ) Y ↔ FunctorialOperations.IsLift r A Y
  conjugate (γ : ℂ ≃+* ℂ) : ∃ B, Corresponds ((GeneralLinearGroup.map γ.toRingHom).comp ρ) B ∧ ∀ v, (AutomorphicTensorProduct.SphI B v ↔ AutomorphicTensorProduct.SphI A v) ∧ (AutomorphicTensorProduct.SphI A v → satI B v = (satI A v).map γ)

def Restriction : Prop := ∀ (K : Fld) [NumberField K] (h : k ≤ K), (∃ res, IsRestriction h res) ∧ ∀ res, IsRestriction h res →
  Continuous (ρ.comp res) ∧ ∀ B, Corresponds (ρ.comp res) B ↔ Transfer.IsBaseChange h A B

def Induction : Prop := ∀ (F : Fld) [NumberField F] (h : F ≤ k), (∃ res, IsRestriction h res) ∧ ∀ res, IsRestriction h res →
  (∃ (m : ℕ) (τ : Rep F m), IsInduced res ρ τ) ∧ ∀ (m : ℕ) (τ : Rep F m), IsInduced res ρ τ → Continuous τ ∧
    (∀ B, Corresponds τ B ↔ Transfer.IsInduction h A B) ∧ ∀ Λ, ArtinSatoTate.IsArtinLFunction τ Λ ↔ ArtinSatoTate.IsArtinLFunction ρ Λ

def Determinant : Prop := ∃ ω : Hecke k, (∀ η, IsCentral A η ↔ η = ω) ∧ (∀ i, IsArt ((det.comp ρ).comp (transport i)) ω) ∧ IsOfFinOrder ω.χ ∧ (n = 1 → A = isobaricOfHecke ω) ∧
  ∀ (m : ℕ) (τ : Rep k m) B, Corresponds τ B → ∃ t : Rep k m, (∀ g, (t g).val = (ρ g).val.det • (τ g).val) ∧ Corresponds t (twI ω B)
end

def ForPairs (C : ∀ {k : Fld} [NumberField k] {n : ℕ}, Rep k n → Isob k → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] (n : ℕ) (ρ : Rep k n) A, Corresponds ρ A → C ρ A

def Existence : Prop := ∀ (k : Fld) [NumberField k], Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧ (∀ (n : ℕ) (ρ : Rep k n), Continuous ρ ↔ ∃! A, Corresponds ρ A) ∧
  (∀ A : Isob k, AutomorphicTensorProduct.Unit A ∧ Artin.IsArtinType A ↔ ∃ ρ : Rep k (AutomorphicTensorProduct.rank A), Corresponds ρ A) ∧ ∀ η : Hecke k, IsOfFinOrder η.χ ↔ ∃ χ : Rep k 1, Corresponds χ (isobaricOfHecke η)

def ArtinAdicComplexComparison : Prop := ∀ (k : Fld) [NumberField k] (i : Qb ≃ₐ[k] AlgebraicClosure k) (ℓ n : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (A : Isob k),
  (∀ ρ : Rep k n, Continuous ρ → (Corresponds ρ A ↔ FunctorialOperations.Corresponds i σ (adicRepOfComplex ρ σ) A)) ∧ ∀ τ : FunctorialOperations.Rep k ℓ n, FunctorialOperations.Corresponds i σ τ A →
    [AutomorphicTensorProduct.Unit A ∧ Artin.IsArtinType A, ∃ ρ, τ = adicRepOfComplex ρ σ ∧ Corresponds ρ A, (Set.range τ).Finite, ∀ e, FunctorialOperations.Weights i τ e (Multiset.replicate n 0)].TFAE

def Result : Prop := Words ∧ FunctorialOperations.Existence ∧ FunctorialOperations.Examples ∧ Transfer.Embeddings ∧ ArtinSatoTate.FrobeniusExistsAtEveryPlace ∧ Existence ∧ ForPairs Pair ∧ ForPairs Operations ∧
  ForPairs Restriction ∧ ForPairs Induction ∧ ForPairs Determinant ∧ ArtinAdicComplexComparison ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ)

end MainClauses.ArithmeticGeometry.Formal
