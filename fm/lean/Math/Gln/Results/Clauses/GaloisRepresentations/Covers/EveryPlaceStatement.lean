import Gln.Results.Clauses.AutomorphicForms.Eigenforms.ComparisonStatement
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.WeilDeligneStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupCovers.EmbeddingsStatement

set_option autoImplicit false

open NumberField Filter Matrix GaussianFoundations LanglandsGroupTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.CoverRepresentations.CoverEveryPlace
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)
open Lift (U)
open FiniteCoverTheory.Statement (HasEigenvalues)
open FormsOfAllRanks.Statement (Eigenform)
open FormsAsCovers.Statement (params)
open GeneralLinearForms.Langlands.Cover (Restricts Everywhere CoverGroupIdentification)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (D : Datum) (f : D.Z ≃ₜ* Z) {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K)
  (Λ : Labels N K) (y : D.Z)

def satake (A : Isob k) (v : RamanujanSelberg.Pl K) : Multiset ℂ := satI A (AutomorphicRepresentationsGL.plE σ v)
def IsFormOf {n : ℕ} (π : AutomorphicTensorProduct.CF k) (φ : Eigenform n K) : Prop := π.f.Unitary ∧ satake σ {π} =ᶠ[cofinite] params φ

variable {Λ} in
def IsDual {n : ℕ} (A : Isob k) (ρ : Λ.group →ₜ* U n) : Prop :=
  ∃ r : Param.Rep D k n, Param.IsParameter A r ∧ ∀ (z : Transfer.Grp D k) (u : Λ.group), u = f (y * z * y⁻¹) → (r z).val = (ρ u⁻¹).valᵀ

structure Composite (i : ∀ p : Nat.Primes, Qb →+* PadicAlgCl p) : Prop where
  group (z) : D.gal z ∈ Gal k ↔ f (y * z * y⁻¹) ∈ Λ.group
  sum (n) (ρ : Λ.group →ₜ* U n) : ∃! A : Isob k, IsDual D f y A ρ
  representation (A : Isob k) : AutomorphicTensorProduct.Unit A → ∃ ρ : Λ.group →ₜ* U (AutomorphicTensorProduct.rank A), ∀ ρ', IsDual D f y A ρ' ↔ ∃ a, ∀ u, ρ' u = a * ρ u * a⁻¹
  cuspidal (n) (A : Isob k) (ρ : Λ.group →ₜ* U n) : IsDual D f y A ρ → AutomorphicTensorProduct.rank A = n ∧
    (A.card = 1 ↔ 0 < n ∧ ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).val.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤)
  eigenvalues (n A) (ρ : Λ.group →ₜ* U n) : IsDual D f y A ρ ↔ AutomorphicTensorProduct.Unit A ∧ HasEigenvalues Λ ρ (satake σ A)
  restricts (n α) (ρ : Λ.group →ₜ* U n) : HasEigenvalues Λ ρ α → Restricts D f ρ i (((D.gal y : Qb →+* Qb).comp (inc k)).comp σ.symm.toRingHom) α
  form (n) (φ : Eigenform n K) (π) : 0 < n → IsFormOf σ π φ →
    (∃ ρ : Λ.group →ₜ* U n, IsDual D f y {π} ρ) ∧ ∀ m (ρ : Λ.group →ₜ* U m), HasEigenvalues Λ ρ (params φ) ↔ IsDual D f y {π} ρ

variable (K) in
def Forms : Prop := (∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* K)) ∧ (∀ n ≥ 1, Nonempty (Eigenform n K)) ∧ ∀ (k : Fld) [NumberField k] (σ : k ≃+* K),
  (∀ n ≥ 1, ∀ φ : Eigenform n K, ∃! π, IsFormOf σ π φ) ∧ ∀ π : AutomorphicTensorProduct.CF k, π.f.Unitary → ∃ φ : Eigenform π.rk K, IsFormOf σ π φ

def Result : Prop := CoverGroupIdentification ∧ WeilDeligneParameters ∧ (∀ (k : Fld) [NumberField k] n pos, Eigen.EveryRank k n pos) ∧ (∀ (K : Type) [Field K] [NumberField K], Forms K) ∧
  ∀ (L : Lin) [World L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z) (D : Datum) (f : D.Z ≃ₜ* Z), D.IsLanglands → Everywhere N D f →
    ∃ i : ∀ p : Nat.Primes, Qb →+* PadicAlgCl p, (∀ p (a : 𝓞 Qb), a ∈ D.P p ↔ ‖i p a‖ < 1) ∧
      ∀ (K : Type) [Field K] [NumberField K] (Λ : Labels N K) (k : Fld) [NumberField k] (σ : k ≃+* K), ∃ y, Composite D f σ Λ y i

end MainClauses.ArithmeticGeometry.CoverRepresentations.CoverEveryPlace
