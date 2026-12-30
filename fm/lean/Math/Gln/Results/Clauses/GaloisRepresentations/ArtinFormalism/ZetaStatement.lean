import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement

set_option autoImplicit false

open NumberField Complex ArtinSatoTate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Formal

def EntireZerosOnCriticalLine (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def ForAll (P : ∀ {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L] {n : ℕ}, (Gal(L/F) →* GL (Fin n) ℂ) → Prop) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L] (n : ℕ) (ρ : Gal(L/F) →* GL (Fin n) ℂ), Continuous ρ → P ρ

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L] {n : ℕ} (ρ : Gal(L/F) →* GL (Fin n) ℂ)
def FiniteImage : Prop := IsOpen (ρ.ker : Set Gal(L/F)) ∧ (Set.range ρ).Finite ∧ ∃ a, ∀ g, (a * ρ g * a⁻¹).val ∈ Matrix.unitaryGroup (Fin n) ℂ
def ArtinRiemann : Prop := ∃ f, EntireZerosOnCriticalLine f ∧ IsArtinLFunction ρ fun s => f s / (s - 1) ^ Module.finrank ℂ (rep ρ).invariants
def Formalism : Prop := (∀ (m : ℕ) (d : Fin m → ℕ) (τ : ∀ i, Gal(L/F) →* GL (Fin (d i)) ℂ) (Λ : Fin m → ℂ → ℂ), (∀ i, Continuous (τ i) ∧ IsArtinLFunction (τ i) (Λ i)) →
    (∀ g, (ρ g).val.trace = ∑ i, (τ i g).val.trace) → IsArtinLFunction ρ (∏ i, Λ i)) ∧
  ∀ (M : Type) [Field M] [Algebra F M] [Algebra L M] [IsScalarTower F L M] [IsGalois F M] Λ, IsArtinLFunction (ρ.comp (AlgEquiv.restrictNormalHom (K₁ := M) L)) Λ ↔ IsArtinLFunction ρ Λ
def IsComplete {m : ℕ} {d : Fin m → ℕ} (τ : ∀ i, Gal(L/F) →* GL (Fin (d i)) ℂ) : Prop := (∀ i, (rep (τ i)).IsIrreducible) ∧
  ∀ (n : ℕ) (ρ : Gal(L/F) →* GL (Fin n) ℂ), (rep ρ).IsIrreducible → ∃! i, Nonempty ((rep ρ).Equiv (rep (τ i)))
end

def Factorisation : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L],
  (∃ (m : ℕ) (d : Fin m → ℕ) (τ : ∀ i, Gal(L/F) →* GL (Fin (d i)) ℂ), IsComplete τ) ∧
  ∀ (m : ℕ) (d : Fin m → ℕ) (τ : ∀ i, Gal(L/F) →* GL (Fin (d i)) ℂ) (Λ : Fin m → ℂ → ℂ), IsComplete τ → (∀ i, IsArtinLFunction (τ i) (Λ i)) →
    ∀ s : ℂ, 1 < s.re → dedekindZeta L s = ∏ i, Λ i s ^ d i

def Dedekind : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  ∃ g, EntireZerosOnCriticalLine g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s

def ExtendedRiemann : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧ (∀ s, ξ (1 - s) = ξ s) ∧ (∀ s, ξ s = 0 → s.re = 1 / 2) ∧
  ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((discr K).natAbs : ℂ) ^ (s / 2) * Gammaℝ s ^ InfinitePlace.nrRealPlaces K * Gammaℂ s ^ InfinitePlace.nrComplexPlaces K * dedekindZeta K s

def GeneralisedRiemann : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
  (0 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s = 0 → s.re = 1 / 2) ∧ (χ.IsPrimitive → χ ≠ 1 → χ.completedLFunction s = 0 → s.re = 1 / 2)

def ArtinDedekindDirichletLFunctions : Prop := FrobeniusExistsAtEveryPlace ∧ TrivialArtinLIsZeta ∧ ArtinLIsDirichletL ∧ ForAll FiniteImage ∧ ForAll ArtinRiemann ∧ ForAll Formalism ∧ Factorisation ∧ Dedekind ∧ ExtendedRiemann ∧ GeneralisedRiemann

end MainClauses.ArithmeticGeometry.Formal
