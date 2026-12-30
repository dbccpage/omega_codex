import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.HeightBound.EquationStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov UpperHalfPlaneSet₃ actF actV)
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def EffectiveRelationBound : Prop := ∀ m : ℕ, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  Model S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, PS f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def EffectiveThetaRelationBound : Prop := ∀ g M m : ℕ, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → M ^ (2 * g) ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 2 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : Idx g M m) t, Model S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → IsOfThetaNullType I X S t → IsOfThetaNullType I X ξ t
def EffectiveEquationsBound : Prop := ∀ n q : ℕ, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → n ≤ R₀ → q ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ HasPolyHouseBound T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ ScaleAuxiliaryFunction.deg T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : AxSchanuelOnArc.SeparableEquationSystem (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    PS J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = intPolynomialToComplex (hO J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : IntegralClosureRat T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      AxSchanuelOnArc.evP (Q.P k) (cw fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[K0 T] L) k, σ (b k) ≠ b k → ∃ x ∈ IntegralClosureRat T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * intPolyEval T J) ^ i
def EffectiveCoveringBound : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → SiegelEffective.LevelHypotheses g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 4 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, Dat I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    Cov I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = cw (fun i => val ev (T i)) ∧ t1 p.2 = τ ∧ t2 p.2 = τ' ∧ p.2.2 = S
def EffectiveRelationStatement : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → SiegelEffective.LevelHypotheses g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 5 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  Model (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → Cov I c₀ T ξ Y J 𝒮 Γ ρ → Ari c Y 𝒮
def EffectiveThetaSystemHouseBound : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : Gen g L), Model (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.Ok I c₀ l ξ →
  (∀ k, G.ζ k ∈ AZ T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ AZ T ∧ 2 ^ g * N * G.U' a ∈ AZ T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (K0 T) (Set.range x) ∧ ∀ i, HasPolyHouseBound T (x i) (X ^ c) (2 ^ X ^ c)
def EffectiveDegreeBound : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → SiegelEffective.LevelHypotheses g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : Gen g L), Model (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.Ok I c₀ l ξ →
  FiniteDimensional (K0 T) (G.K T ξ) ∧ Module.finrank (K0 T) (G.K T ξ) ≤ (X + l) ^ c

end SiegelZilberPink.SiegelHeightBound
