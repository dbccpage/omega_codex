import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.HeightBound.Defs
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov)
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat)
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def LVn : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → SiegelEffective.LevelHypotheses g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 20 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : Idx g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  Dat I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → Adm' 𝔥 τ → IsProj 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  Small τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (Nb : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < Nb ∧ Nb ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → X ^ c < l →
    ∃ (G : Gen g L) (ev' : IntegralClosureRat T →+* ℂ) (O : ValuationSubring L), Dat I c₀ t τ τ' S X Z T ξ ev' N ∧
      G.Ok I c₀ l ξ ∧ G.SpecializesSystemTo c₀ l (val ev') τ τ' ∧ Sep T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[K0 T] L, O.valuation (σ (ξ I.z)) < 1 → ExistsLevelRelation (ξ I.ζ) G.U G.U' (pl O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[K0 T] L), B.card * K ≤ c * Module.finrank (K0 T) (G.K T ξ) ∧ Sat O B ∧
        ∀ σ : L ≃ₐ[K0 T] L, O.valuation (σ (ξ I.z)) < 1 →
          PP l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (pl O σ) t → res (G.K T ξ) σ ∈ B
def EffectiveSingleClassBound : Prop := ∀ g M m, IsGoodLevelWithMarking g M → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → SiegelEffective.LevelHypotheses g M R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 30 R₀ ∧
  ∀ (I : Idx g M m) (c₀ : LevelCharacteristic g M) (t : ThetaNullType g M) (τ τ' : Pt g)
  (k : Fld) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : MatrixTensorSquare₂ g ℤ) (v' : ℕ → MatrixTensorSquare₂ g ℤ) (𝒬 : Finset ℕ),
  IsThetaPointOfPair I c₀ τ τ' (fun i => y i) → IsOfThetaNullType I P y t → y I.z ≠ 0 → Adm' 𝔥 τ → IsProj 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → MM l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (un l c₀ τ) (un l c₀ τ') O t) →
  Small τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def EffectiveHeightStatement : Prop := ∀ g M, IsGoodLevelWithMarking g M → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → SiegelEffective.LevelHypotheses g M R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 34 R₀ ∧
  ∀ (τ : Pt g) (k : Fld) [NumberField k] (c₀ : LevelCharacteristic g M) (y : LevelCharacteristic g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = ratio M c₀ τ c) →
  Adm' 𝔥 τ → Den (𝔥 : Set (Mat g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ Ine O σ ∧ ∃ c, σ (y c) ≠ y c) →
  Small τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c

end SiegelZilberPink.SiegelHeightBound
