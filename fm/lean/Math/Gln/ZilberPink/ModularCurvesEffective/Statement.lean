import Mathlib
import Gln.ZilberPink.ModularCurves.Statement
import Gln.ZilberPink.ModularCurves.Defs
import Gln.ZilberPink.ModularCurves.GeneralField.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

open UpperHalfPlane ZilberPinkModularCurves

noncomputable section

def exponentialTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ exponentialTower k x

def kap (B : ℕ) : ℕ := 10 ^ 58 * (B + 4)

def Bd (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ :=
  (exponentialTower 40 (n + δ + B + e + 2 ^ 16) : ℝ) * (2 * A * D) ^ ((1 : ℝ) / e)

def LevelDiscriminantComplexityBound (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ := (2 * A * D * Bd n δ B e A D) ^ kap B

def DegLe {n : ℕ} (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ i k : Fin n, i ≠ k → ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ δ ∧
    MvPolynomial.rename ![i, k] G ∈ p

def DefOver {n : ℕ} (K : Set ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = Ideal.span {F | F ∈ p ∧ ∀ m, F.coeff m ∈ K}

def IsCMValueDiscriminantLe (X : ℝ) (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
    x = modularJ τ ∧ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ X

def Small {n r : ℕ} {t : Fin r → ℂ} (K₀ : IntermediateField (ZilberPinkModularCurves.C.RationalAdjoinTuple t) ℂ) (Y X : ℝ)
    (x : Fin n → ℂ) : Prop :=
  FiniteDimensional K₀ (IntermediateField.adjoin K₀ (Set.range x)) ∧
    (Module.finrank K₀ (IntermediateField.adjoin K₀ (Set.range x)) : ℝ) ≤ Y ∧
      (∀ i, IsCMValue (x i) → IsCMValueDiscriminantLe X (x i)) ∧
        ∀ (i k : Fin n) (N : ℕ), ¬ IsCMValue (x i) → ModRel N (x i) (x k) → (N : ℝ) ≤ X

def DoublySpecialPointCount : Prop :=
  ∀ (n δ h : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ h → p.IsPrime →
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) ≤ 1 → DegLe δ p →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → NotSpecialOn {i, k, i', k'} p →
        ∀ X : ℝ, 1 ≤ X → (CountSet p i k i' k' X).Finite ∧
          ((CountSet p i k i' k' X).ncard : ℝ) ≤
            (exponentialTower 36 (n + δ + h + 2 ^ 16) : ℝ) * X ^ ((1 : ℝ) / h)

def AtypicalPoints {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ ComplexZeroSet p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ IsSpecialPair x i k ∧ IsSpecialPair x i' k'}

def ZPn : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (ZilberPinkModularCurves.C.RationalAdjoinTuple t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K₀ → Module.finrank (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → DegLe δ p →
      DefOver (K₀ : Set ℂ) p → NotSpecial p →
        (AtypicalPoints p).Finite ∧ ((AtypicalPoints p).ncard : ℝ) ≤ Bd n δ B e A D ∧
          ∀ x ∈ AtypicalPoints p, Small K₀ (Bd n δ B e A D) (LevelDiscriminantComplexityBound n δ B e A D) x

def EffectiveAndreOortCurvesOfAbc : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (ZilberPinkModularCurves.C.RationalAdjoinTuple t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K₀ → Module.finrank (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → DegLe δ p →
      DefOver (K₀ : Set ℂ) p → ∀ i k : Fin n, i ≠ k →
      (∃ x ∈ ComplexZeroSet p, ∃ y ∈ ComplexZeroSet p, x i ≠ y i) → (∃ x ∈ ComplexZeroSet p, ∃ y ∈ ComplexZeroSet p, x k ≠ y k) →
      (∀ N : ℕ, ∃ x ∈ ComplexZeroSet p, ¬ ModRel N (x i) (x k)) →
        {x | x ∈ ComplexZeroSet p ∧ IsCMValue (x i) ∧ IsCMValue (x k)}.Finite ∧
          (({x | x ∈ ComplexZeroSet p ∧ IsCMValue (x i) ∧ IsCMValue (x k)}.ncard : ℕ) : ℝ) ≤ Bd n δ B e A D ∧
            ∀ x ∈ ComplexZeroSet p, IsCMValue (x i) → IsCMValue (x k) →
              Small K₀ (Bd n δ B e A D) (LevelDiscriminantComplexityBound n δ B e A D) x

theorem tw_zero (x : ℕ) : exponentialTower 0 x = x := rfl
theorem tw_succ (k x : ℕ) : exponentialTower (k + 1) x = 2 ^ exponentialTower k x := rfl
theorem tw_two_three : exponentialTower 2 3 = 256 := by decide
theorem IsCMValueDiscriminantLe.isCM {X : ℝ} {x : ℂ} (h : IsCMValueDiscriminantLe X x) : IsCMValue x := by
  obtain ⟨τ, a, b, c, h1, h2, h3, -⟩ := h
  exact ⟨τ, a, b, c, h1, h2, h3⟩
theorem defOver_univ {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : DefOver Set.univ p := by
  unfold DefOver
  have : {F | F ∈ p ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} = (p : Set _) := by
    ext F; simp
  rw [this, Ideal.span_eq]

end

end ModularCurvesEffective
