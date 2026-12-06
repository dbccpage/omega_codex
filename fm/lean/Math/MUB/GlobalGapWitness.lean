import MUB.Model
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# MUB.GlobalGapWitness

Target global discrepancy interface `GlobalGapWitness (δ : ℚ)` over arbitrary ordered
quadruples of orthonormal bases in `ℂ⁶`, together with:
1. `no_four_mub_of_globalGapWitness`: any `GlobalGapWitness δ` (`δ > 0`) rules out
   `MUBN6Full.Attainable 4`.
2. `QuantitativeLandingTerms` (`ROUTE-QUANTITATIVE-LANDING`, `OPEN`) and its reduction
   `globalGapWitness_of_quantitativeLanding`, preserving ambient unitary invariance and
   original column/basis indices.
3. `PolynomialGapTerms` (`ROUTE-POLYNOMIAL-GAP`, `OPEN`) and its reduction
   `globalGapWitness_of_polynomialGap` via left multiplication by `(B 0)ᴴ`.

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`, zero `opaque`, and zero custom axioms.
-/

namespace MUB

open MUBN6Full

noncomputable section

/-- Global quantitative discrepancy witness at uniform rational tolerance `δ > 0`:
for every ordered quadruple `B : Fin 4 → CMatrix` of orthonormal `6 × 6` bases,
there exist original indices `r < s` and `i, j : Fin 6` whose squared overlap
differs from `1 / 6` by strictly more than `δ`. -/
def GlobalGapWitness (δ : ℚ) : Prop :=
  0 < δ ∧
    ∀ B : Fin 4 → CMatrix,
      (∀ a : Fin 4, (B a).conjTranspose * B a = 1) →
      ∃ r s : Fin 4, r < s ∧ ∃ i j : Coord,
        |Complex.normSq (((B r).conjTranspose * B s) i j) - (1 : ℝ) / 6| > (δ : ℝ)

/-- Any positive global gap witness excludes an exact 4-MUB family in `ℂ⁶`. -/
theorem no_four_mub_of_globalGapWitness {δ : ℚ} (h : GlobalGapWitness δ) :
    ¬ Attainable 4 := by
  rw [attainable_iff 4]
  rintro ⟨B, hU, hMU⟩
  obtain ⟨r, s, hrs, i, j, hgap⟩ := h.2 B hU
  have h16 : Complex.normSq (((B r).conjTranspose * B s) i j) = (1 : ℝ) / 6 :=
    hMU r s hrs.ne i j
  rw [h16, sub_self, abs_zero] at hgap
  have hpos : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr h.1
  linarith

/-- Open independent route `ROUTE-QUANTITATIVE-LANDING`:
given a certified region predicate `Region`, if every quadruple with all 216 discrepancies
`≤ δ` admits an ambient unitary `U` (`Uᴴ * U = 1`) landing some `r < s` into `Region`,
and any quadruple with a pair in `Region` cannot keep all 216 discrepancies `≤ δ`,
then `GlobalGapWitness δ` follows at original input indices. -/
structure QuantitativeLandingTerms (δ : ℚ) where
  hPos : 0 < δ
  Region : CMatrix → CMatrix → Prop
  landing :
    ∀ B : Fin 4 → CMatrix,
      (∀ a : Fin 4, (B a).conjTranspose * B a = 1) →
      (∀ r s : Fin 4, r < s → ∀ i j : Coord,
        |Complex.normSq (((B r).conjTranspose * B s) i j) - (1 : ℝ) / 6| ≤ (δ : ℝ)) →
      ∃ (U : CMatrix) (r s : Fin 4),
        U.conjTranspose * U = 1 ∧ r < s ∧ Region (U * B r) (U * B s)
  local_exclusion :
    ∀ B' : Fin 4 → CMatrix,
      (∀ a : Fin 4, (B' a).conjTranspose * B' a = 1) →
      (∃ r s : Fin 4, r < s ∧ Region (B' r) (B' s)) →
      (∀ r s : Fin 4, r < s → ∀ i j : Coord,
        |Complex.normSq (((B' r).conjTranspose * B' s) i j) - (1 : ℝ) / 6| ≤ (δ : ℝ)) →
      False

private lemma left_unitary_mul_gram {U A C : CMatrix} (hU : U.conjTranspose * U = 1) :
    (U * A).conjTranspose * (U * C) = A.conjTranspose * C := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose U C,
    hU, Matrix.one_mul]

/-- `ROUTE-QUANTITATIVE-LANDING` implies `GlobalGapWitness δ`. -/
theorem globalGapWitness_of_quantitativeLanding {δ : ℚ}
    (T : QuantitativeLandingTerms δ) : GlobalGapWitness δ := by
  refine ⟨T.hPos, fun B hB => ?_⟩
  by_contra hNo
  push Not at hNo
  have hBand : ∀ r s : Fin 4, r < s → ∀ i j : Coord,
      |Complex.normSq (((B r).conjTranspose * B s) i j) - (1 : ℝ) / 6| ≤ (δ : ℝ) :=
    fun r s hrs i j => hNo r s hrs i j
  obtain ⟨U, r, s, hU, hrs, hReg⟩ := T.landing B hB hBand
  let B' : Fin 4 → CMatrix := fun a => U * B a
  have hB' : ∀ a : Fin 4, (B' a).conjTranspose * B' a = 1 := by
    intro a
    dsimp [B']
    rw [left_unitary_mul_gram hU, hB a]
  have hBand' : ∀ r' s' : Fin 4, r' < s' → ∀ i j : Coord,
      |Complex.normSq (((B' r').conjTranspose * B' s') i j) - (1 : ℝ) / 6| ≤ (δ : ℝ) := by
    intro r' s' hrs' i j
    dsimp [B']
    rw [left_unitary_mul_gram hU]
    exact hBand r' s' hrs' i j
  exact T.local_exclusion B' hB' ⟨r, s, hrs, hReg⟩ hBand'

/-- Open independent route `ROUTE-POLYNOMIAL-GAP`:
infeasibility of the closed polynomial feasibility system with `U 0 = 1`, `U k` unitary,
and all 216 cross overlaps in `[1/6 - δ, 1/6 + δ]`. -/
structure PolynomialGapTerms (δ : ℚ) where
  hPos : 0 < δ
  infeasible :
    ¬ ∃ U : Fin 4 → CMatrix,
      U 0 = 1 ∧
      (∀ k : Fin 4, (U k).conjTranspose * U k = 1) ∧
      (∀ r s : Fin 4, r < s → ∀ i j : Coord,
        (1 : ℝ) / 6 - (δ : ℝ) ≤ Complex.normSq (((U r).conjTranspose * U s) i j) ∧
        Complex.normSq (((U r).conjTranspose * U s) i j) ≤ (1 : ℝ) / 6 + (δ : ℝ))

/-- `ROUTE-POLYNOMIAL-GAP` implies `GlobalGapWitness δ`. -/
theorem globalGapWitness_of_polynomialGap {δ : ℚ}
    (T : PolynomialGapTerms δ) : GlobalGapWitness δ := by
  refine ⟨T.hPos, fun B hB => ?_⟩
  by_contra hNo
  push Not at hNo
  have hB0_comm : B 0 * (B 0).conjTranspose = 1 :=
    mul_eq_one_comm.mp (hB 0)
  have hU0_left : ((B 0).conjTranspose).conjTranspose * (B 0).conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hB0_comm
  let U : Fin 4 → CMatrix := fun k => (B 0).conjTranspose * B k
  apply T.infeasible
  refine ⟨U, ?_, ?_, ?_⟩
  · dsimp [U]
    exact hB 0
  · intro k
    dsimp [U]
    rw [left_unitary_mul_gram hU0_left, hB k]
  · intro r s hrs i j
    dsimp [U]
    rw [left_unitary_mul_gram hU0_left]
    have hle : |Complex.normSq (((B r).conjTranspose * B s) i j) - (1 : ℝ) / 6| ≤ (δ : ℝ) :=
      hNo r s hrs i j
    have hab := abs_sub_le_iff.mp hle
    exact ⟨by linarith [hab.2], by linarith [hab.1]⟩

end

end MUB
