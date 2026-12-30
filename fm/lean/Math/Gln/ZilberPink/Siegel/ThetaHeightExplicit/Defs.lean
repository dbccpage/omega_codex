import Gln.ZilberPink.Siegel.ThetaHeightComparison.Defs
import Gln.ZilberPink.Siegel.HeightBound.Defs

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.N
open Matrix Complex

def IsJacobiReduced {g : ℕ} (τ : Pt g) : Prop := τ ∈ siegel g ∧ (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

def red (g : ℕ) : ℕ := 2 * ((g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1))

def SiegelReductionExplicit : Prop := ∀ g, (∀ τ ∈ siegel g, ∃ γ : Sp g, IsJacobiReduced (act γ.1 τ)) ∧ ∀ τ : Pt g, IsJacobiReduced τ → Reduced (1 / red g) τ

def levC (g n : ℕ) : ℕ := 4 * n ^ 2 * (6 * n ^ 2) ^ g + 2
def levF (g n : ℕ) : ℕ := 4 * g * n ^ 2 + 4 * (g ^ 2 + 2) * ((2 * g + 3) * (8 * n ^ 4) * (2 * n ^ 2 * (6 * n ^ 2) ^ g)) + 2
def thetaImageLevel (g : ℕ) : ℕ := 2 * levF g (red g) * (2 * levC g (red g))
def halfNormalEmbeddingLevel (g : ℕ) : ℕ := 2 * (4 * g + 3) * red g ^ 2 + 1
def thetaSeparationDegree (g : ℕ) : ℕ := ((2 * halfNormalEmbeddingLevel g) ^ (2 * g) + 1) * ((g + 1) * ((g + 1) * (2 * halfNormalEmbeddingLevel g) ^ 2) ^ g) + 16
def thetaSeparationLevel (g : ℕ) : ℕ := 2 * halfNormalEmbeddingLevel g * (thetaSeparationDegree g).factorial
def thetaBaseLevel (g n : ℕ) : ℕ := thetaImageLevel g * thetaSeparationLevel g * levC g n
def dec (g n : ℕ) : ℕ := (6 * n ^ 2) ^ (g * 4 ^ g) + 32 * n

def Decay (g M n : ℕ) : Prop := ∀ τ : Pt g, Reduced (1 / n) τ → (∃ i, 1 / (dec g n : ℝ) ≤ ‖thetaNull₂ M τ i‖) ∧
  (∀ i, ‖thetaNull₂ M τ i‖ ≤ dec g n) ∧
  ∀ T ∈ QuarterTransversals g M, ‖∏ i ∈ T, thetaNull₂ M τ i‖ ≤ dec g n * Real.exp (-(1 / (dec g n : ℝ) * ∑ i, (τ i i).im))

def ThetaBaseExplicitLevel : Prop := ∀ g n M, 0 < n → 0 < M → thetaBaseLevel g n ∣ M → 4 ∣ M ∧ Base g M (1 / n) (QuarterTransversals g M) ∧ Decay g M n

def ThetaConjugationExplicitLevel : Prop := ∀ g L, 0 < L → thetaImageLevel g ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ siegel g, ∃ τ' ∈ siegel g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : SymplecticIndex g → ℤ, σ (th τ fun i => (y i : ℚ) / L) =
      κ * th τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : Mat g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

def ThetaHeightBoundWith (lev : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop := ∀ g, 0 < lev g ∧ ∀ M, 0 < M → lev g ∣ M →
  ∀ (τ : Pt g) (k : MumfordTateComplexityBound.Fld) [NumberField k] (c₀ : LevelCharacteristic g M) (y : LevelCharacteristic g M → k),
    MumfordTateComplexityBound.ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = ratio M c₀ τ c) →
    Height.logHeight y ≤ A g M * (Module.finrank ℚ k : ℝ) ^ B g * (1 + Real.log |(NumberField.discr k : ℝ)|)

def ThetaNullRelationWith (lev : ℕ → ℕ) (rel : ℕ → ℕ → ℕ) : Prop := ∀ g, 0 < lev g ∧ ∀ M, 0 < M → lev g ∣ M →
  (∀ f : Option (Option (AxSchanuelOnArc.UpperTriangleIndex g)) → LevelCharacteristic g M, ∃ R : MvPolynomial (Option (Option (AxSchanuelOnArc.UpperTriangleIndex g))) ℤ, R ≠ 0 ∧
    ScaleAuxiliaryFunction.PS R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ siegel g, MvPolynomial.aeval (fun o => s * thetaNull₂ M τ (f o)) R = 0) ∧
  ∀ (E : Fin g → LevelCharacteristic g M) (f : Option (AxSchanuelOnArc.UpperTriangleIndex g) → LevelCharacteristic g M), ∃ R : MvPolynomial (Option (Option (AxSchanuelOnArc.UpperTriangleIndex g))) ℤ, R ≠ 0 ∧
    ScaleAuxiliaryFunction.PS R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ siegel g, MvPolynomial.aeval (fun o : Option (Option (AxSchanuelOnArc.UpperTriangleIndex g)) =>
      o.elim (s ^ (g + 2) * (Matrix.of fun i j => AxSchanuelOnArc.thetaFirstMoment τ (fun a => ((E i a : ℕ) : ℂ) / M) j).det)
        fun i => s * thetaNull₂ M τ (f i)) R = 0

theorem red_pos (g : ℕ) : 0 < red g := by unfold red; positivity

theorem thetaImageLevel_pos (g : ℕ) : 0 < thetaImageLevel g := by unfold thetaImageLevel levF levC; positivity

theorem thetaBaseLevel_pos (g n : ℕ) : 0 < thetaBaseLevel g n := by
  have := thetaImageLevel_pos g
  unfold thetaBaseLevel thetaSeparationLevel halfNormalEmbeddingLevel levC; positivity

end SiegelZilberPink.N
