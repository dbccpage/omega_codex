import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Defs
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements

noncomputable section

open NumberField MeasureTheory
open UnitaryLift (OddUnitaryBorelRadical LocalOddUnitary SemilocalCompletion mat whittakerArgument evO)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n r : ℕ} {v : UnitaryLift.V E} {κ : ℝ} {ψ : UnitaryLift.UnramifiedTraceCharacter E}

def IsOver (M : ℕ) (v : UnitaryLift.V E) : Prop := Divides (UnitaryLift.chosenPlaceAbove₂ v).1 M

structure InLevelAt (q₁ q : ℕ) (k : LocalOddUnitary r v) : Prop where
  integral : k ∈ UnitaryLift.OddUnitaryIntegralPoints r v
  row : ∀ w j, ‖evO w (mat k (.inr ()) (.inl j))‖ ≤ ‖(q : AdelicSymplecticBasics.Fv E w.1)‖
  column : ∀ w i, ‖evO w (mat k (.inl i) (.inr ()))‖ ≤ ‖(q : AdelicSymplecticBasics.Fv E w.1)‖
  middle : ∀ w, ‖evO w (mat k (.inr ()) (.inr ())) - 1‖ ≤ ‖(q₁ : AdelicSymplecticBasics.Fv E w.1)‖

structure IsCuspidalTest (χ : UnitaryLift.Psi v) (f : LocalOddUnitary r v → ℂ) : Prop where
  smooth : SymplecticTransfer.FSmooth f
  whittaker : ∀ x ∈ OddUnitaryBorelRadical r (SemilocalCompletion v), ∀ g, f (x * g) = UnitaryLift.semilocalAddChar₂ χ (whittakerArgument x) * f g
  support : ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical r (SemilocalCompletion v), x⁻¹ * g ∈ C
  cuspidal : ∃ m₀ : LocalOddUnitary r v → ℂ, IsLocallyConstant m₀ ∧ HasCompactSupport m₀ ∧
    (∀ g, ∫ x, m₀ x * f (g * x) ∂SymplecticTransfer.haarAny (LocalOddUnitary r v) = f g) ∧ ∀ j, 1 ≤ j → j ≤ r →
      ∀ ν : Measure (UnitaryLift.UQ r j (SemilocalCompletion v)), ν.IsHaarMeasure → ∀ x y, ∫ u, m₀ (x * u.1 * y) ∂ν = 0

def profile (M : ℕ) (w : UnitaryLift.AdelicOddUnitary E r → ℂ) (f : ∀ v : UnitaryLift.V E, LocalOddUnitary r v → ℂ) (g : UnitaryLift.AdelicOddUnitary E r) : ℂ :=
  w g * ∏ᶠ v, if IsOver M v then f v (UnitaryLift.pV v g) else 1

structure HasType (m : UnitaryLift.BorelRadicalQuotientMeasure E r) (σ₀ : UnitaryLift.Sigma0 ψ r κ) (M q₁ q : ℕ) (σ : UnitaryLift.Rep E r) (𝒲 : UnitaryLift.WMs E r) : Prop where
  cusp : UnitaryLift.IsCusp m σ
  generic : UnitaryLift.Generic ψ m σ
  components : UnitaryLift.IsComp ψ m σ 𝒲
  contains : ∀ x, UnitaryLift.Contains m σ (σ₀.re x) (UnitaryLift.archimedeanInclusion₂ x)
  level : ∀ v, ¬IsOver M v → ∃ W ∈ 𝒲 v, W ≠ 0 ∧ ∀ k, InLevelAt q₁ q k → SymplecticTransfer.rt k W = W

structure HasParameters (N : ℕ) (𝒲 : UnitaryLift.WMs E r) (t : Place E → Fin (2 * r + 1) → ℂ) : Prop where
  formula : ∀ v, ¬IsOver N v → ∃ W ∈ 𝒲 v, UnitaryLift.IsNormalizedSphericalOddUnitary W ∧ UnitaryLift.UnitaryCasselmanShalikaFormula (fun w => t w.1) W
  norm_sq_lt : ∀ w, ¬Divides w N → ∀ i, ‖t w i‖ ^ 2 < RamanujanSelberg.q w

def FormsBound (a : Place E → Fin n → ℂ) (m : UnitaryLift.BorelRadicalQuotientMeasure E r) (σ₀ : UnitaryLift.Sigma0 ψ r κ) (f : ∀ v : UnitaryLift.V E, LocalOddUnitary r v → ℂ)
    (M p c₁ ν : ℕ) : Prop :=
  ∃ Γ : ℂ → ℂ, DifferentiableOn ℂ Γ {s | 1 < s.re} ∧ Γ 2 ≠ 0 ∧ ∀ A : ℕ, 2 ≤ A → ∃ C : ℝ,
    (∀ s : ℂ, 2 ≤ s.re → s.re ≤ A → ‖Γ s‖ ≤ C * Real.exp (s.im ^ 2 / 2)) ∧
    ∀ c ≥ c₁, ∀ σ 𝒲, HasType m σ₀ M (p ^ c₁) (p ^ c) σ 𝒲 → (∀ v, IsOver M v → ∃ W ∈ 𝒲 v, UnitaryLift.OddUnitaryWhittakerIntegral W (f v) ≠ 0) →
      ∃ t, HasParameters (M * p) 𝒲 t ∧ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, 2 ≤ s.re → F s = Γ s * ∏' w, (∏ i, (1 - tensor (off (M * p) a) t w i * (RamanujanSelberg.q w : ℂ) ^ (-s)))⁻¹) ∧
        ∀ s : ℂ, |s.re| ≤ A → ‖F s‖ ≤ C * p ^ (ν * c * A) * Real.exp (s.im ^ 2 / 2)

end FontaineMazurTheory.Automorphy.Twists
