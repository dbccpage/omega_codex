import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.NefLines
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.FineSets

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter
open Bundles (fine IsUnitFn)
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H κ : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasurableSpace H] [MulAction Γ H]

structure IsTimes (f : σ → H → P → Cl) : Prop where
  isFn (i g) : IsFn ⊥ (f i g)
  bdd (R g) : ∃ t, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i g z‖₊ ≤ size t i
  step (R t) : ∀ᶠ Z in fine H, ∀ g ∈ Z, ∀ g' ∈ Z, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i g z - f i g' z‖₊ ≤ size t i

structure IsSect (ν μ : Line P Γ H) (w : ℝ) (f : σ → H → P → Cl) : Prop extends IsTimes f where
  le (R g) : ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i g z‖₊ * ν.ω g z ^ expo w i ≤ μ.ω g z ^ expo w i
  smul (γ : Γ) (g) : IsNull fun i z => ν.factor γ z ^ expo w i * f i g z - μ.factor γ z ^ expo w i * f i (γ⁻¹ • g) (γ⁻¹ • z)

structure IsPower (ν μ : Line P Γ H) (w : ℝ) (f : σ → H → P → Cl) : Prop extends IsSect ν μ w f where
  power (R g) : ∃ n > 0, ∃ c < 1, ∃ p : P → Cl, IsFn ⊥ p ∧ ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R,
    ‖f i g z - p z ^ (expo w i / n)‖₊ * ν.ω g z ^ expo w i ≤ c * μ.ω g z ^ expo w i

def units (ν μ : Line P Γ H) (w : ℝ) (f : σ → H → P → Cl) : Set (H × P) :=
  {x | ∀ᶠ i in σ.𝒰, ‖f i x.1 x.2‖₊ * ν.ω x.1 x.2 ^ expo w i = μ.ω x.1 x.2 ^ expo w i}

structure IsNet (μ : Line P Γ H) (w : ℝ) (q : κ → σ → H → P → Cl) : Prop where
  power (c) : IsPower 0 μ w (q c)
  cover (x) : ∃ c, x ∈ units 0 μ w (q c)

namespace Line

variable (ν μ : Line P Γ H)

variable (σ) in
def Unit (A : Set (H × P)) : Prop := ∀ w > 0, ∃ f : σ → H → P → Cl, IsPower ν μ w f ∧ A ⊆ units ν μ w f

@[simps] def cocycle (w : ℝ) : Cocycle σ P Γ where
  toFun γ i z := μ.factor γ z ^ expo w i
  isFn γ _ := (μ.unit γ).1.pow _
  isMult γ := (μ.unit γ).1.isMult_pow (.expo w)
  one := by simp
  mul := by simp [μ.factor_mul, mul_pow]

def weight (w : ℝ) (i : σ) (g : H) (z : P) : ℝ≥0 := μ.ω g z ^ expo w i

variable [LeafAction P Γ] (p : Polarisation P Γ)

variable (H) in
@[simps] def polar : Line P Γ H where
  factor := p.factor
  ω _ := p.ω
  unit γ := ⟨p.isFn γ, by
    convert (p.isFn γ⁻¹).comp (LeafAction.isFn γ⁻¹) using 2 with z
    exact inv_eq_of_mul_eq_one_right (by rw [← p.mul, mul_inv_cancel, p.one]), by simp⟩
  factor_mul := p.mul
  keeps γ _ := p.keeps γ
  step _ := .const _
  nef _ := (p.ample.nef _).semiample

def Wide : Prop := ∃ n > 0, ∃ ν, (n : ℕ) • μ = ν + polar H p

end Line

end SteinbergRankThree.Picard
