import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame chg)
open CanonicalThetaHeight (CanonicalThetaHeightLE shift val)
open scoped Real

def F0 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 4 • y) → ∀ x, ρ x = x

def F1 : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (κ : Type) [Fintype κ] (x : κ → ℂ)
  (S : Finset (κ → ℂ)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S) →
  ∃ k' : IntermediateField ℚ ℂ, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * S.card ∧ ∀ i, x i ∈ k'

def thR {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (y : HomologyBasisIndex g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    Complex.exp (2 * Real.pi * Complex.I * (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2))

def un {g : ℕ} (Ω : Period g) (φ : E g → ℂ) (x : HomologyBasisIndex g → ℝ) : ℂ := φ (Ω x) * (Real.exp (-(π * ‖Ω x‖ ^ 2 / 2)) : ℝ)

structure Even {g : ℕ} (Ω : Period g) (χ : (HomologyBasisIndex g → ℤ) → ℂ) (φ : E g → ℂ) : Prop where
  sq (a) : χ a ^ 2 = 1
  ne : φ ≠ 0
  theta : Theta Ω 1 χ φ
  even (z) : φ (-z) = φ z

def EvenRiemannThetaFunction : Prop := ∀ (g : ℕ) (Ω : Period g), SiegelFamily.Std Ω → ∃ (τ : Matrix (Fin g) (Fin g) ℂ) (χ : _) (φ : _),
  τ.IsSymm ∧ (τ.map Complex.im).PosDef ∧ Even Ω χ φ ∧ un Ω φ = thR τ

def EndomorphismsOverFourTorsionField : Prop := All fun k F => ∀ χ φ σ, SiegelFamily.Std F.Ω → Even F.Ω χ φ → Fix k σ → Acts F σ 4 1 →
  ∀ (N : ℕ) u, 0 < N → Acts F σ N u → ∀ f ∈ ends F.Ω, ∀ i j, (N : ℤ) ∣ (u * f - f * u) i j

def LField : Prop := ∀ g : ℕ, ∃ c : ℕ, ∀ (n d : ℕ) (k : Fld) (F : Frame g n d) χ φ, FiniteDimensional ℚ k → Over k F → Even F.Ω χ φ →
  ∃ k' : Fld, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ Complex.I ∈ k' ∧
    (∀ σ, Fix k' σ → Acts F σ 4 1) ∧ ∀ a a' : HomologyBasisIndex g → Fin 2,
      (un F.Ω φ fun i => ((a i : ℕ) : ℝ) / 2) / (un F.Ω φ fun i => ((a' i : ℕ) : ℝ) / 2) ∈ k'

def LHouse : Prop := ∀ (g : ℕ) (Ω : Period g) χ φ (k : Fld), Principal Ω → FiniteDimensional ℚ k → Even Ω χ φ →
  (∀ a a' : HomologyBasisIndex g → Fin 2, (un Ω φ fun i => ((a i : ℕ) : ℝ) / 2) / (un Ω φ fun i => ((a' i : ℕ) : ℝ) / 2) ∈ k) →
  ∃ (s : ℂ) (η : ℝ), s ≠ 0 ∧ 0 ≤ η ∧ (∀ h, CanonicalThetaHeightLE Ω h → η ≤ Module.finrank ℚ k * h) ∧ ∀ a : HomologyBasisIndex g → Fin 2,
    let x := s * un Ω φ fun i => ((a i : ℕ) : ℝ) / 2
    x ∈ k ∧ IsIntegral ℤ x ∧ ∀ σ : Aut, ‖σ x‖ ≤ Real.exp η

def F3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (κ : Type) [Fintype κ] (y : κ → L), y ≠ 0 →
  ∃ s : L, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧ ∀ φ : L →+* ℂ, ‖φ (s * y i)‖ ≤ Real.exp (Height.logHeight y)

def GaloisSpanPeriodTheorem : Prop := ∀ g : ℕ, ∃ κ : ℕ, ∀ (n d : ℕ) (k : Fld) (F : Frame g n d) τ χ φ (s : ℂ) (η Y : ℝ), FiniteDimensional ℚ k → Over k F →
  SiegelFamily.Std F.Ω → τ.IsSymm → (τ.map Complex.im).PosDef → Even F.Ω χ φ → un F.Ω φ = thR τ → Complex.I ∈ k → (∀ σ, Fix k σ → Acts F σ 4 1) →
  s ≠ 0 → 0 ≤ η → (∀ a : HomologyBasisIndex g → Fin 2, let x := s * un F.Ω φ fun i => ((a i : ℕ) : ℝ) / 2
    x ∈ k ∧ IsIntegral ℤ x ∧ ∀ σ : Aut, ‖σ x‖ ≤ Real.exp η) → 0 ≤ Y → (∀ j, ‖lat F.Ω (Pi.single j 1)‖ ≤ Y) →
  ∃ c : HomologyBasisIndex g × HomologyBasisIndex g → Mx g ℤ, (∀ p i j, (|c p i j| : ℝ) ≤ (Module.finrank ℚ k + η + Y + 2) ^ κ) ∧
    Core (fun N => {u | ∃ σ : {σ // Fix k σ}, Acts F σ.1 N u}) c ∧ ends F.Ω = {f | ∀ p, Commute (c p) f}

def JTorus : Prop := LShort → LReduce → LatticeBasisChange → TorsionTateModuleGaloisAction → EvenRiemannThetaFunction → LField → LHouse → GaloisSpanPeriodTheorem → AdicTheoremsOfGaloisSpan → HTorus

end AbelianMotives.ClassicalResults₂.PeriodTheorem
