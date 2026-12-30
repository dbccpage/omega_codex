import Gln.ZilberPink.Siegel.Defs

set_option autoImplicit false
noncomputable section
namespace SiegelEffective
open SiegelZilberPink MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def powerTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ powerTower k x

def Form {κ : Type} (K : Set ℂ) (δ : ℕ) (P : MvPolynomial κ ℂ) : Prop :=
  (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, P.coeff m ∈ K

def CutBy (K : Set ℂ) (M δ : ℕ) (V : Set (Pt g)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (LevelCharacteristic g M) ℂ), (∀ P ∈ 𝒢, Form K δ P) ∧
    V = {τ ∈ siegel g | ∀ P ∈ 𝒢, eval (thetaNull₂ M τ) P = 0}

def DegSt (K : Set ℂ) (M w : ℕ) (ω : ℝ) (W : Set (Pt g)) : Prop :=
  ∀ c : Fin (w + 2) → LevelCharacteristic g M, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ Form K e P ∧
    ∀ τ ∈ W, eval (thetaNull₂ M τ ∘ c) P = 0

def IsFiniteOverPurelyTranscendental (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def HasComplexityLE (Γ : Subgroup (Sp g)) (ω : ℝ) (S : Set (Pt g)) : Prop :=
  ∃ (γ : Sp g) (𝔥 : Lie g), S = orb Γ (act γ.1 '' domain 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : Mat g ℤ, B = toQ Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}

def OptimalSubvarietiesBounded (Γ : Subgroup (Sp g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (Pt g)) : Prop :=
  {W | Optimal (forms Γ) Γ V W}.Finite ∧ ({W | Optimal (forms Γ) Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal (forms Γ) Γ V W → DegSt K M (dim (forms Γ) W) ω W ∧
      ∃ S, IsLeast {S | Special Γ S ∧ W ⊆ S} S ∧ HasComplexityLE Γ ω' S

def Bound (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) → ∀ V, Closed (forms Γ) V →
    (∃ δ D K, IsFiniteOverPurelyTranscendental D K ∧ CutBy K M δ V) ∧
    ∀ δ D e K, 0 < e → IsFiniteOverPurelyTranscendental D K → CutBy K M δ V →
      OptimalSubvarietiesBounded Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def Uniform : Prop := ∀ g, Lev fun M => ∃ C κ, Bound g M C κ

def lev (g : ℕ) : ℕ := (ack 5 (g + 99)).factorial
def kap (M : ℕ) : ℕ := ack 5 (M + 999)
def SiegelTowerBound (g M δ e : ℕ) : ℕ := powerTower (16 * g ^ 4 + 40) (δ + e + kap M)

def Effective : Prop := ∀ g M, 0 < M → lev g ∣ M → Bound g M (SiegelTowerBound g M) (kap M)

theorem Effective.uniform (h : Effective) : Uniform := fun g =>
  ⟨lev g, Nat.factorial_pos _, fun M h₀ h₁ => ⟨_, _, h g M h₀ h₁⟩⟩

end SiegelEffective
