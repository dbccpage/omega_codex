import Gln.ZilberPink.SiegelEffective.Statement

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.Y
open SiegelZilberPink MvPolynomial
variable {g : ℕ} (Γ : Subgroup (Sp g)) (K : IntermediateField ℚ ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (Pt g))

def AndreOort : Prop := ∃ 𝒬 : Finset (Set (Pt g)), (𝒬.card : ℝ) ≤ ω ∧
  (∀ Q ∈ 𝒬, Special Γ Q ∧ Q ⊆ V ∧ DegSt K M (dim (forms Γ) Q) ω Q ∧ HasComplexityLE Γ ω' Q) ∧
    ∀ S, Special Γ S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q

def PinkConjectureForm : Prop := Subvariety (forms Γ) V → ∀ S, IsLeast {S | Special Γ S ∧ V ⊆ S} S →
  ∃ (k : ℕ) (P : MvPolynomial (LevelCharacteristic g M) ℂ), (k : ℝ) ≤ ω ^ 2 ∧ Form K k P ∧ (∃ τ ∈ V, eval (thetaNull₂ M τ) P ≠ 0) ∧
    ∀ T, Special Γ T → T ⊆ S → dim (forms Γ) V + dim (forms Γ) T < dim (forms Γ) S → ∀ τ ∈ V ∩ T, eval (thetaNull₂ M τ) P = 0

def CurveForm : Prop := Subvariety (forms Γ) V → dim (forms Γ) V = 1 → ∀ S, IsLeast {S | Special Γ S ∧ V ⊆ S} S →
  ∃ F : Finset (Pt g), (F.card : ℝ) ≤ ω ∧ ↑F ⊆ V ∧ ∀ T, Special Γ T → T ⊆ S → dim (forms Γ) T + 2 ≤ dim (forms Γ) S →
    ∀ τ ∈ V ∩ T, (∃ τ₀ ∈ F, ∃ γ ∈ Γ, τ = act γ.1 τ₀) ∧ DegLe K.toSubfield M (⌊ω⌋₊ ^ M ^ (2 * g)) τ ∧
      ∃ T₀, IsLeast {T₀ | Special Γ T₀ ∧ τ ∈ T₀} T₀ ∧ HasComplexityLE Γ ω' T₀

def Forms (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) → ∀ V, Closed (forms Γ) V →
    ∀ δ D e K, 0 < e → IsFiniteOverPurelyTranscendental D K → CutBy K M δ V → ∀ ω ω' : ℝ, ω = C δ e * (D : ℝ) ^ (1 / (e : ℝ)) → ω' = (C δ 1 * D : ℝ) ^ κ →
      AndreOort Γ K M ω ω' V ∧ PinkConjectureForm Γ K M ω V ∧ CurveForm Γ K M ω ω' V

def Uniform : Prop := ∀ g, Lev fun M => ∃ C κ, Forms g M C κ
def Effective : Prop := ∀ g M, 0 < M → lev g ∣ M → Forms g M (SiegelTowerBound g M) (kap M)

def Galois : Prop := ∀ g M, 0 < M → lev g ∣ M → ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) →
  ∀ d : ℕ, ∀ τ ∈ siegel g, DegLe ⊥ M d τ →
    ∃ S, IsLeast {S | Special Γ S ∧ τ ∈ S} S ∧ HasComplexityLE Γ ((kap M * d : ℝ) ^ kap M) S

end SiegelEffective.Y
