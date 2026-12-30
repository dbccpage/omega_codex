import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Rows

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations GaussianFoundations.Laurent Filter
open QuaternionForms hiding red ulim
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n)

def size (F : Set S.R) (E : ℝ × ℝ) : ℝ := (S.G (⨆ f ∈ F, S.im f E) ⊥).toReal

def HasSwaps : Prop := ∀ (γ : 𝔖) (Z : Finset S.R), ∃ c ∈ S.sec 0, ∃ c' ∈ S.sec 0, c * c' = 1 ∧ ∀ z ∈ Z, c * z = γ • z * c

def HasScalars : Prop := ∀ D ≥ 0, ∀ a > 0, ∀ b > 0, S.G (S.Γ (D + (a, b))) (⨆ s ∈ {s | s ∈ S.sec D ∧ ∀ f, Commute s f}, S.im s (a, b)) = 0

structure HasVolumes (A : Set (Label n)) : Prop where
  form {D D' : ℝ × ℝ} : (∃ f ∈ S.eqns A 1 D, f ≠ 0) → D ≤ D' → ∃ (s : Finset ((ℕ × ℕ × ℕ) × ℕ)) (c : (ℕ × ℕ × ℕ) × ℕ → ℝ),
    (∀ i ∈ s, i.1.1 + i.1.2.1 + i.1.2.2 + i.2 = 2 * S.d) ∧ ∀ θ ≥ (0 : ℝ), ∀ δ ≥ (0 : ℝ), ∀ a > 0, ∀ b > 0,
      S.size (S.eqns A θ (θ • D) * S.eqns A δ (δ • D')) (a, b) = ∑ i ∈ s, c i * (θ ^ i.1.1 * δ ^ i.1.2.1 * a ^ i.1.2.2) * b ^ i.2
  self {D : ℝ × ℝ} {θ δ a b : ℝ} : (∃ f ∈ S.eqns A 1 D, f ≠ 0) → 0 ≤ θ → 0 ≤ δ → 0 < a → 0 < b →
    S.size (S.eqns A θ (θ • D) * S.eqns A δ (δ • D)) (a, b) = S.size (S.eqns A (θ + δ) ((θ + δ) • D)) (a, b)
  bogomolov {D D' : ℝ × ℝ} {θ δ δ' a b : ℝ} {F B : Finset S.R} : 0 ≤ θ → 0 < δ' → δ' ≤ δ → 0 < a → 0 < b → ↑F ⊆ S.eqns A θ D → ↑B ⊆ (S.sec D' : Set S.R) →
    (∀ f ∈ F, ∀ x ∈ B, f ⫫ x) → (∀ fr (u : ℕ → S.R), (∀ k, u k ∈ S.tensorPowerCombinations fr (B ∪ S.eqns A δ D') k) → ∀ᶠ κ in Model.slow, S.Nearly A δ' 0 (S.shrink κ u)) →
      let Z := S.eqns A θ D * S.eqns A δ D'
      (S.size ((F : Set S.R) * (B : Set S.R) ∪ Z) (a, b) - S.size Z (a, b)) * S.size Z (a, b) ≤
        S.size {1} (D + D' + (a, b)) * (S.size (S.eqns A θ D * S.eqns A δ' D') (a, b) - S.size Z (a, b))

end FormsAsCovers.Blur.Diagonal.Square
