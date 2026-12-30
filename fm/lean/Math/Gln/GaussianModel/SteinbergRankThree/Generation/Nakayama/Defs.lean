import Gln.GaussianModel.SteinbergRankThree.Generation.LeafTests

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter Function
open scoped NNReal MatrixGroups

variable [Datum] {m : ℕ} (t : Fin m → Plot)

structure Patch where
  test : Fin 2 ↪ Fin m
  (radius order : ℕ)
  apart : ℝ≥0
  solves : Solves (fun k => t (test k)) radius order apart

structure Ideals (𝕜 : Coef) (C : ℕ) where
  cell (i) : (t i).U → Hs → ℝ≥0
  graph (i) : (t i).U → Hs → Hs → ℝ≥0
  cell_le (i u y) : cell i u y ≤ 1
  graph_le (i u x y) : graph i u x y ≤ 1
  nef_cell (i u) : Nef 𝕜 fun y => canon y ^ C * cell i u y
  nef_graph (i u) : Nef 𝕜 fun y => canon₂ y ^ C * graph i u y.1 y.2

variable {t} in
def Patch.Serves {𝕜 C} (p : Patch t) (K : ℝ≥0) (z : Hs) (I : Ideals t 𝕜 C) (a b : Hs → ℝ≥0) (x : Hs) : Prop := ∃ γ : SL(3, ℚ_[ℓ]),
  K * height (γ • x) ≤ ℓ ^ p.radius ∧ K * height z ≤ ℓ ^ p.radius ∧
    (∀ k, (t (p.test k)).Bounds p.apart z fun u x y => I.cell _ u y.1 ⊔ I.graph _ u (γ⁻¹ • x) y.2) ∧
      ∃ a', Nef 𝕜 a' ∧ a' ≤ b ∧ ∀ y, a y = a' y * gap z (γ • y) ^ p.order

def total (n : ℕ) (ρ : Hs → ℝ≥0) (y : Factor m → Hs) : ℝ≥0 := ρ (y none) * ∏ i, canon₂ (y (some (.inl i)), y (some (.inr i))) ^ ((t i).width * n)

variable {t} in
def Ideals.Covers {𝕜 C} (I : Ideals t 𝕜 C) (R R' n : ℕ) (a b : Hs → ℝ≥0) (c e : ℝ≥0) : Prop :=
  ∀ f : (∀ i, (t i).U) → (Factor m → Hs) → Cl, (∀ u, f u ∈ Sec 𝕜 (region _ R') (total t n a)) →
    ∃ r p q : Fin m → (∀ i, (t i).U) → (Factor m → Hs) → Cl,
      (∀ i u, r i u ∈ Sec 𝕜 (region _ R) fun y => c * total t n b y) ∧
      (∀ i u, p i u ∈ Sec 𝕜 (region _ R) fun y => c * total t n b y * I.cell i (u i) (y (some (.inl i))) ^ n) ∧
      (∀ i u, q i u ∈ Sec 𝕜 (region _ R) fun y => c * total t n b y * I.graph i (u i) (y none) (y (some (.inr i))) ^ n) ∧
      ∀ u, ∀ y ∈ region _ R, ‖f u y - ∑ i, (r i (update u i default) y + p i u y + q i u y)‖₊ ≤ e * total t n b y

end SteinbergRankThree.CoordinateGeneration
