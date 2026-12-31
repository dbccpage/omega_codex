import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Weights
import Gln.GaussianModel.SteinbergRankThree.Generation.LagrangeGrid

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter
open Submodule (span)
open scoped NNReal MatrixGroups Pointwise

variable [Datum] {𝕜 : Coef} {X P : Type}

variable (𝕜) in
def Bd (Y : Set X) (ρ : X → ℝ≥0) : Submodule 𝕜.int (X → Cl) where
  carrier := {f | ∀ a ∈ Y, ‖f a‖₊ ≤ ρ a}
  zero_mem' := by simp
  add_mem' a b z m := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (a z m) (b z m))
  smul_mem' c f a z m := (nnnorm_mul c.1 (f z)).trans_le (mul_le_of_le_one_of_le c.2.2 (a z m))

@[simp] theorem mem_Bd {Y : Set X} {ρ f} : f ∈ Bd 𝕜 Y ρ ↔ ∀ a ∈ Y, ‖f a‖₊ ≤ ρ a := .rfl

variable (𝕜) in
@[simps] def pullHom (φ : X → P) : (P → Cl) →ₐ[𝕜.int] X → Cl where
  toFun f a := f (φ a)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def pull (φ : X → P) : Submodule 𝕜.int (P → Cl) →+* Submodule 𝕜.int (X → Cl) := Submodule.mapHom (pullHom 𝕜 φ)

theorem mem_pull {φ : X → P} {M : Submodule 𝕜.int (P → Cl)} {f} : f ∈ pull φ M ↔ ∃ g ∈ M, g ∘ φ = f := .rfl

@[gcongr] theorem pull_mono (φ : X → P) {M N : Submodule 𝕜.int (P → Cl)} (h : M ≤ N) : pull φ M ≤ pull φ N := Submodule.map_mono h

variable (𝕜) in
def choices (u : X → P) : Submodule 𝕜.int (X → Cl) := span _ (Set.range fun p => (u ⁻¹' {p}).indicator 1)

def scaled (R : ℕ) (i : Fin 2) (z : Hs) : Cl := ℓ ^ R * z.vec i.castSucc

variable (𝕜) in
def linear (R : ℕ) (z : Hs) : Submodule 𝕜.int (Hs → Cl) := span _ (Set.range fun i y => scaled R i y - scaled R i z)

def canon₂ (y : Hs × Hs) : ℝ≥0 := canon y.1 * canon y.2

def Scattered (K : ℝ≥0) (A : Set SL(3, ℚ_[ℓ])) : Prop := A.Pairwise fun γ δ => ∀ z : Hs, K ≤ spread (γ • z) (δ • z)

structure Clusters (K : ℝ≥0) (A B : Set SL(3, ℚ_[ℓ])) : Prop where
  left : Scattered K A
  right : Scattered K B
  graphs : Scattered K (B * A⁻¹)

structure Plot where
  U : Type
  [fintype : Fintype U]
  [inhabited : Inhabited U]
  (first second : U → SL(3, ℚ_[ℓ]))
  width : ℕ

attribute [instance] Plot.fintype Plot.inhabited

def Plot.Bounds (t : Plot) (K : ℝ≥0) (z : Hs) (N : t.U → Hs → Hs × Hs → ℝ≥0) : Prop := ∃ A B, Clusters K A B ∧
  ∀ u x y, N u x y < 1 → ∃ γ ∈ A, ∃ δ ∈ B, gap (γ • t.first u • z) y.1 ≤ N u x y ∧ gap (δ • t.second u • x) y.2 ≤ N u x y

def Solves (t : Fin 2 → Plot) (R₀ b : ℕ) (K : ℝ≥0) : Prop := ∃ c : ℕ, ∀ R, ∃ R', ∀ z ∈ region Hs R₀, ∀ 𝕜 : Coef, 𝕜.Has z →
  ∀ N : ∀ k, (t k).U → Hs → Hs × Hs → ℝ≥0, (∀ k, (t k).Bounds K z (N k)) → ∀ᶠ n : ℕ in atTop, ∀ ε > (0 : ℝ≥0),
    ∀ (X : Type) (x : X → Hs) (u : ∀ k, X → (t k).U) (y : Fin 2 → X → Hs × Hs),
      let S k R := pull (y k) (Sec 𝕜 (region _ R) (canon₂ ^ ((t k).width * n)))
      let V k R := choices 𝕜 (u k) * S k R
      mult _ _ (ℓ ^ (c * n)) * pull x (linear 𝕜 R₀ z) ^ (b * n) * (V 0 R' * V 1 R') ≤
        pull x (Sec 𝕜 (region Hs R₀) 1) * (S 0 R * V 1 R ⊔ V 0 R * S 1 R) ⊔
          Bd 𝕜 {a | x a ∈ region Hs R₀ ∧ ∀ k, y k a ∈ region _ R} fun a =>
            (∏ k, canon₂ (y k a) ^ ((t k).width * n)) * (ε ⊔ (N 0 (u 0 a) (x a) (y 0 a) ⊔ N 1 (u 1 a) (x a) (y 1 a)) ^ (7 * n))

abbrev Grid (j : ℕ) : Type := Fin 2 × Fin 2 → Fin (ℓ ^ j)

abbrev Factor (m : ℕ) : Type := Option (Fin m ⊕ Fin m)

end SteinbergRankThree.CoordinateGeneration
