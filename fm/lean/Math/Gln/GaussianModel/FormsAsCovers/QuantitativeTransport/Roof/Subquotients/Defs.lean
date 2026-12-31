import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Defs

namespace FormsAsCovers.Rate.Seed
open GaussianFoundations.Laurent QuaternionForms Set
open scoped Pointwise

variable {K ι : Type} [OpField K] [Fintype ι] (𝒮 : ℕ → Set K) (ξ : K)

variable (K) in
abbrev Sub (V : Type) [AddCommGroup V] [Module Kᵐᵒᵖ V] := Submodule Kᵐᵒᵖ V

abbrev op (s : K) : Module.End Kᵐᵒᵖ (ι → K) := Module.toModuleEnd Kᵐᵒᵖ (ι → K) s

abbrev two (Z : Sub K (ι → K)) : Sub K (Bool → ι → K) := .pi univ fun _ => Z

structure IsRows (Z : ℕ → ℕ → Sub K (ι → K)) : Prop where
  fg (j y) : (Z j y).FG
  mul {n s j y v} : s ∈ 𝒮 n → v ∈ Z j y → s • v ∈ Z (j + n) y
  succ {j y v} : v ∈ Z j y → v ∈ Z j (y + 1) ∧ ξ • v ∈ Z j (y + 1)

variable (ι) in
structure Rows where
  (Y Z : ℕ → ℕ → Sub K (ι → K))
  le : Y ≤ Z
  left : IsRows 𝒮 ξ Y
  right : IsRows 𝒮 ξ Z

namespace Rows
variable {𝒮 ξ} (M : Rows ι 𝒮 ξ)

structure Thin (C J : ℕ) (m ω : ℝ) : Prop where
  size : ∀ j ≤ C, ∀ y ≤ C * J, Rk (M.Z j y) (M.Y j y) ≤ .ofReal m
  thin : ∀ j ≤ C, ∀ y ≤ C * J, ∀ s ∈ AddSubgroup.closure (𝒮 4 * (ξ ^ ·) '' Iic J), IsUnit s →
    Rk (M.Z j y ⊓ (M.Y (j + 4) (y + J)).comap (op s)) (M.Y j y) + Rk (M.Z (j + 4) (y + J)) ((M.Z j y).map (op s) ⊔ M.Y (j + 4) (y + J)) ≤ .ofReal ω

structure IsEnd (g : Module.End Kᵐᵒᵖ (ι → K)) : Prop where
  sec {n s} : s ∈ 𝒮 n → Commute g (op s)
  unit : Commute g (op ξ)
  left (j y) : M.Y j y ≤ (M.Y j y).comap g
  right (j y) : M.Z j y ≤ (M.Z j y).comap g

def spread (Λ : Bool → K) (ξ : K) (N : Set K) (J : ℕ) (X : Sub K (Bool → ι → K)) : Sub K (Bool → ι → K) :=
  ⨆ s ∈ N, ⨆ l ≤ J, X.map (.pi fun b => op (s * (Λ b * ξ) ^ l) ∘ₗ .proj b)

structure Matching (S : Set GaussianFoundations.Site) (N : Set K) (G : Set (Module.End Kᵐᵒᵖ (ι → K))) (R J j y : ℕ) (η ζ : ℝ) extends Sheaf.Means K R where
  X : Sub K (Bool → ι → K)
  lies (b) : Lies (range GaussianFoundations.TestsBoundedBy.odd \ S) (Λ b)
  le : X ≤ two (M.Z j y)
  onto (b) : Rk (M.Z j y) (X.map (.proj b) ⊔ M.Y j y) ≤ .ofReal η
  graph : Rk (spread Λ ξ N J X) (two (M.Y (j + 1) (y + J))) ≤ Rk (M.Z j y) (M.Y j y) + .ofReal η
  keeps : ∀ g ∈ G, Rk (X.map (g.compLeft Bool)) (X ⊔ two (M.Y j y)) ≤ .ofReal ζ

end Rows

def Matches (C : ℕ) (η : ℝ) : Prop := ∀ ℓ ≥ 2, ∀ (ι : Type) [Fintype ι] (M : Rows ι 𝒮 ξ), ∀ m > 0, M.Thin C (2 ^ ℓ ^ C) m (m / C) →
  ∀ G : Finset _, G.card ≤ ℓ → (∀ g ∈ G, M.IsEnd g) → ∀ T : Set GaussianFoundations.Site, T.Countable →
    ∃ j ≤ C, ∃ y ≤ C * 2 ^ ℓ ^ C, Nonempty (M.Matching T (𝒮 1) G (2 ^ ℓ ^ C) (2 ^ ℓ ^ C) j y (η * m) (m / ℓ))

end FormsAsCovers.Rate.Seed
