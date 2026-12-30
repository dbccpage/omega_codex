import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.BuildingPowers
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function

variable [Datum] {ι κ S : Type} {n : ℕ}

structure Admissible [MulAction (ι → Γ) S] (F : (ι → G) → S → ℝ) : Prop where
  smul (γ : ι → Γ) (g s) : F (γ • g) (γ • s) = F g s
  measurable (s) : Measurable (F · s)
  bounded (s) : ∃ C, ∀ g, |F g s| ≤ C

variable (ι κ) in
abbrev Kernel : Type := (ι → G) → Corner ι → (κ → Pt ι) → ℝ

variable (κ) in
structure Current (M : Mesh ι) where
  map : Kernel ι κ →ₗ[ℝ] ℝ
  null {F : Kernel ι κ} : (∀ g v, F g v ∈ M.null κ v) → map F = 0
  vertical {F : (ι → G) → (κ → Pt ι) → ℝ} : Admissible F → map (fun g _ => F g) = 0
  bound : ∃ (C : ℝ) (S : Finset (Corner ι × (κ → Pt ι))), ∀ F : Kernel ι κ, (∀ g, ∀ s ∈ S, |F g s.1 s.2| ≤ 1) → |map F| ≤ C

variable (ι κ n) in
abbrev Cochain : Type := (ι → G) → (Fin n → Corner ι) × (κ → Pt ι) → ℝ

def delta (ω : Cochain ι κ n) : Cochain ι κ (n + 1) := fun g s => ∑ j : Fin (n + 1), (-1) ^ j.1 * ω g (s.1 ∘ j.succAbove, s.2)

structure IsCochain [DecidableEq κ] (ω : Cochain ι κ n) : Prop extends Admissible ω where
  affine (g v x k) : AffineOn (fun y => Together v (update x k y)) fun y => ω g (v, update x k y)

def series (ψ : G → ℝ) (φ : Γ → ℝ) (g : Fin 2 → G) : ℝ := ∑ᶠ γ : Γ, ψ ((g 1)⁻¹ * γ • g 0) * φ γ

structure IsLocal (φ : Γ → ℝ) : Prop where
  smooth : ∃ F : Finset Vertex, ∀ γ δ : Γ, (∀ u ∈ F, γ • u = δ • u) → φ γ = φ δ
  finite : ∃ u : Vertex, ((· • u) '' support φ).Finite

structure Diagonal where
  Θ : Corner (Fin 2) → Pt (Fin 2) → Pt (Fin 2) → ℝ
  A : Corner (Fin 2) → Corner (Fin 2) → Pt (Fin 2) → Pt (Fin 2) → ℝ
  Θ_smul (γ : Γ) (v x y) : Θ (γ • v) (γ • x) (γ • y) = Θ v x y
  A_smul (γ : Γ) (v w x y) : A (γ • v) (γ • w) (γ • x) (γ • y) = A v w x y
  finite (u) : {t | Θ ![t, u] ≠ 0 ∨ A ![t, u] ≠ 0}.Finite
  affine (v w y) : AffineOn (fun x => Together ![v, w] ![x, y]) (A v w · y)
  anti {u v w x y} : Together ![u, v, w] ![x, y] → A v w x y - A u w x y + A u v x y = -(A v w y x - A u w y x + A u v y x)

namespace Diagonal

variable (D : Diagonal)

def Fits (M : Mesh ι) (e : Fin 2 → ι) : Prop := ∀ ⦃v w : Corner ι⦄ ⦃x y z⦄, v.Sees z → w.Sees z → M.hat x z ≠ 0 → M.hat y z ≠ 0 →
  D.Θ (v ∘ e) (x ∘ e) (y ∘ e) - D.Θ (w ∘ e) (x ∘ e) (y ∘ e) = D.A (v ∘ e) (w ∘ e) (x ∘ e) (y ∘ e) + D.A (v ∘ e) (w ∘ e) (y ∘ e) (x ∘ e)

def theta (ψ : G → ℝ) (e : Fin 2 → ι) (g : ι → G) (v : Corner ι) (x y : Pt ι) : ℝ :=
  series ψ (fun γ => D.Θ (![γ, 1] • (v ∘ e)) (![γ, 1] • (x ∘ e)) (![γ, 1] • (y ∘ e))) (g ∘ e)

end Diagonal

end SteinbergRankThree.Picard.Minors
