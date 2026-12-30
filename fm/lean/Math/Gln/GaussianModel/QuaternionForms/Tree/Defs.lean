import Gln.GaussianModel.QuaternionForms.Disc.Defs
import Gln.GaussianModel.QuaternionForms.Tree.Herbrand

noncomputable section
namespace QuaternionForms
open Set MeasureTheory
open scoped ENNReal

variable {F E D : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
  {c : Const F →ᵣ 𝒪 E}

variable (D) in
class Scaled.Discrete : Prop where
  isOpen : IsOpen (inertia D : Set D)

theorem Scaled.Cyclic.discrete {ℓ : ℝ} (h : Cyclic D ℓ) : Discrete D := ⟨h.isOpen_inertia⟩

variable (D) in
theorem Scaled.Discrete.cyclic [h : Discrete D] : ∃ ℓ, Cyclic D ℓ := (line_or_cyclic D).resolve_left fun l => l.not_isOpen_inertia h.1

namespace PreDisc
variable (Δ : PreDisc S)

def overlap (x y : Point c) : ℝ≥0∞ := Δ.green x y (inertia D)

def ram (s : ℝ) : Subgroup D where
  carrier := {σ | pos σ = 0 ∧ ∀ ⦃E : Type⦄ [VField E] ⦃c : Const F →ᵣ 𝒪 E⦄ (x y : Point c), y.depth = 1 → Δ.overlap x y ≤ .ofReal s →
    ((Δ.green x y).restrict (inertia D)).map (· * σ) = (Δ.green x y).restrict (inertia D)}
  one_mem' := by simp
  mul_mem' {σ τ} a b := ⟨by simp [a.1, b.1], fun E _ c x y t d => by
    conv_rhs => rw [← b.2 x y t d, ← a.2 x y t d, Measure.map_map (by fun_prop) (by fun_prop)]
    simp⟩
  inv_mem' {σ} a := ⟨by simp [a.1], fun E _ c x y t d => by
    conv_lhs => rw [← a.2 x y t d, Measure.map_map (by fun_prop) (by fun_prop)]
    simp⟩

def Plain : Prop := Δ.ram 1 = inertia D

structure Sheet (μ : Measure D) (x y : Point c) (γ : D) : Prop where
  pos : pos γ = 0
  finite : Δ.overlap x y ≠ ∞
  green : (Δ.green x y).restrict (inertia D) = (μ + Ram.spread Δ.ram (Ioc 1 (Δ.overlap x y).toReal)).map (γ * ·)

end PreDisc
end QuaternionForms
