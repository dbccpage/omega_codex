import Gln.GaussianModel.TensorProducts.Polarisation.AbstractStatement

noncomputable section
namespace GaussianTensorProducts.Theory
open Grand.Limit

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ}

inductive Combines (R : ι → ℝ) (S : (ι → Cls P) → Prop) : (ι → Cls P) → Prop
  | of {y} : S y → Combines R S y
  | negl {y} : IsNegligibleClass R y → Combines R S y
  | add {x y} : Combines R S x → Combines R S y → Combines R S fun i => x i + y i
  | smul {y} {c : ι → ℂ} : Combines R S y → Bounded R c → Combines R S fun i => c i • y i

namespace Combines
variable {S : (ι → Cls P) → Prop} {x y : ι → Cls P}

protected theorem congr (h : Combines R S x) (e : ∀ i, x i = y i) : Combines R S y := funext e ▸ h
theorem near (h : Combines R S x) (e : IsNegligibleClass R fun i => y i - x i) : Combines R S y := (h.add (.negl e)).congr (by simp)

protected theorem sub (a : Combines R S x) (b : Combines R S y) : Combines R S fun i => x i - y i :=
  (a.add (b.smul (.const (-1)))).congr (by simp [sub_eq_add_neg])

protected theorem sum {s : Finset J} {y : J → ι → Cls P} (h : ∀ j ∈ s, Combines R S (y j)) : Combines R S fun i => ∑ j ∈ s, y j i := by
  induction s using Finset.cons_induction with
  | empty => exact .negl .zero
  | cons j s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (ih h.2)

end Combines

variable (𝒮 : Theory R P)

structure Shallow (Y ϑ : ι → P → ℝ) (tube : ι → Set P) (e : ι → P → ℝ) : Prop where
  actual : 𝒮.Actual e
  vertical : 𝒮.Vertical fun i p => min (e i p) 0
  dominated : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, Dominates (fun p => Q i * Y i p) (e i)
  le : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ p ∈ 𝒮.good i, p ∈ tube i → e i p ≠ 0 → |e i p| ≤ Q i * ϑ i p ∧ |𝒮.roof i p| ≤ Q i * ϑ i p

def IsDivisorClassCombination (Y : ι → P → ℝ) : (ι → Cls P) → Prop := Combines R fun y => ∃ ϑ B tube X e Z, 𝒮.IsCycle ϑ B tube X ∧ 𝒮.full.Lives tube X ∧
  𝒮.Shallow Y ϑ tube e ∧ Under R e Z ∧ Over R 𝒮.good Z ∧ Evals R 𝒮.good Z X e y

variable {𝒮} in
theorem IsCycle.isStump {ϑ B Y e Z tube X y} (c : 𝒮.IsCycle ϑ B tube X) (l : 𝒮.full.Lives tube X) (s : 𝒮.Shallow Y ϑ tube e) (u : Under R e Z)
    (o : Over R 𝒮.good Z) (h : Evals R 𝒮.good Z X e y) : 𝒮.IsDivisorClassCombination Y y := .of ⟨_, _, _, _, _, _, c, l, s, u, o, h⟩

end GaussianTensorProducts.Theory
