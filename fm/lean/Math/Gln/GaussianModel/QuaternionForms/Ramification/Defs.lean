import Mathlib

noncomputable section
namespace QuaternionForms.Local
open Subgroup
open scoped commutatorElement
variable {D : Type*} [Group D] (R : ℝ → Subgroup D) (J K : Subgroup D)

def psi (s : ℝ) : ℝ := ∫ r in 0..s, ((R r ⊔ J).relIndex (R 0) : ℝ)

def up (t : ℝ) : Subgroup D := J ⊓ ⨅ (s) (_ : psi R J s ≤ t), R s

def Centralises (θ : D) (J K : Subgroup D) : Prop := ∀ a ∈ J, ⁅θ, a⁆ ∈ K

def Below (b : ℝ) : Prop := ∀ s > b, R s ≤ K

variable [TopologicalSpace D]

structure IsFiltration : Prop where
  anti : Antitone R
  start {s} : s ≤ 1 → R s = R 0
  isOpen : IsOpen (R 0 : Set D)
  compact (s) : IsCompact (R s : Set D)
  normal (s) : R 0 ≤ normalizer (R s : Set D)
  left {s g} : (∀ r < s, g ∈ R r) → g ∈ R s
  eq_one {g} : (∀ s, g ∈ R s) → g = 1

structure OneBreak (b : ℝ) : Prop where
  isOpen : IsOpen (K : Set D)
  sup : R b ⊔ K = R 0
  below : Below R K b

end QuaternionForms.Local
