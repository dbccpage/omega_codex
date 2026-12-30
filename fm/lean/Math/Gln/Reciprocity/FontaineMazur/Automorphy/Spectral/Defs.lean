import Gln.Reciprocity.FontaineMazur.Automorphy.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.Convolution

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Spectral

variable {K : Type} [Field K] [NumberField K] {n k : ℕ}

instance (priority := high) instSecondCountableTopologyG : SecondCountableTopology (G K n) := inferInstance
instance (priority := high) : T1Space (G K n) := T2Space.t1Space
instance (priority := high) : FirstCountableTopology (G K n) := inferInstance
instance (priority := high) : OpensMeasurableSpace (G K n) := BorelSpace.opensMeasurable
instance (priority := high) : OpensMeasurableSpace (G K n × G K n) := inferInstance
instance (priority := high) : MeasurableMul₂ (G K n) := inferInstance

def Level (N : ℕ) (F : G K n → ℂ) : Prop := ∀ u, HasLevel N u → displacement u = 0 → ∀ g, F (g * u) = F g

structure IsParabolic (k : ℕ) (F : G K n → ℂ) : Prop where
  radical : ∀ x g, F (radical k x * g) = F g
  rational : ∀ γ : GL (Fin n) K, (∀ i j : Fin n, ¬(i.val < k ↔ j.val < k) → γ.val i j = 0) → ∀ g, F (rat K γ * g) = F g

structure IsPeriodic (z : G K n) (F : G K n → ℂ) : Prop where
  automorphic : IsAutomorphic F
  period : ∀ g, F (z * g) = F g

structure IsRay (a : ℝ → G K n) : Prop where
  continuous : Continuous a
  add : ∀ s t, a (s + t) = a s * a t
  comm : ∀ t g, a t * g = g * a t
  degree : ∀ t, degree (a t) = t

def IsInvariant (z : G K n) (ν : Measure (G K n)) : Prop :=
  ∀ F, Bounded F → IsPeriodic z F → ∀ h, ∫ g, F (g * h) ∂ν = ∫ g, F g ∂ν

structure IsSmoothing (N Y m : ℕ) (σ : Measure (G K n)) : Prop where
  probability : IsProbabilityMeasure σ
  symm : σ.IsInvInvariant
  support : ∀ᵐ u ∂σ, (∀ v, component v u = 1) ∧ u ∈ near K n (N ^ 2) ∧ |degree u| ≤ N
  osc : ∀ {F M}, Continuous F → Level N F → (∀ g, ‖F g‖ ≤ M) → HasOscillation Y m M (mean σ F)

structure IsHecke (N : ℕ) (Λ : ℝ) (H : (G K n → ℂ) → G K n → ℂ) : Prop where
  combination : IsCombination {r | displacement r = 0 ∧ |degree r| ≤ Λ} Λ H
  level : ∀ {F}, Level N F → Level N (H F)
  comm : ∀ v, ¬Divides v N → ∀ t {F}, Level N F → H (heckeAt v t F) = heckeAt v t (H F)

def IsAdjoint (N : ℕ) (H H' : (G K n → ℂ) → G K n → ℂ) : Prop :=
  ∀ f : G K n → ℂ, Level N f → Level N (fun g => f g⁻¹) → H f 1 = conj (H' (fun g => conj (f g⁻¹)) 1)

def IsUnstable (Y m : ℕ) (δ : ℝ) (g : G K n) : Prop := ∃ k, 0 < k ∧ k < n ∧ ∃ y, ∀ F M,
  IsAutomorphic F → HasOscillation Y m M F → ‖F g - constantTerm k F y‖ ≤ δ * M

def weighted (ω : ℝ → ℂ) (b : Place K → Fin k → ℂ) (F : G K n → ℂ) (g : G K n) : ℂ :=
  raise b (fun y => ω (degree y - degree g) * F y) g

end FontaineMazurTheory.Automorphy.Spectral
