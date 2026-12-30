import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Irreducibility
import Mathlib.Data.Finsupp.Weight

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finsupp
variable {k X Y Z : Type} [Field k]

def scaled (m : X → k) (U : Submodule k (X → k)) : Submodule k (X → k) := U.map (LinearMap.mulLeft k m)

def composed (φ : Y → X) (U : Submodule k (X → k)) : Submodule k (Y → k) := U.map (.funLeft k k φ)

def vanishing (U : Submodule k (X → k)) (S : Finset X) : Submodule k (X → k) := U ⊓ .pi S fun _ => ⊥

def Interpolates (U : Submodule k (X → k)) (S : Finset X) : Prop := ∀ v : X → k, ∃ f ∈ U, ∀ p ∈ S, f p = v p

def Determined (U : Submodule k (X → k)) (S : Finset X) : Prop := ∀ f ∈ U, (∀ p ∈ S, f p = 0) → f = 0

variable {U W : Submodule k (X → k)} {m n f : X → k}

theorem mem_scaled : f ∈ scaled m U ↔ ∃ g ∈ U, m * g = f := .rfl
theorem mem_composed {φ : Y → X} {f} : f ∈ composed φ U ↔ ∃ g ∈ U, (fun p => g (φ p)) = f := .rfl
@[simp] theorem mem_vanishing {S} : f ∈ vanishing U S ↔ f ∈ U ∧ ∀ p ∈ S, f p = 0 := .rfl
@[simp] theorem scaled_one : scaled 1 U = U := by ext; simp [mem_scaled]
theorem scaled_scaled : scaled m (scaled n U) = scaled (m * n) U := by ext; simp [mem_scaled, mul_assoc]
theorem composed_scaled (φ : Y → X) : composed φ (scaled m U) = scaled (fun p => m (φ p)) (composed φ U) := by
  simp only [composed, scaled, ← Submodule.map_comp]; rfl
theorem composed_composed (φ : Y → X) (ψ : Z → Y) : composed ψ (composed φ U) = composed (fun p => φ (ψ p)) U := by
  simp only [composed, ← Submodule.map_comp]; rfl
theorem scaled_eq_mul : scaled m U = (k ∙ m) * U := by ext; simp [mem_scaled, Submodule.mem_span_singleton_mul]
theorem scaled_mul_scaled : scaled m U * scaled n W = scaled (m * n) (U * W) := by
  simp only [scaled_eq_mul]; rw [mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton]
theorem determined_iff {S} : Determined U S ↔ vanishing U S = ⊥ := by simp [Determined, Submodule.eq_bot_iff]

theorem scaled_inv_scaled (h : ∀ p, m p ≠ 0) : scaled m⁻¹ (scaled m U) = U := by
  rw [scaled_scaled, show m⁻¹ * m = 1 by ext p; simp [h p], scaled_one]

def scaledEquiv (U : Submodule k (X → k)) (h : ∀ p, m p ≠ 0) : U ≃ₗ[k] scaled m U :=
  U.equivMapOfInjective _ fun _ _ e => funext fun p => mul_left_cancel₀ (h p) (congrFun e p)

theorem vanishing_scaled (h : ∀ p, m p ≠ 0) (S) : vanishing (scaled m U) S = scaled m (vanishing U S) := by
  ext f; simp only [mem_vanishing, mem_scaled]
  exact ⟨by rintro ⟨⟨g, a, rfl⟩, b⟩; exact ⟨g, ⟨a, by simpa [h] using b⟩, rfl⟩, by rintro ⟨g, ⟨a, b⟩, rfl⟩; exact ⟨⟨g, a, rfl⟩, by simpa [h] using b⟩⟩

def divSum : (M k →₀ ℤ) →+ M k := liftAddHom fun p => zmultiplesHom _ p

def divOf (S : Finset (M k)) : M k →₀ ℤ := ∑ p ∈ S, single p 1

open Classical in
def theta (S : Finset (M k)) (p : M k) : k := if p ∈ S then 0 else 1

variable {S : Finset (M k)} {p : M k}

@[simp] theorem divSum_single (p : M k) (n) : divSum (single p n) = n • p := by simp [divSum]
@[simp] theorem divOf_empty : divOf (∅ : Finset (M k)) = 0 := rfl
@[simp] theorem divOf_singleton : divOf {p} = single p 1 := by simp [divOf]
@[simp] theorem degree_divOf : (divOf S).degree = S.card := by simp [divOf]
@[simp] theorem divSum_divOf : divSum (divOf S) = ∑ p ∈ S, p := by simp [divOf]
theorem divOf_apply [DecidableEq (M k)] : divOf S p = if p ∈ S then 1 else 0 := by simp [divOf, single_apply]
@[simp] theorem theta_eq_zero : theta S p = 0 ↔ p ∈ S := by simp [theta]
theorem theta_eq_one (h : p ∉ S) : theta S p = 1 := by simp [theta, h]
@[simp] theorem theta_empty : theta (∅ : Finset (M k)) = 1 := by ext; simp [theta]
theorem theta_union [DecidableEq (M k)] (S T : Finset (M k)) : theta (S ∪ T) = theta S * theta T := by
  ext p; by_cases a : p ∈ S <;> by_cases b : p ∈ T <;> simp [theta, a, b]
theorem theta_eq_prod (S : Finset (M k)) : theta S = ∏ p ∈ S, theta {p} := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert p S h e => rw [Finset.prod_insert h, ← e, Finset.insert_eq, theta_union]

end GaussianFoundations.Points.Construction
