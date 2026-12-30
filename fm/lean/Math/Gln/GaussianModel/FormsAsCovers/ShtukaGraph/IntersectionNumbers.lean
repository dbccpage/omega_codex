import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors
import Mathlib.Order.Filter.CountableInter

namespace FormsAsCovers.Graph
open Grand.Limit Filter Topology Set
noncomputable section

section
variable {P : Type} [Divisors P]

@[fun_prop] def IsDivisor (u : P → ℝ) : Prop := ∃ H, Dominates H u

def IsPoly (H : P → ℝ) : Prop := ∃ (s : Finset (P → ℝ)) (h : s.Nonempty), (∀ u ∈ s, u ∈ units P) ∧ ∀ p, H p = s.sup' h (· p)

def FlatOn (S : Set P) (u : P → ℝ) : Prop := ∃ H K, IsConvex H ∧ IsConvex K ∧ ∀ p ∈ S, u p = H p ∧ u p = -K p

def IsAffine (S : Set P) : Prop := ∀ u ∈ units P, ∃ U, FlatOn S U ∧ ∀ p ∈ S, |u p| ≤ U p

def IsLabel {X : Type*} [PseudoMetricSpace X] (z A : P → ℝ) (g : P → X) : Prop :=
  ∀ (u : P → ℝ) (C : ℝ), IsDivisor u → (∀ p, |u p| ≤ C * max (A p) 0) → ∃ H, IsConvex H ∧ ∀ (f : X → ℝ) K, LipschitzWith K f → (∀ x, |f x| ≤ 1) →
    ∃ v, IsConvex v ∧ ∀ p, z p = 0 → v p = H p + f (g p) * u p
end

class Meets (d : outParam ℕ) (P : Type) extends Divisors P where
  Cycle (P) : Type
  [ring : CommRing Cycle]
  [algebra : Algebra ℝ Cycle]
  cl : (P → ℝ) →ₗ[ℝ] Cycle
  span (P) : Algebra.adjoin ℝ (cl '' {H | IsConvex H}) = ⊤
  cl_unit {u : P → ℝ} : u ∈ units → cl u = 0
  apart {k : ℕ} {u : Fin k → P → ℝ} : (∀ i, IsDivisor (u i)) → (∀ i, 0 ≤ u i) → (∀ p, ∃ i, u i p = 0) → ∏ i, cl (u i) = 0
  deg : Cycle →ₗ[ℝ] ℝ
  graded {k : ℕ} (u : Fin k → P → ℝ) : k ≠ d + 1 → deg (∏ i, cl (u i)) = 0
  nonneg {D : P → ℝ} {H : Fin d → P → ℝ} : IsDivisor D → 0 ≤ D → (∀ i, IsConvex (H i)) → 0 ≤ deg (cl D * ∏ i, cl (H i))
  weak : P → ℝ
  le_weak (p : P) : majorant p ≤ weak p
  dense {H : P → ℝ} : IsConvex H → ∀ ε > 0, ∃ K, IsPoly K ∧ ∀ p, |H p - K p| ≤ ε * weak p
  bound (P) : ∃ C, ∀ (D : P → ℝ) (H : Fin d → P → ℝ), IsDivisor D → (∀ i, IsConvex (H i)) → (∀ p, |D p| ≤ weak p) → (∀ i p, |H i p| ≤ weak p) →
    deg (cl D * ∏ i, cl (H i)) ≤ C
  small {D : ℕ → P → ℝ} {H : Fin d → P → ℝ} : (∀ k, IsDivisor (D k)) → Antitone D → (∀ p, Tendsto (D · p) atTop (𝓝 0)) → (∀ i, IsPoly (H i)) →
    Tendsto (fun k => deg (cl (D k) * ∏ i, cl (H i))) atTop (𝓝 0)

export Meets (Cycle cl cl_unit deg weak le_weak)

variable {d : ℕ} {P : Type} [Meets d P]

instance : CommRing (Cycle P) := Meets.ring
instance : Algebra ℝ (Cycle P) := Meets.algebra

def IsFull (S : Set P) : Prop := ∀ H : Fin d → P → ℝ, (∀ i, IsPoly (H i)) → ∃ F : ℕ → P → ℝ, (∀ k, IsDivisor (F k)) ∧ 0 ≤ F ∧ Monotone F ∧
  (∀ k, deg (cl (F k) * ∏ i, cl (H i)) ≤ 1) ∧ ∀ p ∉ S, Tendsto (F · p) atTop atTop

structure IsVertical (z D : P → ℝ) : Prop where
  convex : IsConvex z
  fibre_nonneg : 0 ≤ z
  divisor : IsDivisor D
  nonneg : 0 ≤ D
  eq (x : Cycle P) : deg (cl D * cl z * x) = 0

end
end FormsAsCovers.Graph
