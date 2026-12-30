import Gln.GaussianModel.TensorProducts.LocalCalculus.Defs
import Gln.GaussianModel.TensorProducts.Lattice

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real
export FormsAsCovers.Tube (points enter)

section
variable {n : ℕ} (c : Chain n)

def Clean (w x : ℝ) : Prop := ∀ t < x, t ∈ c.times 1 ∧ ∀ u ∈ points c t, ‖u‖ ≤ w → u = 0

def Dirty (w x : ℝ) : Prop := x ∈ c.times 1 → ∃ u ∈ points c x, u ≠ 0 ∧ ‖u‖ ≤ w

structure Close (N : ℕ) (ε : ℝ) (u v : Fin n → 𝔸) : Prop where
  le : ‖real u - real v‖ ≤ ε
  mem : finite u - finite v ∈ lattice (Fin n) N

open Classical in
def ageOf (x : ℝ) (u : Euc (Fin n)) : ℝ := if u ≠ 0 ∧ u ∈ points c x then x - enter c u else 0

def located (u : Euc (Fin n)) : Fin n → 𝔸 := vec u (Classical.epsilon fun y => y ∈ lattice (Fin n) 1 ∧ vec u y ∈ c.group 1 (enter c u))

def ages (x : ℝ) (φ : (Fin n → 𝔸) → ℝ) : ℝ := ∑' u, φ (located c u) * ageOf c x u

structure IsRough (N : ℕ) (r B : ℝ) (φ : (Fin n → 𝔸) → ℝ) : Prop where
  bound (u) : |φ u| ≤ B
  support {u} : φ u ≠ 0 → ‖real u‖ ≤ r
  lipschitz {ε u v} : Close N ε u v → |φ u - φ v| ≤ exp B * ε

def Ages.adelicTentFunction (r : ℝ) (u : Fin n → 𝔸) : ℝ := max (r + 1 - ‖real u‖) 0
end

section
variable {ι P : Type} {n : ℕ} [Divisors P] (R : ι → ℝ) (c : ι → P → Chain n)

structure Chains : Prop where
  unit (i φ) : (fun p => (c i p).G φ) ∈ units P
  bound : ∃ (k : ℕ) (C : ι → ℝ), Bounded R C ∧ ∀ i (φ : Test (Fin n) ℝ) p, |(c i p).G φ| ≤ C i * φ.gauge k * majorant p

structure IsStop (Q : ι → ℝ) (x : ι → P → ℝ) : Prop where
  chains : Chains R c
  convex (i) : IsConvex fun p => -x i p
  size : BoundedSize R x
  clean : ∃ K : ι → ℝ, Bounded R K ∧ (∀ i, 1 ≤ K i) ∧ ∀ i p, (c i p).z = 0 → Clean (c i p) (K i)⁻¹ (x i p)
  dirty (i p) : (c i p).z = 0 → Dirty (c i p) (Q i)⁻¹ (x i p)
end

namespace Theory
variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R : ι → ℝ} (𝒯 : Theory R P) {n : ℕ}

def Cvx (u : ι → P → ℝ) : Prop := ∃ K : ι → P → ℝ, (∀ i, IsConvex (K i)) ∧ BoundedSize R K ∧ 𝒯.Near u K

variable (c : ι → P → Chain n) (Q : ι → ℝ)

structure Sharp : Prop where
  pos (i) : ∀ p ∈ 𝒯.good i, ∃ q, 0 < (c i p).zp q
  six (i) : ∀ p ∈ 𝒯.good i, (c i p).zp 6 = 0

def levels (i : ι) : Set ℕ := {N | N ≠ 0 ∧ ∀ p ∈ 𝒯.good i, (c i p).zp N = 0}

structure IsLevel (N : ι → ℕ) : Prop where
  bounded : Bounded R fun i => (N i : ℝ)
  mem (i) : N i ∈ 𝒯.levels c i

def Rough (φ : ι → (Fin n → 𝔸) → ℝ) : Prop := ∃ N B, 𝒯.IsLevel c N ∧ Bounded R B ∧ ∀ i, IsRough (N i) (Q i) (B i) (φ i)

structure Probes (φ : ι → Test (Fin n) ℝ) : Prop where
  level : 𝒯.IsLevel c fun i => (φ i).level
  seminorm (k) : Bounded R fun i => (φ i).seminorm k
  tail : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i u, Q i ≤ (φ i).level * ‖real u‖ + 1 → |φ i u| ≤ δ i

structure IsCut (x : ι → P → ℝ) : Prop where
  chains : Chains R c
  sharp : 𝒯.Sharp c
  good : 𝒯.Good x
  bounded : Bounded R Q
  hidden : ∃ (y : ι → P → ℝ) (K W : ι → ℝ), Bounded R K ∧ Bounded R W ∧ (∀ i, 1 ≤ K i ∧ Q i ≤ W i) ∧ (∀ i, ∀ p ∈ 𝒯.good i, Clean (c i p) (K i)⁻¹ (y i p)) ∧
    𝒯.Cvx (fun i p => -y i p) ∧ 𝒯.Slim (fun i p => y i p - x i p) ∧ 𝒯.Good fun i p => ages (c i p) (y i p) (Ages.adelicTentFunction (W i))

end Theory
end GaussianTensorProducts
