import Gln.GaussianModel.TensorProducts.Lattice
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Defs

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Filter

namespace Cycle
variable {A : Type*} [CommRing A]

def theta (x y : A) : ℕ → A | 0 => 0 | j + 1 => x * theta x y j + y ^ j

def rest (x y : A) : ℕ → A | 0 => 0 | j + 1 => x * rest x y j + theta x y j

theorem mul_theta (x y : A) : ∀ j, (x - y) * theta x y j = x ^ j - y ^ j
  | 0 => by simp [theta]
  | j + 1 => by rw [theta]; linear_combination x * mul_theta x y j

theorem theta_add_rest (x y : A) : ∀ j : ℕ, theta x y (j + 1) + (x - y) * rest x y (j + 1) = (j + 1) * x ^ j
  | 0 => by simp [theta, rest]
  | j + 1 => by rw [theta, rest]; push_cast; linear_combination x * theta_add_rest x y j + mul_theta x y (j + 1)

theorem theta_succ (x y : A) (j) : theta x y (j + 1) = y * theta x y j + x ^ j := by rw [theta]; linear_combination mul_theta x y j

theorem theta_mul_left (x y : A) (j) : theta x y (j + 1) * x ^ j = x ^ j * y ^ j + x ^ (j + 1) * theta x y j := by rw [theta]; ring

theorem theta_mul_right (x y : A) (j) : theta x y (j + 1) * y ^ j = x ^ j * y ^ j + y ^ (j + 1) * theta x y j := by rw [theta_succ]; ring

end Cycle

variable {ι P : Type} {n : ℕ} {R : ι → ℝ}

def test (j : ℕ) (w : P → ℂ) (x E : P → ℝ) : Loc P :=
  cut E * lab w * Cycle.theta (dv x) (dv x - dv E) j + divisorCondition (fun p => w p * E p) * Cycle.rest (dv x) (dv x - dv E) j

def tube (c : P → Chain n) (B α : ℝ) : Set P := {p | ∃ σ, |σ - α| ≤ 1 / 3 ∧ Reaches B (c p) σ}

def HeightLE (B : ℝ) (F : GL (Fin n) 𝔸 → ℂ) : Prop := ∀ ⦃h⦄, F h ≠ 0 → ∃ g k γ, IsSmall B g ∧ h = Chain.join g k * ratGL γ

variable (R) in
def wide : Filter (ι → ℝ) where
  sets := {S | ∃ K : ι → ℝ, Bounded R K ∧ ∀ Q, Bounded R Q → K ≤ Q → Q ∈ S}
  univ_sets := ⟨fun _ => 0, .const _, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨K, b, h⟩ l => ⟨K, b, fun Q x y => l (h Q x y)⟩
  inter_sets := fun ⟨_, b, h⟩ ⟨_, b', h'⟩ => ⟨_, b.max b', fun Q x y => ⟨h Q x (le_sup_left.trans y), h' Q x (le_sup_right.trans y)⟩⟩

instance : (wide R).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨K, b, h⟩ => ⟨K, h K b le_rfl⟩

theorem wide_bounded : ∀ᶠ Q in wide R, Bounded R Q := ⟨fun _ => 0, .const _, fun _ b _ => b⟩

theorem wide_ge {K : ι → ℝ} (b : Bounded R K) : ∀ᶠ Q in wide R, ∀ i, K i ≤ Q i := ⟨K, b, fun _ _ l => l⟩

theorem tendsto_wide {κ : Type} (e : κ → ι) : Tendsto (fun Q k => Q (e k)) (wide R) (wide fun k => R (e k)) := fun _ ⟨_, b, h⟩ =>
  let ⟨M, m, _, l⟩ := b.exists_uniform e; ⟨M, m, fun _ x y => h _ (x.comp e) fun k => (le_abs_self _).trans ((l k).trans (y _))⟩

variable (n R) in
def Cycle.width (B : ι → ℝ) (i : ι) : ℝ := ((n + 2) * big (R i) * big (B i)) ^ (4 * n + 20)

theorem Cycle.bounded_width {B : ι → ℝ} (b : Bounded R B) : Bounded R (width n R B) := by unfold width; bounded

namespace Theory
variable {I : Type} {r : I → ℕ} [Fintype I] [Setting I r P] (𝒯 : Theory R P) (c : ι → P → Chain n)

structure Ready (Q : ι → ℝ) (y : ι → P → ℝ) : Prop where
  isCut : 𝒯.IsCut c Q y
  dirty (i) : ∀ p ∈ 𝒯.good i, Dirty (c i p) (Q i)⁻¹ (y i p)
  ceiling : ∃ Υ, 𝒯.Slim Υ ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ σ, Reaches (Q i) (c i p) σ → y i p - finish (c i p) σ + densityTime (c i p) σ ≤ Υ i p

structure Ends (B α : ι → ℝ) (x E : ι → P → ℝ) : Prop where
  bounded : Bounded R B
  isCut : 𝒯.IsCut c (Cycle.width n R B) x
  slim : 𝒯.Slim E
  eq (i) : ∀ p ∈ 𝒯.good i, ∀ σ, |σ - α i| ≤ 1 / 3 → Reaches (B i) (c i p) σ → x i p = finish (c i p) σ ∧ E i p = densityTime (c i p) σ

structure Weighs (B α : ι → ℝ) (x E : ι → P → ℝ) (F : ι → GL (Fin n) 𝔸 → ℂ) : Prop extends ends : 𝒯.Ends c B α x E where
  weights : Weights R (𝒯.levels c) α F
  height (i) : HeightLE (B i) (F i)

structure Under (α : ι → ℝ) (ϑ : ι → P → ℝ) : Prop where
  slim : 𝒯.Slim ϑ
  le (i) : ∀ p ∈ 𝒯.good i, ∀ σ, |σ - α i| ≤ 1 / 3 → tau p σ ≠ 0 → 2 * ϑ i p ≤ tau p σ

end Theory
end GaussianTensorProducts
