import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Taylor

noncomputable section

namespace SteinbergRankThree.Coordinates
open Half
open scoped NNReal

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {P J : Type} [Leaf P]

def jetsAt (z ζ : Fin 3 → F) (m : ℕ) (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) : Matrix (Fin 3 →₀ ℕ) (Fin 3 → ℕ) F :=
  .of fun α k => (shifted (site z a + ζ) (binom₃ z m k)).coeff α

def cube (d : ℕ) : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => .range d

omit [Datum] in
@[simp] theorem mem_cube {d k} : k ∈ cube d ↔ ∀ j, k j < d := by simp [cube]

structure ZeroJet (𝕜 : Coef) (y : P) (t : ℝ) (f : P → Cl) : Prop where
  isFn : IsFn 𝕜 f
  coeff (α : Var P →₀ ℕ) : α.degree < t → MvPowerSeries.coeff α (taylor y f) = 0

structure Substitution (𝕜 : Coef) (y : P) (r : ℝ≥0) (C : ℝ) (m : ℕ) (Z Z' : P → Hs) (ζ ζ' : J → P → Fin 3 → Cl) where
  map : P → Matrix (Fin 3 → ℕ) (Fin 3 → ℕ) Cl
  isFn_map (l k) : IsFn 𝕜 (map · l k)
  map_self : map y = 1
  map_le (d : ℕ) : ∀ x ∈ disc y r, ∀ l ∈ cube (d * ℓ ^ (3 * m)), ∀ k ∈ cube (d * ℓ ^ (3 * m)), ‖map x l k‖ ≤ Real.exp (C * (m + d))
  map_zero (n d : ℕ) : ∀ k ∈ cube d, ∀ l ∉ cube (d + n * ℓ ^ (3 * m)), ZeroJet 𝕜 y n (map · l k)
  inv (n : ℕ) : P → Matrix (Fin 3 → ℕ) (Fin 3 → ℕ) Cl
  isFn_inv (n k l) : IsFn 𝕜 (inv n · k l)
  inv_le (n d : ℕ) : ∀ x ∈ disc y r, ∀ k ∈ cube (d * ℓ ^ (3 * m)), ∀ l ∈ cube (d * ℓ ^ (3 * m)), ‖inv n x k l‖ ≤ Real.exp (C * (m + d))
  inv_map {n d e : ℕ} (h : d + n * ℓ ^ (3 * m) ≤ e) (k') : ∀ k ∈ cube d,
    ZeroJet 𝕜 y n fun x => ∑ l ∈ cube e, inv n x k' l * map x l k - (1 : Matrix _ _ Cl) k' k
  change (j : J) (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) : P → Matrix (Fin 3 →₀ ℕ) (Fin 3 →₀ ℕ) Cl
  isFn_change (j a α β) : IsFn 𝕜 (change j a · α β)
  change_self (j a) : change j a y = 1
  change_le (j α β) : ∀ a ∈ matricesWithRowsInSubgroup m, ∀ x ∈ disc y r, ‖change j a x α β‖ ≤ 1
  change_zero (j a) {n : ℕ} {α β : Fin 3 →₀ ℕ} : α.degree + n ≤ β.degree → ZeroJet 𝕜 y n (change j a · α β)
  comm (j a) {n d e : ℕ} (h : d + n * ℓ ^ (3 * m) ≤ e) {α : Fin 3 →₀ ℕ} {s : Finset (Fin 3 →₀ ℕ)} :
    (∀ β : Fin 3 →₀ ℕ, β.degree < α.degree + n → β ∈ s) → ∀ k ∈ cube d, ZeroJet 𝕜 y n fun x =>
      ∑ l ∈ cube e, jetsAt (Z' x).vec (ζ' j x) m a α l * map x l k - ∑ β ∈ s, change j a x α β * jetsAt (Z x).vec (ζ j x) m a β k

end SteinbergRankThree.Coordinates
