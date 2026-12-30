import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.OpenCell
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentGroup

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open Matrix
export Compare (herm_diagonal disc_diagonal disc_move disc_zero det_herm)
variable {n : ℕ} {R S : Type} [CommRing R] {c : R}

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def head [Zero S] : ∀ {n}, (Fin n → S) → S
  | 0, _ => 0
  | _ + 1, z => z 0

variable (n) in
def aboveEquiv : Fin n ⊕ Above n ≃ Above (n + 1) :=
  .ofBijective (Sum.elim (fun j => ⟨(0, j.succ), j.succ_pos⟩) fun p => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩)
    ⟨by rintro (a | a) (b | b) <;> simp [Subtype.ext_iff, Prod.ext_iff, eq_comm (a := (0 : Fin _))], by
      simp +contextual [Function.Surjective, Fin.forall_fin_succ]⟩

def top (y : Above (n + 1) → S) (j : Fin n) : S := y (aboveEquiv n (.inl j))

def rest (y : Above (n + 1) → S) (p : Above n) : S := y (aboveEquiv n (.inr p))

section
variable (y : Above (n + 1) → R) (i j : Fin n)

@[simp] theorem upper_zero_succ : upper y 0 j.succ = top y j := by simp [upper_apply, top, aboveEquiv]
@[simp] theorem upper_succ_zero : upper y i.succ 0 = 0 := upper_of_lt y i.succ_pos
@[simp] theorem upper_succ_succ : upper y i.succ j.succ = upper (rest y) i j := by simp [upper_apply, rest, aboveEquiv]

theorem simple_eq : simple y = head (top y) + simple (rest y) := by
  simp only [simple, Finset.sum_filter, ← (aboveEquiv n).sum_comp, Fintype.sum_sum_type]
  cases n <;> simp [head, top, rest, aboveEquiv]

theorem head_vecMul (z : Fin n → R) (y) : head (z ᵥ* (upper y).1) = head z := by
  cases n <;> simp [head, vecMul, dotProduct, Fin.sum_univ_succ]

end

def block (p : R) (u : Fin n → Quad c) (Y : Mat n R) : Mat (n + 1) R :=
  of (Fin.cons (Fin.cons p fun j => first (u j)) fun i => Fin.cons (u i).re (Y i))

def outer (u : Fin n → Quad c) : Mat n R := of fun i j => first (star (u i) * u j)

variable (c) in
def dot (X Y : Mat n R) : R := ∑ i, ∑ j, X i j * ((1 + 2 * c) * Y j i - 2 * c * Y i j)

variable (p a : R) (u w : Fin n → Quad c) (X X' Y : Mat n R) (t : Fin n → R) (g : Mat n (Quad c))

theorem herm_injective : Function.Injective (herm (n := n) c) := fun _ _ e => by simpa using congr(Matrix.map $e first)

theorem herm_add : herm c (X + Y) = herm c X + herm c Y := by ext <;> simp [herm, pair]; ring

theorem herm_smul : herm c (p • X) = p • herm c X := by ext <;> simp [herm, pair, mul_sub]

theorem move_add : move g (X + Y) = move g X + move g Y := herm_injective (c := c) (by simp [herm_add, herm_move, mul_add, add_mul])

theorem move_smul : move g (p • X) = p • move g X := herm_injective (c := c) (by simp [herm_smul, herm_move])

theorem move_congr {g g' : Mat n (Quad c)} (e : herm c X * g = herm c X * g') : move g X = move g' X := by
  have := congrArg conjTranspose e
  simp only [conjTranspose_mul, isHermitian_herm] at this
  rw [move, this, mul_assoc, e, move, mul_assoc]

theorem move_scalar (z : Quad c) : move (diagonal fun _ => z) X = z.norm • X := herm_injective (c := c) <| by
  ext <;> simp [herm_move, herm_smul, QuadraticAlgebra.norm_def] <;> ring

theorem herm_outer (i j) : herm c (outer u) i j = star (u i) * u j := by ext <;> simp [herm, outer, pair, first] <;> ring

theorem herm_block : herm c (block p u Y) = of (Fin.cons (Fin.cons (algebraMap R _ p) u) fun i => Fin.cons (star (u i)) (herm c Y i)) := by
  ext i j <;> cases i using Fin.cases <;> cases j using Fin.cases <;> simp [herm, block, pair, first]

theorem move_diagonal (i j) : herm c (move g (diagonal t)) i j = ∑ k, star (g k i) * algebraMap R _ (t k) * g k j := by
  rw [herm_move, herm_diagonal, mul_apply]; simp

@[simp] theorem star_scalar : star (algebraMap R (Quad c) p) = algebraMap R _ p := by ext <;> simp

theorem move_upper (y : Above (n + 1) → Quad c) :
    move (upper y).1 (diagonal (Fin.cons p t)) = block p (p • top y) (move (upper (rest y)).1 (diagonal t) + p • outer (top y)) := by
  refine herm_injective (c := c) (Matrix.ext fun i j => ?_)
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [move_diagonal, herm_block, herm_add, herm_smul, of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, herm_outer] <;>
    simp [Fin.sum_univ_succ, Algebra.smul_def] <;> ring

theorem move_lower (y : Above (n + 1) → Quad c) : move (upper y).1ᴴ (diagonal (Fin.cons a t)) =
    block (a + ∑ j, t j * (top y j).norm) ((fun j => t j • top y j) ᵥ* (upper (rest y)).1ᴴ) (move (upper (rest y)).1ᴴ (diagonal t)) := by
  refine herm_injective (c := c) (Matrix.ext fun i j => ?_)
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [move_diagonal, herm_block, Fin.sum_univ_succ, Algebra.smul_def, vecMul, dotProduct, QuadraticAlgebra.algebraMap_norm_eq_mul_star] <;>
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_eq : dot c X Y = (herm c X * herm c Y).trace.re := by
  change _ = QuadraticAlgebra.reₗ c 1 (∑ i, ∑ j, herm c X i j * herm c Y j i)
  have := Finset.sum_comm (s := .univ) (t := .univ) (f := fun i j => X i j * ((1 + c) * Y j i - c * Y i j))
  rw [← sub_eq_zero] at this ⊢
  simp only [dot, map_sum, ← Finset.sum_sub_distrib] at this ⊢
  convert this using 3; simp [herm, pair]; ring

theorem dot_add : dot c (X + X') Y = dot c X Y + dot c X' Y := by simp [dot_eq, herm_add, add_mul]

theorem dot_smul : dot c (p • X) Y = p * dot c X Y := by simp [dot_eq, herm_smul]

theorem dot_comm : dot c X Y = dot c Y X := by rw [dot_eq, dot_eq, trace_mul_comm]

theorem dot_move : dot c (move g X) Y = dot c X (move gᴴ Y) := by
  simp only [dot_eq, herm_move, mul_assoc, trace_mul_comm gᴴ, conjTranspose_conjTranspose]

theorem dot_block : dot c (block p u X) (block a w Y) = p * a + (u ⬝ᵥ star w).trace + dot c X Y := by
  have : (u ⬝ᵥ star w).trace = ∑ j, (first (u j) * ((1 + 2 * c) * (w j).re - 2 * c * first (w j)) + (u j).re * ((1 + 2 * c) * first (w j) - 2 * c * (w j).re)) :=
    (map_sum ..).trans (Finset.sum_congr rfl fun _ _ => by simp [QuadraticAlgebra.trace_def, first]; ring)
  simp [this, dot, block, Fin.sum_univ_succ, Finset.sum_add_distrib]; ring

theorem dot_outer : dot c (outer u) (move gᴴ (diagonal t)) = ∑ j, t j * ((u ᵥ* g) j).norm := by
  have : move g (outer u) = outer (u ᵥ* g) := herm_injective (c := c) (Matrix.ext fun i j => by
    simp only [herm_move, herm_outer, mul_apply, vecMul, dotProduct, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul, conjTranspose_apply, mul_assoc])
  rw [← dot_move, this, dot_eq]
  exact (map_sum (QuadraticAlgebra.reₗ c 1) ..).trans (Finset.sum_congr rfl fun _ _ => by simp [herm_diagonal, herm_outer, QuadraticAlgebra.norm_def]; ring)

theorem complete_square (p : Rˣ) (b : Fin n → Rˣ) (y z : Fin n → Quad c) :
    ∑ j, (p * b j).1 * (y j + (z j + if j.1 = 0 then algebraMap R _ (p * b j)⁻¹.1 else 0)).norm =
      p * ∑ j, b j * (y j).norm + p * (z ⬝ᵥ star fun j => (b j).1 • y j).trace + p * ∑ j, b j * (z j).norm +
        (head y).trace + (head z).trace + head fun j => (p * b j)⁻¹.1 := by
  have a (j) : (p * b j).1 * (y j + (z j + if j.1 = 0 then algebraMap R _ (p * b j)⁻¹.1 else 0)).norm =
      p * (b j * (y j).norm) + p * (z j * star ((b j).1 • y j)).trace + p * (b j * (z j).norm) +
        if j.1 = 0 then (y j).trace + (z j).trace + (p * b j)⁻¹.1 else 0 := by
    have := (p * b j).mul_inv
    generalize (p * b j)⁻¹.1 = x at this
    split <;> simp [QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def] at this ⊢ <;> grind
  simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, map_sum]
  cases n <;> simp [head, add_assoc]

end RamanujanBound.Change.Lemma
