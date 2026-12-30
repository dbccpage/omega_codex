import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section
namespace RamanujanBound.Change
open Matrix
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev Above (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def upper (y : Above n → R) : GL (Fin n) R :=
  GeneralLinearGroup.mk'' (of fun i j => if l : i < j then y ⟨(i, j), l⟩ else if i = j then 1 else 0) (by
    rw [det_of_isUpperTriangular fun i j (l : j < i) => by simp [l.not_gt, l.ne']]; simp)

theorem upper_apply (y : Above n → R) (i j) : upper y i j = if l : i < j then y ⟨(i, j), l⟩ else if i = j then 1 else 0 := rfl

def lower (y : Above n → R) : GL (Fin n) R :=
  ⟨(upper y).1ᵀ, (upper y)⁻¹.1ᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one], by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩

theorem coe_lower (y : Above n → R) : (lower y).1 = (upper y).1ᵀ := rfl

def simple (y : Above n → R) : R := ∑ p : Above n with p.1.1.1 + 1 = p.1.2.1, y p

theorem map_upper (f : R →+* S) (y : Above n → R) : GeneralLinearGroup.map f (upper y) = upper fun p => f (y p) := by
  ext i j
  simp only [GeneralLinearGroup.map_apply, upper_apply]
  split_ifs <;> simp

theorem map_lower (f : R →+* S) (y : Above n → R) : GeneralLinearGroup.map f (lower y) = lower fun p => f (y p) := by
  ext i j
  exact congr($(map_upper f y) j i)

theorem map_simple (f : R →+* S) (y : Above n → R) : f (simple y) = simple fun p => f (y p) := map_sum ..

def Regular (X : Matrix (Fin n) (Fin n) R) : Prop := ∀ k (l : k ≤ n), (X.submatrix (Fin.castLE l) (Fin.castLE l)).det ≠ 0

abbrev Quad (c : R) := QuadraticAlgebra R c 1

variable (c : R)

def pair (a b : R) : Quad c := ⟨b, a - b⟩

def herm (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (Quad c) := of fun i j => pair c (X i j) (X j i)

def disc (X : Matrix (Fin n) (Fin n) R) : R := (herm c X).det.re

variable {c}

def first (z : Quad c) : R := z.re + z.im

def move (g : Matrix (Fin n) (Fin n) (Quad c)) (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := (gᴴ * herm c X * g).map first

variable (g g' : Matrix (Fin n) (Fin n) (Quad c)) (X : Matrix (Fin n) (Fin n) R)

@[simp] theorem first_pair (a b : R) : first (pair c a b) = a := by simp [first, pair]
@[simp] theorem re_pair (a b : R) : (pair c a b).re = b := rfl
@[simp] theorem pair_first (z : Quad c) : pair c (first z) z.re = z := by ext <;> simp [first, pair]
@[simp] theorem star_pair (a b : R) : star (pair c a b) = pair c b a := by ext <;> simp [pair]
@[simp] theorem first_star (z : Quad c) : first (star z) = z.re := by simp [first]
@[simp] theorem first_herm : (herm c X).map first = X := by ext; simp [herm]

theorem isHermitian_herm : (herm c X)ᴴ = herm c X := by ext : 1; simp [herm]

theorem herm_first {x : Matrix (Fin n) (Fin n) (Quad c)} (h : xᴴ = x) : herm c (x.map first) = x := by
  ext i j : 1
  simp only [herm, of_apply, map_apply]
  rw [← congr($h j i)]; simp

theorem herm_move : herm c (move g X) = gᴴ * herm c X * g := herm_first (by simp [isHermitian_herm, mul_assoc])

@[simp] theorem move_one : move (c := c) 1 X = X := by simp [move]

theorem move_mul : move (g * g') X = move g' (move g X) := by
  rw [move, move, herm_move]; simp [mul_assoc]

theorem move_zero (g : Matrix (Fin n) (Fin n) (Quad (0 : R))) : move g X = (g.map (·.re))ᵀ * X * g.map first := by
  let f : Quad (0 : R) →+* R := ⟨⟨⟨first, by simp [first, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩, fun _ _ => by simp [first]; ring⟩,
    by simp [first], fun _ _ => by simp [first]; ring⟩
  change (gᴴ * herm 0 X * g).map f = _
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 2
  · ext; simp [f]
  · exact first_herm X

end RamanujanBound.Change
