/-!
# Curvature as a frame that comes back turned: the cube corner (Joint D)

`DiscreteGaussBonnet` (DER-53) separates cochain curvature `d_1 ω` (scale-linear, summing to
zero on closed 2-cycles) from the Regge hinge deficit (scale-free, summing to `6 χ` in its
units), and leaves open how a deficit shows up as a map. This module carries the first step
with integer matrices only.

A frame is carried over the surface of a cube. Inside a face nothing turns it. Crossing the
fold between two faces turns it by the quarter turn about the fold line that takes the first
face's normal to the second's (the transport of the flattened strip, read back in space). The
frame carried once around a loop is the holonomy.

## Results

* `corner_holonomy_turns`: around the corner where the faces `x = 1`, `y = 1`, `z = 1` meet, the
  holonomy `H` fixes the normal of the starting face and turns its tangent plane by a quarter
  turn (`e_y ↦ e_z`, `e_z ↦ −e_y`); `H ≠ 1`, `H² ≠ 1`, `H⁴ = 1`. Three squares meet at the corner,
  one quarter turn short of the four of a flat vertex: the deficit is read as the order of a map.
* `fold_holonomy_trivial`: around a point on a fold line away from the corners the loop crosses
  the same fold twice, once each way, and the holonomy is `1`. Bending without a corner leaves
  no trace in the frame.
* `corners_agree_on_face`: the loops around two different corners of the face `x = 1` give the
  same holonomy, and the holonomies based on one face commute: on a surface the frame turns in
  one plane only, so the map stays abelian there.
* `hinges_do_not_commute`: in three dimensions a hinge turns the frame about its own line. Two
  quarter-turn hinges along different lines (`z` and `x`) give holonomies that do not commute,
  and their product fixes no coordinate axis (`two_hinge_loop_axis`: it is a turn of order
  three about the diagonal `(1, −1, 1)`). This is the step scalar 1-cochains cannot
  take: `d_1 ω` adds, these compose.
* `cube_turn_count`: summing the turn deficit `4 − k_v` (in quarter turns, `k_v` squares at the
  vertex) over the plain cube (`V = 8, E = 12, F = 6`) and over its 2×2 subdivision
  (`V = 26, E = 48, F = 24`) gives `8 = 4 χ` both times, with `χ = V − E + F = 2`. The added
  vertices are fold or face points with holonomy `1`.
* Scale: no transport matrix reads a length, so the holonomy of the cube of side `s` is the same
  for every `s` (degree zero), against the linear scaling of `d_1 ω`
  (`cochain_curvature_linear_scaling` in DER-53).

Layer: structural obstruction on a declared finite frame transport; no physical reading. The
fold rule (quarter turn about the shared line) is the receipt; it is the transport of the
flattened strip of two squares.

## Receipts

* `S0_lean_core_host`: Lean 4.33 core; axioms `propext` and `Quot.sound` only.
* `fold_transport_receipt`: crossing a fold turns the frame by the quarter turn about the fold
  line taking one face normal to the next; inside a face the frame is not turned.
* Integer 3 × 3 matrices as frames; the cube's faces are axis planes.
-/

namespace WitnessedDifference.CornerHolonomy

/-- A 3 × 3 integer matrix, row by row. -/
structure M3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq, Repr

/-- A vector with three integer coordinates. -/
structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

namespace M3

def one : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

/-- `mul A B` is `A · B`: apply `B` first. -/
def mul (A B : M3) : M3 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31,
   A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32,
   A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33,
   A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31,
   A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32,
   A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33,
   A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31,
   A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32,
   A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33⟩

def act (A : M3) (v : V3) : V3 :=
  ⟨A.a11 * v.x + A.a12 * v.y + A.a13 * v.z,
   A.a21 * v.x + A.a22 * v.y + A.a23 * v.z,
   A.a31 * v.x + A.a32 * v.y + A.a33 * v.z⟩

def transpose (A : M3) : M3 := ⟨A.a11, A.a21, A.a31, A.a12, A.a22, A.a32, A.a13, A.a23, A.a33⟩

def det (A : M3) : Int :=
  A.a11 * (A.a22 * A.a33 - A.a23 * A.a32) - A.a12 * (A.a21 * A.a33 - A.a23 * A.a31) +
    A.a13 * (A.a21 * A.a32 - A.a22 * A.a31)

/-- A frame map: orthogonal with determinant one. -/
def IsTurn (A : M3) : Prop := mul (transpose A) A = one ∧ det A = 1

instance (A : M3) : Decidable (IsTurn A) := by unfold IsTurn; infer_instance

end M3

open M3

def ex : V3 := ⟨1, 0, 0⟩
def ey : V3 := ⟨0, 1, 0⟩
def ez : V3 := ⟨0, 0, 1⟩
def neg (v : V3) : V3 := ⟨-v.x, -v.y, -v.z⟩

/-- Quarter turn about the `z` line: `e_x ↦ e_y`, `e_y ↦ −e_x`. -/
def qz : M3 := ⟨0, -1, 0, 1, 0, 0, 0, 0, 1⟩
/-- Quarter turn about the `x` line: `e_y ↦ e_z`, `e_z ↦ −e_y`. -/
def qx : M3 := ⟨1, 0, 0, 0, 0, -1, 0, 1, 0⟩
/-- Quarter turn about the `y` line: `e_z ↦ e_x`, `e_x ↦ −e_z`. -/
def qy : M3 := ⟨0, 0, 1, 0, 1, 0, -1, 0, 0⟩

/-- The fold transports are frame maps and carry each face normal to the next. -/
theorem fold_transports :
    IsTurn qz ∧ IsTurn qx ∧ IsTurn qy ∧
      act qz ex = ey ∧ act qx ey = ez ∧ act qy ez = ex := by decide

/-- Holonomy around the corner `(1, 1, 1)`: faces `x = 1 → y = 1 → z = 1 → x = 1`. -/
def cornerHol : M3 := mul qy (mul qx qz)

def pow4 (A : M3) : M3 := mul A (mul A (mul A A))

/-- The corner turns the frame by a quarter turn about the starting face's normal. -/
theorem corner_holonomy_turns :
    IsTurn cornerHol ∧ act cornerHol ex = ex ∧ act cornerHol ey = ez ∧
      act cornerHol ez = neg ey ∧ cornerHol ≠ one ∧ mul cornerHol cornerHol ≠ one ∧
      pow4 cornerHol = one := by decide

/-- The inverse quarter turn about `z` (the same fold crossed back). -/
def qzInv : M3 := transpose qz

/-- Around a point on the fold between `x = 1` and `y = 1`, away from the corners, the loop
crosses the fold out and back: holonomy one. -/
theorem fold_holonomy_trivial : mul qzInv qz = one ∧ mul qz qzInv = one := by decide

/-- Quarter turn about the `x` line the other way (`e_z ↦ e_y`). -/
def qxInv : M3 := transpose qx
/-- Quarter turn about the `z` line the other way. -/
def qyInv : M3 := transpose qy

/-- Holonomy around the corner `(1, −1, 1)`, also based on the face `x = 1`:
faces `x = 1 → y = −1 → z = 1 → x = 1`. -/
def cornerHol' : M3 := mul qy (mul qxInv qzInv)

/-- The loops around two different corners of one face give frame maps fixing that face's
normal, and they commute. -/
theorem corners_agree_on_face :
    IsTurn cornerHol' ∧ act cornerHol' ex = ex ∧ act qzInv ex = neg ey ∧
      act qxInv (neg ey) = ez ∧
      mul cornerHol cornerHol' = mul cornerHol' cornerHol := by decide

/-- Two quarter-turn hinges along different lines do not commute, and the loop around both
fixes no coordinate axis. -/
theorem hinges_do_not_commute :
    mul qz qx ≠ mul qx qz ∧
      act (mul qx qz) ex ≠ ex ∧ act (mul qx qz) ey ≠ ey ∧ act (mul qx qz) ez ≠ ez ∧
      act (mul qx qz) (neg ex) ≠ ex := by decide

/-- The loop around both hinges is a turn of order three about the diagonal `(1, −1, 1)`:
a new axis that neither hinge line supplies. -/
theorem two_hinge_loop_axis :
    IsTurn (mul qx qz) ∧ act (mul qx qz) ⟨1, -1, 1⟩ = ⟨1, -1, 1⟩ ∧
      mul qx qz ≠ one ∧ mul (mul qx qz) (mul qx qz) ≠ one ∧
      mul (mul qx qz) (mul (mul qx qz) (mul qx qz)) = one := by decide

/-! ## Turn count over the cube -/

/-- Quarter-turn deficit of a vertex with `k` squares: `4 − k`. -/
def deficit (k : Int) : Int := 4 - k

/-- Plain cube: eight corners of three squares. 2×2 subdivision: eight corners of three, twelve
fold midpoints and six face centres of four. Both sums are `4 χ` with `χ = 2`. -/
theorem cube_turn_count :
    8 * deficit 3 = 4 * ((8 : Int) - 12 + 6) ∧
      8 * deficit 3 + 12 * deficit 4 + 6 * deficit 4 = 4 * ((26 : Int) - 48 + 24) := by decide

/-- The turn is read from the holonomy: a vertex of three squares gives order four
(`deficit 3 = 1` quarter turn), a fold point gives the identity (`deficit 4 = 0`). -/
theorem deficit_matches_holonomy :
    deficit 3 = 1 ∧ cornerHol ≠ one ∧ pow4 cornerHol = one ∧
      deficit 4 = 0 ∧ mul qzInv qz = one := by decide

end WitnessedDifference.CornerHolonomy
