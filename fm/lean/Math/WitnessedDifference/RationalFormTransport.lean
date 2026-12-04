import WitnessedDifference.FiniteHermitianization
import WitnessedDifference.ComponentQuantum

/-!
DER-9164. A rational transport that preserves a rational positive-definite
form, and the square criterion for realizing that form in standard rational
Euclidean coordinates. The scalar is the existing constructive rational
quotient `FiniteHermitianization.Q`. The form, the transport and the meaning
of "coordinates" are supplied; no phase, probability rule or physical
carrier is derived.
-/
namespace WitnessedDifference.RationalFormTransport
open FiniteHermitianization

abbrev Scalar := FiniteHermitianization.Q

/-- A 2x2 rational matrix [[a,b],[c,d]]. -/
structure Mat where
  a : Scalar
  b : Scalar
  c : Scalar
  d : Scalar

theorem mat_ext {M N : Mat} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c)
    (hd : M.d = N.d) : M = N := by
  cases M; cases N; cases ha; cases hb; cases hc; cases hd; rfl

def mul (M N : Mat) : Mat :=
  ⟨M.a*N.a + M.b*N.c, M.a*N.b + M.b*N.d, M.c*N.a + M.d*N.c, M.c*N.b + M.d*N.d⟩
def transpose (M : Mat) : Mat := ⟨M.a, M.c, M.b, M.d⟩
def det (M : Mat) : Scalar := M.a*M.d - M.b*M.c
def id2 : Mat := ⟨1, 0, 0, 1⟩
def negId : Mat := ⟨-1, 0, 0, -1⟩

/-- The supplied form H = [[1,c],[c,1]]. -/
def form (c : Scalar) : Mat := ⟨1, c, c, 1⟩
/-- The supplied transport T = [[0,-1],[1,2c]]. -/
def transport (c : Scalar) : Mat := ⟨0, -1, 1, 2*c⟩
/-- Its quadratic value x^T H x on a rational vector. -/
def quad (c x y : Scalar) : Scalar := x*x + 2*c*x*y + y*y

/-! ## Order lemmas on the constructive rationals -/

theorem sq_nonneg (x : Scalar) : 0 ≤ x*x := by
  induction x using Quotient.ind with
  | _ a =>
    change 0 * (a.den * a.den) ≤ (a.num * a.num) * 1
    have h := int_sq_nonneg a.num
    have h0 : 0 * (a.den * a.den) = 0 := Int.zero_mul _
    omega

theorem sq_pos {x : Scalar} (hx : x ≠ 0) : 0 < x*x :=
  Q.pos_of_nonneg_of_ne_zero (sq_nonneg x) (Q.mul_ne_zero hx hx)

theorem pos_add_nonneg {a b : Scalar} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den < a.num * 1 at ha
      change 0 * b.den ≤ b.num * 1 at hb
      change 0 * (a.den * b.den) < (a.num * b.den + b.num * a.den) * 1
      have h1 : 0 < a.num * b.den := Int.mul_pos (by omega) b.den_pos
      have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (Int.le_of_lt a.den_pos)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem le_of_lt {a b : Scalar} (h : a < b) : a ≤ b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change a.num * b.den < b.num * a.den at h
      change a.num * b.den ≤ b.num * a.den
      omega

/-- `0 < 1 - c*c` read from `c*c < 1`. -/
theorem gap_pos {c : Scalar} (h : c*c < 1) : 0 < 1 - c*c := by
  have h' := (Q.le_iff_sub_nonneg (c*c) 1).mp (le_of_lt h)
  refine Q.pos_of_nonneg_of_ne_zero h' ?_
  intro hz
  have he := Q.eq_of_sub_eq_zero hz
  exact Q.ne_of_gt h he

/-! ## (a) Positivity and invariance -/

theorem quad_split (c x y : Scalar) :
    quad c x y = (x + c*y)*(x + c*y) + (1 - c*c)*(y*y) := by
  unfold quad; rat_ring

/-- For `c*c < 1` the form is positive definite. -/
theorem form_positive_definite (c x y : Scalar) (hc : c*c < 1) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < quad c x y := by
  rw [quad_split]
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h | h
      · exact h
      · exact absurd rfl h
    have e : (x + c*0)*(x + c*0) + (1 - c*c)*(0*0) = x*x := by rat_ring
    rw [e]; exact sq_pos hx
  · have h2 : 0 < (1 - c*c)*(y*y) := Q.mul_pos (gap_pos hc) (sq_pos hy)
    have e : (x + c*y)*(x + c*y) + (1 - c*c)*(y*y) =
        (1 - c*c)*(y*y) + (x + c*y)*(x + c*y) := Q.add_comm _ _
    rw [e]
    exact pos_add_nonneg h2 (sq_nonneg _)

/-- T^T H T = H, for every rational c. -/
theorem transport_preserves_form (c : Scalar) :
    mul (mul (transpose (transport c)) (form c)) (transport c) = form c := by
  apply mat_ext <;> dsimp [mul, transpose, transport, form] <;> rat_ring

/-- Cayley-Hamilton: T^2 = 2c T - I. -/
theorem transport_square (c : Scalar) :
    mul (transport c) (transport c) = ⟨-1, -(2*c), 2*c, 2*c*(2*c) - 1⟩ := by
  apply mat_ext <;> dsimp [mul, transport] <;> rat_ring

theorem transport_det (c : Scalar) : det (transport c) = 1 := by
  dsimp [det, transport]; rat_ring

/-! ## (b) The square criterion -/

/-- S^T S = H for a rational S. -/
def Realizes (c : Scalar) (S : Mat) : Prop := mul (transpose S) S = form c

/-- Lagrange: det(S)^2 = det(S^T S). -/
theorem det_sq_gram (S : Mat) : det S * det S = det (mul (transpose S) S) := by
  dsimp [det, mul, transpose]; rat_ring

def triangular (c s : Scalar) : Mat := ⟨1, c, 0, s⟩
def rotation (c s : Scalar) : Mat := ⟨c, -s, s, c⟩

theorem triangular_realizes (c s : Scalar) (h : s*s = 1 - c*c) :
    Realizes c (triangular c s) := by
  unfold Realizes
  apply mat_ext <;> dsimp [mul, transpose, triangular, form]
  · rat_ring
  · rat_ring
  · rat_ring
  · calc c*c + s*s = c*c + (1 - c*c) := by rw [h]
      _ = 1 := by rat_ring

/-- A rational realization exists exactly when 1 - c^2 is a rational square. -/
theorem realization_iff_square (c : Scalar) :
    (∃ S, Realizes c S) ↔ ∃ s : Scalar, s*s = 1 - c*c := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨det S, ?_⟩
    rw [det_sq_gram, hS]
    dsimp [det, form]; rat_ring
  · rintro ⟨s, hs⟩
    exact ⟨triangular c s, triangular_realizes c s hs⟩

/-- In the square case the realization carries T to the rational rotation (c,s):
    S T = R S. -/
theorem triangular_intertwines (c s : Scalar) (h : s*s = 1 - c*c) :
    mul (triangular c s) (transport c) = mul (rotation c s) (triangular c s) := by
  apply mat_ext <;> dsimp [mul, triangular, transport, rotation]
  · rat_ring
  · calc 1 * -1 + c * (2 * c) = (c*c - (1 - c*c)) := by rat_ring
      _ = c * c + -s * s := by rw [← h]; rat_ring
  · rat_ring
  · rat_ring

/-- A rotation-shaped rational matrix [[c,-b],[b,c]] with determinant 1 has
    b^2 = 1 - c^2, so a rational orthogonal image of T needs the square. -/
theorem orthogonal_shape_forces_square (c b : Scalar) (hdet : det (rotation c b) = 1) :
    b*b = 1 - c*c := by
  dsimp [det, rotation] at hdet
  have e : b*b = (c*c - -b*b) - c*c := by rat_ring
  rw [e, hdet]

/-! ## (c) The obstruction at c = 1/2 -/

theorem no_rational_root_three_quarters : ¬ ∃ s : Scalar, s*s = 3/4 := by
  rintro ⟨s, hs⟩
  have h4 : s*s*4 = 3 := by
    rw [hs]
    exact Q.div_mul_cancel (by decide)
  induction s using Quotient.ind with
  | _ a =>
    have he := Quotient.exact h4
    change (a.num * a.num * 4) * 1 = 3 * (a.den * a.den * 1) at he
    have he' : (a.num * a.num) * 4 = 3 * (a.den * a.den) := by
      rw [Int.mul_one, Int.mul_one] at he; exact he
    clear he
    have he := he'
    have hd := a.den_pos
    have hn : (a.num.natAbs * a.num.natAbs : Nat) * 4 = 3 * (a.den.natAbs * a.den.natAbs) := by
      have h1 := congrArg Int.natAbs he
      simpa [Int.natAbs_mul] using h1
    have key : 3 * (a.den.natAbs * a.den.natAbs + 0 * 0) =
        (2 * a.num.natAbs) * (2 * a.num.natAbs) := by
      have : (2 * a.num.natAbs) * (2 * a.num.natAbs) = (a.num.natAbs * a.num.natAbs) * 4 := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [this, hn]; simp
    obtain ⟨h0, _, _⟩ := ComponentQuantum.mod_three_descent _ _ _ key
    omega

/-- At c = 1/2 no rational S has S^T S = H. -/
theorem half_has_no_realization : ¬ ∃ S, Realizes (1/2) S := by
  rw [realization_iff_square]
  rintro ⟨s, hs⟩
  apply no_rational_root_three_quarters
  exact ⟨s, by rw [hs]; decide⟩

/-- At c = 1/2 the transport is an integer matrix with T^3 = -I. -/
theorem half_transport_cube :
    mul (mul (transport (1/2)) (transport (1/2))) (transport (1/2)) = negId := by
  apply mat_ext <;> decide

/-- Its readings x^T H T^n e1 stay rational at every n: the first column of
    T^n obeys the recurrence u(n+1) = 2c u(n) - u(n-1). -/
theorem transport_recurrence (c : Scalar) (M : Mat) :
    mul (mul M (transport c)) (transport c) =
      ⟨2*c*(mul M (transport c)).a - M.a, 2*c*(mul M (transport c)).b - M.b,
       2*c*(mul M (transport c)).c - M.c, 2*c*(mul M (transport c)).d - M.d⟩ := by
  apply mat_ext <;> dsimp [mul, transport] <;> rat_ring

/-- c = 3/5 is a square case: S realizes H and conjugates T to the
    DER-9162 rotation (3/5, 4/5). -/
theorem three_fifths_square_case :
    Realizes (3/5) (triangular (3/5) (4/5)) ∧
    mul (triangular (3/5) (4/5)) (transport (3/5)) =
      mul (rotation (3/5) (4/5)) (triangular (3/5) (4/5)) :=
  ⟨triangular_realizes _ _ (by decide), triangular_intertwines _ _ (by decide)⟩

#print axioms sq_nonneg
#print axioms le_of_lt
#print axioms sq_pos
#print axioms pos_add_nonneg
#print axioms gap_pos
#print axioms quad_split
#print axioms form_positive_definite
#print axioms transport_preserves_form
#print axioms transport_square
#print axioms transport_det
#print axioms det_sq_gram
#print axioms triangular_realizes
#print axioms realization_iff_square
#print axioms triangular_intertwines
#print axioms orthogonal_shape_forces_square
#print axioms no_rational_root_three_quarters
#print axioms half_has_no_realization
#print axioms half_transport_cube
#print axioms transport_recurrence
#print axioms three_fifths_square_case

end WitnessedDifference.RationalFormTransport
