import WitnessedDifference.RationalCircleSquares
import ProjectionObstruction.Curvature.SU2Curvature

/-!
# Rational rotation groups

Core-only reconstruction from the statements of these read-only sources (no proof text is
copied; the cited sources are Rust, so every route here is new):

* PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120:
  `code/rust/core_lie_theory/src/cayley.rs` (`cayley_transform`, `cayley_inverse`,
  `compose_steps`, `compose_circle_parameters`, `compactified_circle_composition`),
  `code/rust/core_lie_theory/src/su2.rs` (`rotation_of_quaternion`, `rodrigues_quaternion`,
  `spin_lift`, `binary_tetrahedral_group`), `code/rust/core_lie_theory/src/su2_matrix.rs`
  (`unit_quaternion_matrix`, `adjoint_su2`), `code/rust/core_lie_theory/src/lorentz.rs`
  (`boost`, `polar_decompose`, `perpendicular_wigner_cosine`, `collinear_power_entries`),
  `code/rust/core_lie_theory/src/lie_algebra.rs` (`verify_jacobi`,
  `adjoint_is_representation`, `killing_form`), and the tests
  `code/rust/tests/core_lie_theory/cayley.rs`, `code/rust/tests/core_lie_theory/su2.rs`,
  `code/rust/tests/core_lie_theory/lorentz.rs`,
  `code/rust/tests/core_lie_theory/boost_composition_tests.rs`,
  `code/rust/tests/core_lie_theory/lie_algebra.rs`,
  `code/rust/tests/core_quantum_physics/representation/spinor_structure_admission.rs` and
  `code/rust/tests/core_quantum_physics/representation/dirac_equation_admission.rs`.
* TFQM at revision 127b1519ded2786543d727ecb666dcdf079c1795:
  `code/rust/src/lie_theory/su2.rs` (the same quaternion cover and spinor norm, without tests).

Layer: formal distinction and structural obstruction over `Z`, `Z[i]` and `Q(i)`, with every
rational matrix cleared to an integer matrix and a stated denominator. The companion
`scripts/check_rational_rotation_groups.py` is an operational specification (exact decisions
with re-checked certificates). No performed witnessing and no physical reading: the boosts are
rational matrices preserving `diag(1, -1, -1)`, not statements about moving bodies.

Statements (carriers first; then one section per topic, each depending only on the carriers).

* Plane Cayley chart. `cayley_plane`: `(m I + k J) C = (m^2 + k^2)(m I - k J)` for the chart
  numerator `C = (m^2 - k^2) I - 2 m k J`, the cleared form of
  `C_tau(J) = (I - tau J)(I + tau J)^(-1)`, `tau = k / m`; `chart_pythagorean`,
  `chart_orthogonal`. `chart_onto`: every rational circle point `(x, y)/z` other than
  `(-1, 0)` is the chart point of `(m, k) = (z + x, y)`; `chart_misses_minus_one`: no chart
  point with `m != 0` is `-1`. `tangent_addition`: chart rotations compose by
  `(s + t)/(1 - s t)`; `compose_to_minus_one`: at `s t = 1` the product is `-I`, the point at
  infinity of the compactified chart.
* The adjoint cover. `rod q` is the integral Euler-Rodrigues matrix `M(q)`, the rotation being
  `M(q)/N(q)`. `normSq_mul` (Euler's four-square identity `four_squares_mul` of
  `RationalCircleSquares`), `rod_mul` (`M(ab) = M(a) M(b)`, eight integer variables),
  `rod_orthogonal`, `rod_det` (`det M(q) = N(q)^3`, so `M(q)/N(q)` is in `SO(3, Q)`),
  `rod_neg`, `rod_scale`, `rod_kernel` (`M(q) = N(q) I` exactly for real `q`: kernel `+-1` on
  unit quaternions), `rod_two_one` (cosine `3/5`, sine `4/5` about `x`),
  `cayley_quaternion_chart` (the Cayley chart of `[v]_x` is the quaternion chart
  `(1, -tau v)`).
* Pauli model `U(q) = a I - i (b X + c Y + d Z)`: `pauli_mul`, `pauli_unitary`,
  `pauli_adjoint` (`Tr(sigma_j U sigma_k U^dagger) = 2 M(q)_jk`).
* Rational boosts. `boosts_lorentz`, `boost_product_trace` (trace `65/16`),
  `thomas_wigner_polar` (`b1 b2 = B diag(1, R)` with `R` of cosine `40/41`, sine `-9/41`),
  `thomas_wigner_cosine`; `thomas_wigner_infinite_order` (`(41 R)^n != 41^n I` for `n > 0`, by
  the multiplicative map `a + b i -> a - 9 b (mod 41)`, which sends `40 - 9i` to `39`) and
  `wigner_phase_infinite_order` (the same for `(40 - 9i)/41` by `circle_torsion` of
  `RationalCircleSquares`); `boost_power_closed_form` (`gamma_k = (4^k + 1)/2^(k + 1)`) and
  `boost_infinite_order`.
* Lie algebras by structure constants. `ad_defect_eq_neg_jacobi` and `jacobi_iff_ad_rep`: for
  an antisymmetric table in any dimension, Jacobi holds exactly when `ad` is a representation;
  `sl2_tables` (Killing form `[[8, 0, 0], [0, 0, 4], [0, 4, 0]]`, determinant `-128`),
  `so3_tables` (`-2 I`), `heisenberg_tables` (`0`), `notLie_fails` (the antisymmetric table
  `[e0, e1] = e1`, `[e1, e2] = e2` fails Jacobi and the representation test).
* The binary tetrahedral group, scaled by 2 to integer quaternions of norm 4: `t2_group` (24
  elements, closed, exact halving), `t2_order_census` (`{1: 1, 2: 1, 3: 8, 4: 6, 6: 8}`),
  `q8_subgroup`, `t2_two_lifts` (each of the 12 image rotations has exactly the lifts `+-q`),
  `t2_unique_involution`, `a4_three_involutions`, and `t2_no_section`: no map from rotations to
  `2T` lifts the image and is multiplicative on it, so `2T -> A4` does not split.

Admissions, by name: the Lean 4.33 core host (`propext`, `Quot.sound`); the integer
quaternions `Quat` of `ProjectionObstruction.Curvature.SU2Curvature` with its Hamilton product;
`GaussInt` of `ClassicalCorner`; `GaussianRat` and the `int_ring` tactic of
`FiniteHermitianization`; `zpow`, `gpow`, `circle_torsion` and `four_squares_mul` of
`RationalCircleSquares`; cleared denominators, so every statement is about rational data only.

Not claimed: the Cayley chart of `so(n)` for `n > 3` and the general one-generator law
`K = (s + t) X (I + s t X^2)^(-1)` (Python fixtures only); the spinor-norm criterion for
lifting a rational rotation to a rational unit quaternion, the 12/12 octahedral split and the
boost spin lifts (Python only); the Thomas-Wigner census and the Chevalley-Eilenberg Betti
numbers (Python only); real or complex numbers, the Lie groups `SU(2)`, `SO(3)` or
`SO+(1, 2)` as topological groups, the exponential map, and any statement about physical
rotations or relativistic kinematics.
-/

namespace WitnessedDifference.RationalRotationGroups

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ClassicalCorner (GaussInt GaussInt.mul GaussInt.norm)
open WitnessedDifference.RationalCircleSquares (zpow gpow circle_torsion four_squares_mul)
open ProjectionObstruction.Curvature (Quat)

set_option linter.unusedSimpArgs false

/-! ## Carriers: integer matrices, the Euler-Rodrigues map and the Pauli model -/

/-- A `2 x 2` integer matrix `[[a, b], [c, d]]`. -/
@[ext] structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace M2

def mul (A B : M2) : M2 :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d, A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

def transpose (A : M2) : M2 := ⟨A.a, A.c, A.b, A.d⟩

/-- `s I`. -/
def scal (s : Int) : M2 := ⟨s, 0, 0, s⟩

def smul (s : Int) (A : M2) : M2 := ⟨s * A.a, s * A.b, s * A.c, s * A.d⟩

def pow (A : M2) : Nat → M2
  | 0 => scal 1
  | n + 1 => mul (pow A n) A

/-- The rotation-type matrix `[[re, -im], [im, re]]` of a Gaussian integer. -/
def ofGauss (z : GaussInt) : M2 := ⟨z.re, -z.im, z.im, z.re⟩

end M2

/-- A `3 x 3` integer matrix, row by row. -/
@[ext] structure M3 where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr

namespace M3

def mul (A B : M3) : M3 where
  a00 := A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20
  a01 := A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21
  a02 := A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22
  a10 := A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20
  a11 := A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21
  a12 := A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22
  a20 := A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20
  a21 := A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21
  a22 := A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22

def transpose (A : M3) : M3 := ⟨A.a00, A.a10, A.a20, A.a01, A.a11, A.a21, A.a02, A.a12, A.a22⟩

/-- `s I`. -/
def scal (s : Int) : M3 := ⟨s, 0, 0, 0, s, 0, 0, 0, s⟩

def smul (s : Int) (A : M3) : M3 :=
  ⟨s * A.a00, s * A.a01, s * A.a02, s * A.a10, s * A.a11, s * A.a12, s * A.a20, s * A.a21,
    s * A.a22⟩

def det (A : M3) : Int :=
  A.a00 * (A.a11 * A.a22 - A.a12 * A.a21) - A.a01 * (A.a10 * A.a22 - A.a12 * A.a20) +
    A.a02 * (A.a10 * A.a21 - A.a11 * A.a20)

def trace (A : M3) : Int := A.a00 + A.a11 + A.a22

/-- The cross-product matrix `[v]_x` of `v = (a, b, c)`. -/
def cross (a b c : Int) : M3 := ⟨0, -c, b, c, 0, -a, -b, a, 0⟩

/-- `s I + X`. -/
def shift (s : Int) (X : M3) : M3 :=
  ⟨s + X.a00, X.a01, X.a02, X.a10, s + X.a11, X.a12, X.a20, X.a21, s + X.a22⟩

end M3

/-- The integral Euler-Rodrigues matrix `M(q)`; the rotation of `q != 0` is `M(q) / N(q)`. -/
def rod (q : Quat) : M3 where
  a00 := q.q0 * q.q0 + q.q1 * q.q1 - q.q2 * q.q2 - q.q3 * q.q3
  a01 := (q.q1 * q.q2 - q.q0 * q.q3) + (q.q1 * q.q2 - q.q0 * q.q3)
  a02 := (q.q1 * q.q3 + q.q0 * q.q2) + (q.q1 * q.q3 + q.q0 * q.q2)
  a10 := (q.q1 * q.q2 + q.q0 * q.q3) + (q.q1 * q.q2 + q.q0 * q.q3)
  a11 := q.q0 * q.q0 - q.q1 * q.q1 + q.q2 * q.q2 - q.q3 * q.q3
  a12 := (q.q2 * q.q3 - q.q0 * q.q1) + (q.q2 * q.q3 - q.q0 * q.q1)
  a20 := (q.q1 * q.q3 - q.q0 * q.q2) + (q.q1 * q.q3 - q.q0 * q.q2)
  a21 := (q.q2 * q.q3 + q.q0 * q.q1) + (q.q2 * q.q3 + q.q0 * q.q1)
  a22 := q.q0 * q.q0 - q.q1 * q.q1 - q.q2 * q.q2 + q.q3 * q.q3

/-- `M(-q) = M(q)`. -/
theorem rod_neg (q : Quat) : rod (Quat.neg q) = rod q := by
  ext <;> simp only [rod, Quat.neg] <;> int_ring

/-- A `2 x 2` matrix over `Z[i]`, entries `(re, im)` row by row. -/
@[ext] structure G2 where
  r00 : Int
  i00 : Int
  r01 : Int
  i01 : Int
  r10 : Int
  i10 : Int
  r11 : Int
  i11 : Int
  deriving DecidableEq, Repr

namespace G2

def mul (A B : G2) : G2 where
  r00 := A.r00 * B.r00 - A.i00 * B.i00 + (A.r01 * B.r10 - A.i01 * B.i10)
  i00 := A.r00 * B.i00 + A.i00 * B.r00 + (A.r01 * B.i10 + A.i01 * B.r10)
  r01 := A.r00 * B.r01 - A.i00 * B.i01 + (A.r01 * B.r11 - A.i01 * B.i11)
  i01 := A.r00 * B.i01 + A.i00 * B.r01 + (A.r01 * B.i11 + A.i01 * B.r11)
  r10 := A.r10 * B.r00 - A.i10 * B.i00 + (A.r11 * B.r10 - A.i11 * B.i10)
  i10 := A.r10 * B.i00 + A.i10 * B.r00 + (A.r11 * B.i10 + A.i11 * B.r10)
  r11 := A.r10 * B.r01 - A.i10 * B.i01 + (A.r11 * B.r11 - A.i11 * B.i11)
  i11 := A.r10 * B.i01 + A.i10 * B.r01 + (A.r11 * B.i11 + A.i11 * B.r11)

/-- The conjugate transpose. -/
def dagger (A : G2) : G2 := ⟨A.r00, -A.i00, A.r10, -A.i10, A.r01, -A.i01, A.r11, -A.i11⟩

/-- The trace, as a Gaussian integer. -/
def trace (A : G2) : GaussInt := ⟨A.r00 + A.r11, A.i00 + A.i11⟩

def scal (s : Int) : G2 := ⟨s, 0, 0, 0, 0, 0, s, 0⟩

/-- The Pauli matrices `X, Y, Z`. -/
def sigma : Fin 3 → G2
  | 0 => ⟨0, 0, 1, 0, 1, 0, 0, 0⟩
  | 1 => ⟨0, 0, 0, -1, 0, 1, 0, 0⟩
  | 2 => ⟨1, 0, 0, 0, 0, 0, -1, 0⟩

end G2

/-- `U(q) = a I - i (b X + c Y + d Z)` for `q = (a, b, c, d)`. -/
def pauliModel (q : Quat) : G2 := ⟨q.q0, -q.q3, -q.q2, -q.q1, q.q2, -q.q1, q.q0, q.q3⟩

/-- Entry `(j, k)` of `M3` as a function. -/
def M3.entry (A : M3) : Fin 3 → Fin 3 → Int
  | 0, 0 => A.a00 | 0, 1 => A.a01 | 0, 2 => A.a02
  | 1, 0 => A.a10 | 1, 1 => A.a11 | 1, 2 => A.a12
  | 2, 0 => A.a20 | 2, 1 => A.a21 | 2, 2 => A.a22

/-! ## The plane Cayley chart -/

/-- The plane generator `J = [[0, -1], [1, 0]]` enters through `m I + k J = [[m, -k], [k, m]]`,
the cleared form of `I + tau J` with `tau = k / m`. -/
def chartFactor (m k : Int) : M2 := ⟨m, -k, k, m⟩

/-- The numerator `(m^2 - k^2) I - 2 m k J` of the Cayley transform `C_tau(J)`,
`tau = k / m`; with the denominator `m^2 + k^2` it is the rotation `[[c, s], [-s, c]]`,
`(c, s) = (m^2 - k^2, 2 m k) / (m^2 + k^2)`. -/
def chartNumerator (m k : Int) : M2 :=
  ⟨m * m - k * k, m * k + m * k, -(m * k + m * k), m * m - k * k⟩

/-- `C_tau(J) = (I - tau J)(I + tau J)^(-1)`, cleared: `(m I + k J) C = (m^2 + k^2)(m I - k J)`. -/
theorem cayley_plane (m k : Int) :
    M2.mul (chartFactor m k) (chartNumerator m k) =
      M2.smul (m * m + k * k) (chartFactor m (-k)) := by
  ext <;> simp only [M2.mul, M2.smul, chartFactor, chartNumerator] <;> int_ring

/-- The chart lands on the rational circle: `(m^2 - k^2)^2 + (2 m k)^2 = (m^2 + k^2)^2`. -/
theorem chart_pythagorean (m k : Int) :
    (m * m - k * k) * (m * m - k * k) + (m * k + m * k) * (m * k + m * k) =
      (m * m + k * k) * (m * m + k * k) := by
  int_ring

/-- The chart numerator is orthogonal up to the square of its denominator. -/
theorem chart_orthogonal (m k : Int) :
    M2.mul (M2.transpose (chartNumerator m k)) (chartNumerator m k) =
      M2.scal ((m * m + k * k) * (m * m + k * k)) := by
  ext <;> simp only [M2.mul, M2.transpose, M2.scal, chartNumerator] <;> int_ring

private theorem mul_self_pos {m : Int} (hm : m ≠ 0) : 0 < m * m := by
  rcases Int.lt_or_gt_of_ne hm with h | h
  · have : 0 < (-m) * (-m) := Int.mul_pos (by omega) (by omega)
    rwa [Int.neg_mul_neg] at this
  · exact Int.mul_pos h h

/-- Every rational point `(x, y) / z` of the circle other than `(-1, 0)` is a chart point:
with `m = z + x` and `k = y`, `(m^2 - k^2, 2 m k) / (m^2 + k^2) = (x, y) / z`. -/
theorem chart_onto (x y z : Int) (h : x * x + y * y = z * z) (hx : z + x ≠ 0) :
    ∃ m k : Int, m ≠ 0 ∧ (m * m - k * k) * z = (m * m + k * k) * x ∧
      (m * k + m * k) * z = (m * m + k * k) * y := by
  refine ⟨z + x, y, hx, ?_, ?_⟩
  · have e : ((z + x) * (z + x) - y * y) * z - ((z + x) * (z + x) + y * y) * x =
        (z + x) * (z * z - x * x - y * y) := by int_ring
    have h0 : z * z - x * x - y * y = 0 := by omega
    rw [h0, Int.mul_zero] at e
    omega
  · have e : ((z + x) * y + (z + x) * y) * z - ((z + x) * (z + x) + y * y) * y =
        y * (z * z - x * x - y * y) := by int_ring
    have h0 : z * z - x * x - y * y = 0 := by omega
    rw [h0, Int.mul_zero] at e
    omega

/-- The chart misses `(-1, 0)`: for `m != 0` the chart point is never `-1`, since
`(m^2 - k^2) + (m^2 + k^2) = 2 m^2`. -/
theorem chart_misses_minus_one (m k : Int) (hm : m ≠ 0) :
    m * m - k * k ≠ -(m * m + k * k) := by
  have := mul_self_pos hm
  omega

/-- Tangent addition: the product of the chart rotations of `k1/m1` and `k2/m2` is the chart
rotation of `(m1 k2 + k1 m2) / (m1 m2 - k1 k2) = (s + t)/(1 - s t)`, with the product
denominator. -/
theorem tangent_addition (m1 k1 m2 k2 : Int) :
    M2.mul (chartNumerator m1 k1) (chartNumerator m2 k2) =
        chartNumerator (m1 * m2 - k1 * k2) (m1 * k2 + k1 * m2) ∧
      (m1 * m1 + k1 * k1) * (m2 * m2 + k2 * k2) =
        (m1 * m2 - k1 * k2) * (m1 * m2 - k1 * k2) + (m1 * k2 + k1 * m2) * (m1 * k2 + k1 * m2) := by
  refine ⟨?_, by int_ring⟩
  ext <;> simp only [M2.mul, chartNumerator] <;> int_ring

/-- At `s t = 1` (`m1 m2 = k1 k2`) the composed parameter is the point at infinity: the
product of the two chart rotations is `-I` times the product denominator. -/
theorem compose_to_minus_one (m1 k1 m2 k2 : Int) (h : m1 * m2 = k1 * k2) :
    M2.mul (chartNumerator m1 k1) (chartNumerator m2 k2) =
      M2.smul (-((m1 * m1 + k1 * k1) * (m2 * m2 + k2 * k2))) (M2.scal 1) := by
  obtain ⟨h1, h2⟩ := tangent_addition m1 k1 m2 k2
  rw [h1, h2, h, Int.sub_self]
  ext <;> simp only [chartNumerator, M2.smul, M2.scal] <;> int_ring

/-! ## The adjoint cover SU(2) -> SO(3) -/

/-- The quaternion norm is multiplicative (Euler's four-square identity of
`RationalCircleSquares`). -/
theorem normSq_mul (a b : Quat) : Quat.normSq (Quat.mul a b) = Quat.normSq a * Quat.normSq b := by
  simp only [Quat.normSq, Quat.mul]
  rw [four_squares_mul]

/-- The cover is a homomorphism: `M(a b) = M(a) M(b)`, an identity in eight integer variables. -/
theorem rod_mul (a b : Quat) : rod (Quat.mul a b) = M3.mul (rod a) (rod b) := by
  ext <;> simp only [rod, Quat.mul, M3.mul] <;> int_ring

/-- `M(q)` is orthogonal up to `N(q)^2`. -/
theorem rod_orthogonal (q : Quat) :
    M3.mul (M3.transpose (rod q)) (rod q) = M3.scal (Quat.normSq q * Quat.normSq q) := by
  ext <;> simp only [rod, M3.mul, M3.transpose, M3.scal, Quat.normSq] <;> int_ring

/-- `det M(q) = N(q)^3`, so `M(q) / N(q)` has determinant 1 and lies in `SO(3, Q)`. -/
theorem rod_det (q : Quat) :
    M3.det (rod q) = Quat.normSq q * Quat.normSq q * Quat.normSq q := by
  simp only [rod, M3.det, Quat.normSq]
  int_ring

/-- `M(s q) = s^2 M(q)`, so the rotation `M(q) / N(q)` depends on `q` only up to scale. -/
theorem rod_scale (s : Int) (q : Quat) :
    rod ⟨s * q.q0, s * q.q1, s * q.q2, s * q.q3⟩ = M3.smul (s * s) (rod q) := by
  ext <;> simp only [rod, M3.smul] <;> int_ring

private theorem sq_sum_zero {u v : Int} (h : u * u + v * v = 0) : u = 0 ∧ v = 0 := by
  have hu := ClassicalCorner.int_sq_nonneg u
  have hv := ClassicalCorner.int_sq_nonneg v
  have hu0 : u * u = 0 := by omega
  have hv0 : v * v = 0 := by omega
  exact ⟨(Int.mul_eq_zero.mp hu0).elim id id, (Int.mul_eq_zero.mp hv0).elim id id⟩

/-- The kernel: `M(q) = N(q) I` exactly when `q` is real, so on unit quaternions the kernel of
the cover is `{1, -1}`. -/
theorem rod_kernel (q : Quat) :
    rod q = M3.scal (Quat.normSq q) ↔ q.q1 = 0 ∧ q.q2 = 0 ∧ q.q3 = 0 := by
  constructor
  · intro h
    have h0 := congrArg M3.a00 h
    have h1 := congrArg M3.a11 h
    simp only [rod, M3.scal, Quat.normSq] at h0 h1
    have e2 : q.q2 * q.q2 + q.q3 * q.q3 = 0 := by omega
    have e1 : q.q1 * q.q1 + q.q3 * q.q3 = 0 := by omega
    obtain ⟨h2, h3⟩ := sq_sum_zero e2
    exact ⟨(sq_sum_zero e1).1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    cases q
    simp only at h1 h2 h3
    subst h1; subst h2; subst h3
    ext <;> simp only [rod, M3.scal, Quat.normSq] <;> int_ring

/-- The quaternion `(2, 1, 0, 0)` of norm 5 gives the rotation about `x` with cosine `3/5` and
sine `4/5`. -/
theorem rod_two_one :
    rod ⟨2, 1, 0, 0⟩ = ⟨5, 0, 0, 0, 3, -4, 0, 4, 3⟩ ∧ Quat.normSq ⟨2, 1, 0, 0⟩ = 5 := by decide

/-- The Cayley chart of `so(3)` agrees with the quaternion chart: for the skew matrix
`X = [(a, b, c)]_x` and `q = (w, -a, -b, -c)`, `(w I + X) M(q) = N(q) (w I - X)`; that is,
`M(q) / N(q) = C_tau(X / w)` with `tau = 1` whenever `w != 0`. -/
theorem cayley_quaternion_chart (w a b c : Int) :
    M3.mul (M3.shift w (M3.cross a b c)) (rod ⟨w, -a, -b, -c⟩) =
      M3.smul (Quat.normSq ⟨w, -a, -b, -c⟩) (M3.shift w (M3.cross (-a) (-b) (-c))) := by
  ext <;> simp only [M3.mul, M3.shift, M3.cross, rod, M3.smul, Quat.normSq] <;> int_ring

/-! ## The Pauli matrix model -/

/-- The Pauli model is multiplicative: `U(a b) = U(a) U(b)`. -/
theorem pauli_mul (a b : Quat) : pauliModel (Quat.mul a b) = G2.mul (pauliModel a) (pauliModel b) := by
  ext <;> simp only [pauliModel, Quat.mul, G2.mul] <;> int_ring

/-- `U(q)^dagger U(q) = N(q) I`: on unit quaternions `U` is unitary. -/
theorem pauli_unitary (q : Quat) :
    G2.mul (G2.dagger (pauliModel q)) (pauliModel q) = G2.scal (Quat.normSq q) := by
  ext <;> simp only [pauliModel, G2.mul, G2.dagger, G2.scal, Quat.normSq] <;> int_ring

/-- The adjoint formula: `Tr(sigma_j U sigma_k U^dagger) = 2 M(q)_jk`, so the matrix model and
the Euler-Rodrigues matrix give the same rotation. -/
theorem pauli_adjoint (q : Quat) (j k : Fin 3) :
    G2.trace (G2.mul (G2.mul (G2.mul (G2.sigma j) (pauliModel q)) (G2.sigma k))
        (G2.dagger (pauliModel q))) = ⟨M3.entry (rod q) j k + M3.entry (rod q) j k, 0⟩ := by
  cases q
  match j, k with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [G2.trace, G2.mul, G2.sigma, pauliModel, G2.dagger, M3.entry, rod,
      GaussInt.mk.injEq] <;> constructor <;> int_ring


/-! ## Rational boosts and the Thomas-Wigner rotation -/

/-- `eta = diag(1, -1, -1)` on `(t, x, y)`. -/
def eta : M3 := ⟨1, 0, 0, 0, -1, 0, 0, 0, -1⟩

/-- `4 b1`: the boost along `x` with rapidity ratio 2, `gamma = 5/4`, `gamma beta = 3/4`. -/
def boostX : M3 := ⟨5, 3, 0, 3, 5, 0, 0, 0, 4⟩

/-- `4 b2`: the boost along `y` with the same `gamma = 5/4`. -/
def boostY : M3 := ⟨5, 0, 3, 0, 4, 0, 3, 0, 5⟩

/-- `656 B` for the boost `B` with the first column `(25, 15, 12) / 16` of `b1 b2`
(`656 = 16 (gamma + 1) 16` with `gamma + 1 = 41/16`). -/
def polarBoost : M3 := ⟨1025, 615, 492, 615, 881, 180, 492, 180, 800⟩

/-- `41 diag(1, R)` with the Thomas-Wigner rotation `R = [[40, 9], [-9, 40]] / 41`. -/
def polarRotation : M3 := ⟨41, 0, 0, 0, 40, 9, 0, -9, 40⟩

/-- Both boosts preserve the Minkowski form: `B^T eta B = 16 eta`, so `b1, b2` lie in
`SO+(1, 2; Q)` (determinant `64 = 4^3`, time-time entry positive). -/
theorem boosts_lorentz :
    M3.mul (M3.mul (M3.transpose boostX) eta) boostX = M3.smul 16 eta ∧
      M3.mul (M3.mul (M3.transpose boostY) eta) boostY = M3.smul 16 eta ∧
      M3.det boostX = 64 ∧ M3.det boostY = 64 := by decide

/-- The product `b1 b2` has trace `65/16` and is not symmetric (it is not a boost). -/
theorem boost_product_trace :
    M3.trace (M3.mul boostX boostY) = 65 ∧
      M3.transpose (M3.mul boostX boostY) ≠ M3.mul boostX boostY := by decide

/-- The polar decomposition `b1 b2 = B diag(1, R)`, cleared: `(656 B)(41 diag(1, R)) = 1681
(16 b1 b2)`, with `B` symmetric and Lorentz and `R` a rotation with `cos = 40/41`,
`sin = -9/41`. -/
theorem thomas_wigner_polar :
    M3.mul polarBoost polarRotation = M3.smul 1681 (M3.mul boostX boostY) ∧
      M3.transpose polarBoost = polarBoost ∧
      M3.mul (M3.mul (M3.transpose polarBoost) eta) polarBoost = M3.smul (656 * 656) eta ∧
      M3.mul (M3.transpose polarRotation) polarRotation = M3.scal (41 * 41) ∧
      M3.det polarRotation = 41 * 41 * 41 := by decide

/-- The cosine matches the closed form `(gamma1 + gamma2) / (1 + gamma1 gamma2)` at
`gamma1 = gamma2 = 5/4`, cleared: `41 (4 (5 + 5)) = 40 (16 + 25)`, and the trace of
`polarRotation` is `41 + 2 * 40`. -/
theorem thomas_wigner_cosine :
    41 * (4 * (5 + 5)) = 40 * (16 + 25) ∧ M3.trace polarRotation = 41 + 40 + 40 := by decide

theorem ofGauss_mul (z w : GaussInt) :
    M2.mul (M2.ofGauss z) (M2.ofGauss w) = M2.ofGauss (GaussInt.mul z w) := by
  ext <;> simp only [M2.mul, M2.ofGauss, GaussInt.mul] <;> int_ring

theorem ofGauss_pow (z : GaussInt) (n : Nat) : M2.pow (M2.ofGauss z) n = M2.ofGauss (zpow z n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [M2.pow, ih, ofGauss_mul]; rfl

/-- The prime `41 = (5 + 4i)(5 - 4i)` splits, and `40 - 9i = -i (5 + 4i)^2` lies over
`5 + 4i` only: the map `a + b i -> a - 9 b (mod 41)` (`i -> -9`, `81 = -1 mod 41`) is
multiplicative and sends `40 - 9i` to `39`. -/
private theorem phi41_mul (z w : GaussInt) :
    ((GaussInt.mul z w).re - 9 * (GaussInt.mul z w).im) % 41 =
      ((z.re - 9 * z.im) * (w.re - 9 * w.im)) % 41 := by
  simp only [GaussInt.mul]
  generalize z.re = x1; generalize z.im = x2; generalize w.re = y1; generalize w.im = y2
  have h1 : x1 * (9 * y2) = 9 * (x1 * y2) := Int.mul_left_comm _ _ _
  have h2 : 9 * x2 * y1 = 9 * (x2 * y1) := Int.mul_assoc _ _ _
  have h3 : 9 * x2 * (9 * y2) = 81 * (x2 * y2) := by
    rw [Int.mul_assoc, Int.mul_left_comm x2, ← Int.mul_assoc]; rfl
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2, h3]
  omega

private theorem phi41_pow (n : Nat) :
    ((zpow ⟨40, -9⟩ n).re - 9 * (zpow ⟨40, -9⟩ n).im) % 41 = (39 : Int) ^ n % 41 := by
  induction n with
  | zero => decide
  | succ n ih =>
    show ((GaussInt.mul (zpow ⟨40, -9⟩ n) ⟨40, -9⟩).re -
      9 * (GaussInt.mul (zpow ⟨40, -9⟩ n) ⟨40, -9⟩).im) % 41 = _
    rw [phi41_mul, Int.mul_emod, ih, Int.pow_succ, Int.mul_emod ((39 : Int) ^ n)]
    rfl

private theorem pow39_nat (n : Nat) : (39 : Nat) ^ n % 41 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have key : ∀ t : Fin 41, t.val ≠ 0 → t.val * (39 % 41) % 41 ≠ 0 := by decide
    exact key ⟨_, Nat.mod_lt _ (by decide)⟩ ih
private theorem pow39_mod (n : Nat) : (39 : Int) ^ n % 41 ≠ 0 := by
  have h := pow39_nat n
  intro h2
  apply h
  have : (((39 : Nat) ^ n % 41 : Nat) : Int) = (39 : Int) ^ n % 41 := by
    rw [Int.natCast_emod, Int.natCast_pow]; rfl
  omega

/-- The Thomas-Wigner rotation `R = [[40, 9], [-9, 40]] / 41` has infinite order:
`(41 R)^n != 41^n I` for every `n > 0` (the mod-prime route, over `Z[i]`). -/
theorem thomas_wigner_infinite_order (n : Nat) (hn : 0 < n) :
    M2.pow ⟨40, 9, -9, 40⟩ n ≠ M2.scal ((41 : Int) ^ n) := by
  intro h
  have h1 : M2.pow (M2.ofGauss ⟨40, -9⟩) n = M2.scal ((41 : Int) ^ n) := h
  rw [ofGauss_pow] at h1
  have hre := congrArg M2.a h1
  have him := congrArg M2.c h1
  simp only [M2.ofGauss, M2.scal] at hre him
  have := phi41_pow n
  rw [hre, him] at this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Int.mul_zero, Int.sub_zero, Int.pow_succ, Int.mul_emod_left] at this
  exact pow39_mod (m + 1) this.symm

/-- The Thomas-Wigner phase `(40 - 9i)/41` of the rational circle has infinite order, by the
torsion theorem `circle_torsion` of `RationalCircleSquares` (a second route). -/
def wignerPhase : GaussianRat := ⟨40 / 41, -9 / 41⟩

theorem wigner_phase_infinite_order (n : Nat) (hn : 0 < n) : gpow wignerPhase n ≠ gone := by
  intro h
  rcases circle_torsion _ n hn h with h1 | h1 | h1 | h1 <;> exact absurd h1 (by decide)

/-- `B = [[5, 3], [3, 5]] = 4 b1` restricted to the `(t, x)` plane: `2 B^k` has entries
`8^k + 2^k` and `8^k - 2^k`, so `gamma_k = (4^k + 1) / 2^(k + 1)`. -/
theorem boost_power_closed_form (k : Nat) :
    M2.smul 2 (M2.pow ⟨5, 3, 3, 5⟩ k) =
      ⟨8 ^ k + 2 ^ k, 8 ^ k - 2 ^ k, 8 ^ k - 2 ^ k, 8 ^ k + 2 ^ k⟩ := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e := congrArg M2.a ih
    have f := congrArg M2.b ih
    have g := congrArg M2.c ih
    have h := congrArg M2.d ih
    simp only [M2.smul] at e f g h
    simp only [M2.pow, M2.mul, M2.smul, Int.pow_succ]
    generalize (8 : Int) ^ k = A at e f g h
    generalize (2 : Int) ^ k = C at e f g h
    generalize M2.pow ⟨5, 3, 3, 5⟩ k = P at e f g h
    ext <;> simp only <;> omega

/-- No positive power of the boost `b1` is the identity: `B^k != 4^k I` for `k > 0`. -/
theorem boost_infinite_order (k : Nat) (hk : 0 < k) : M2.pow ⟨5, 3, 3, 5⟩ k ≠ M2.scal (4 ^ k) := by
  intro h
  have e := congrArg M2.b (boost_power_closed_form k)
  rw [h] at e
  simp only [M2.smul, M2.scal, Int.mul_zero] at e
  have hlt : (2 : Nat) ^ k < 8 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  have : (2 : Int) ^ k < (8 : Int) ^ k := by exact_mod_cast hlt
  omega

/-! ## Lie algebras by structure constants -/

/-- `lsum l f`: the sum of `f` over the list `l`. -/
def lsum {α : Type} (l : List α) (f : α → Int) : Int := l.foldr (fun x acc => f x + acc) 0

private theorem lsum_neg {α : Type} (l : List α) (f : α → Int) :
    lsum l (fun x => -f x) = -lsum l f := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    show -f x + lsum t (fun x => -f x) = -(f x + lsum t f)
    rw [ih]; omega

/-- Structure constants `c a b e` of a bracket on `Q^n` in a basis: `[x_a, x_b] = sum_e c a b e x_e`. -/
abbrev Table (n : Nat) := Fin n → Fin n → Fin n → Int

def Antisymmetric {n : Nat} (c : Table n) : Prop := ∀ a b e, c a b e = -c b a e

/-- Coordinate `e` of `[[x_a, x_b], x_d] + [[x_b, x_d], x_a] + [[x_d, x_a], x_b]`. -/
def jacobiDefect {n : Nat} (c : Table n) (a b d e : Fin n) : Int :=
  lsum (List.finRange n) fun x => c a b x * c x d e + c b d x * c x a e + c d a x * c x b e

/-- Entry `(e, d)` of `[ad x_a, ad x_b] - ad [x_a, x_b]`, where `(ad x_a)_(e, b) = c a b e`. -/
def adDefect {n : Nat} (c : Table n) (a b d e : Fin n) : Int :=
  lsum (List.finRange n) fun x => c a x e * c b d x - c b x e * c a d x - c a b x * c x d e

/-- For an antisymmetric table the defect of `ad` being a representation is minus the Jacobi
defect, in every dimension. -/
theorem ad_defect_eq_neg_jacobi {n : Nat} (c : Table n) (h : Antisymmetric c) (a b d e : Fin n) :
    adDefect c a b d e = -jacobiDefect c a b d e := by
  unfold adDefect jacobiDefect
  rw [← lsum_neg]
  congr 1
  funext x
  rw [h x a e, h d a x, h x b e]
  int_ring

/-- Jacobi holds exactly when `ad` is a representation, for antisymmetric tables. -/
theorem jacobi_iff_ad_rep {n : Nat} (c : Table n) (h : Antisymmetric c) :
    (∀ a b d e, jacobiDefect c a b d e = 0) ↔ (∀ a b d e, adDefect c a b d e = 0) := by
  constructor
  · intro hj a b d e; rw [ad_defect_eq_neg_jacobi c h, hj]; rfl
  · intro ha a b d e
    have := ad_defect_eq_neg_jacobi c h a b d e
    rw [ha] at this; omega

/-- The Killing form `K a b = tr(ad x_a ad x_b)`. -/
def killing {n : Nat} (c : Table n) (a b : Fin n) : Int :=
  lsum (List.finRange n) fun x => lsum (List.finRange n) fun y => c a x y * c b y x

def killing3 (c : Table 3) : M3 :=
  ⟨killing c 0 0, killing c 0 1, killing c 0 2, killing c 1 0, killing c 1 1, killing c 1 2,
    killing c 2 0, killing c 2 1, killing c 2 2⟩

/-- `sl(2)` in the basis `(h, e, f)`: `[h, e] = 2 e`, `[h, f] = -2 f`, `[e, f] = h`. -/
def sl2 : Table 3 := fun a b e =>
  match a.val, b.val, e.val with
  | 0, 1, 1 => 2 | 1, 0, 1 => -2 | 0, 2, 2 => -2 | 2, 0, 2 => 2 | 1, 2, 0 => 1 | 2, 1, 0 => -1
  | _, _, _ => 0

/-- `so(3)` in the basis `L01, L02, L12`, `L_ij = E_ij - E_ji`. -/
def so3 : Table 3 := fun a b e =>
  match a.val, b.val, e.val with
  | 0, 2, 1 => 1 | 2, 0, 1 => -1 | 0, 1, 2 => -1 | 1, 0, 2 => 1 | 1, 2, 0 => -1 | 2, 1, 0 => 1
  | _, _, _ => 0

/-- The Heisenberg algebra `[x, y] = z`. -/
def heisenberg : Table 3 := fun a b e =>
  match a.val, b.val, e.val with
  | 0, 1, 2 => 1 | 1, 0, 2 => -1
  | _, _, _ => 0

/-- The countermodel `[e0, e1] = e1`, `[e1, e2] = e2`: antisymmetric, not a Lie bracket. -/
def notLie : Table 3 := fun a b e =>
  match a.val, b.val, e.val with
  | 0, 1, 1 => 1 | 1, 0, 1 => -1 | 1, 2, 2 => 1 | 2, 1, 2 => -1
  | _, _, _ => 0

/-- `sl(2)` is a Lie algebra with Killing form `[[8, 0, 0], [0, 0, 4], [0, 4, 0]]`
(`K = 4 tr(X Y)`), nondegenerate with determinant `-128`. -/
theorem sl2_tables :
    Antisymmetric sl2 ∧ (∀ a b d e, jacobiDefect sl2 a b d e = 0) ∧
      killing3 sl2 = ⟨8, 0, 0, 0, 0, 4, 0, 4, 0⟩ ∧ M3.det (killing3 sl2) = -128 := by
  unfold Antisymmetric; decide

/-- `so(3)` is a Lie algebra with Killing form `-2 I`. -/
theorem so3_tables :
    Antisymmetric so3 ∧ (∀ a b d e, jacobiDefect so3 a b d e = 0) ∧
      killing3 so3 = M3.scal (-2) := by
  unfold Antisymmetric; decide

/-- The Heisenberg algebra is a Lie algebra with Killing form 0 (it is nilpotent). -/
theorem heisenberg_tables :
    Antisymmetric heisenberg ∧ (∀ a b d e, jacobiDefect heisenberg a b d e = 0) ∧
      killing3 heisenberg = M3.scal 0 := by
  unfold Antisymmetric; decide

/-- The countermodel is antisymmetric but fails Jacobi, and so `ad` is not a representation. -/
theorem notLie_fails :
    Antisymmetric notLie ∧ jacobiDefect notLie 0 1 2 2 ≠ 0 ∧ adDefect notLie 0 1 2 2 ≠ 0 := by
  unfold Antisymmetric; decide

/-! ## The binary tetrahedral group and the cover of A4 -/

/-- `2T` scaled by 2: the 24 Hurwitz units `+-1, +-i, +-j, +-k, (+-1 +-i +-j +-k)/2`, times 2,
as integer quaternions of norm 4. -/
def t2 : List Quat :=
  [⟨2, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, -2, 0, 0⟩,
   ⟨0, 0, 2, 0⟩, ⟨0, 0, -2, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 0, -2⟩,
   ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 1, -1, 1⟩, ⟨1, 1, -1, -1⟩,
   ⟨1, -1, 1, 1⟩, ⟨1, -1, 1, -1⟩, ⟨1, -1, -1, 1⟩, ⟨1, -1, -1, -1⟩,
   ⟨-1, 1, 1, 1⟩, ⟨-1, 1, 1, -1⟩, ⟨-1, 1, -1, 1⟩, ⟨-1, 1, -1, -1⟩,
   ⟨-1, -1, 1, 1⟩, ⟨-1, -1, 1, -1⟩, ⟨-1, -1, -1, 1⟩, ⟨-1, -1, -1, -1⟩]

/-- The quaternion group `Q8 = {+-1, +-i, +-j, +-k}`, scaled by 2. -/
def q8 : List Quat := t2.take 8

/-- The unit `1`, scaled by 2. -/
def e2 : Quat := ⟨2, 0, 0, 0⟩

/-- The product of scaled elements: `(2a)(2b) / 2 = 2 (a b)`. -/
def hmul (a b : Quat) : Quat :=
  ⟨(Quat.mul a b).q0 / 2, (Quat.mul a b).q1 / 2, (Quat.mul a b).q2 / 2, (Quat.mul a b).q3 / 2⟩

def hpow (a : Quat) : Nat → Quat
  | 0 => e2
  | n + 1 => hmul (hpow a n) a

/-- The order of a scaled unit, searched up to 6 (0 if none). -/
def qorder (a : Quat) : Nat := (([1, 2, 3, 4, 5, 6] : List Nat).find? fun k => hpow a k = e2).getD 0

/-- Order census of `2T`: `{1: 1, 2: 1, 3: 8, 4: 6, 6: 8}`. -/
theorem t2_order_census :
    (t2.filter (qorder · = 1)).length = 1 ∧ (t2.filter (qorder · = 2)).length = 1 ∧
      (t2.filter (qorder · = 3)).length = 8 ∧ (t2.filter (qorder · = 4)).length = 6 ∧
      (t2.filter (qorder · = 6)).length = 8 := by decide

/-- `Q8` is a subgroup of `2T` with order census `{1: 1, 2: 1, 4: 6}`. -/
theorem q8_subgroup :
    (∀ a ∈ q8, a ∈ t2) ∧ (∀ a ∈ q8, ∀ b ∈ q8, hmul a b ∈ q8) ∧
      (q8.filter (qorder · = 1)).length = 1 ∧ (q8.filter (qorder · = 2)).length = 1 ∧
      (q8.filter (qorder · = 4)).length = 6 := by decide

/-- Every rotation in the image of `2T` has exactly the two lifts `+-q`; the image has 12
elements (the tetrahedral group `A4`, each `rod a = 4 R`). -/
theorem t2_two_lifts :
    (∀ a ∈ t2, ∀ b ∈ t2, (rod a = rod b ↔ (b = a ∨ b = Quat.neg a))) ∧
      (t2.map rod).eraseDups.length = 12 := by decide

/-- `2T` has a unique involution: `a^2 = 1` only for `a = +-1`. -/
theorem t2_unique_involution : ∀ a ∈ t2, (hmul a a = e2 ↔ (a = e2 ∨ a = Quat.neg e2)) := by
  decide

/-- `A4` has three involutions: three distinct half-turns `R` with `R^2 = I`, `R != I`. -/
theorem a4_three_involutions :
    ((t2.filter fun a => M3.mul (rod a) (rod a) = M3.scal 16 ∧ rod a ≠ M3.scal 4).map rod).eraseDups.length
      = 3 := by decide

private theorem t2_idempotent : ∀ a ∈ t2, hmul a a = a → a = e2 := by decide

private theorem i2_mem : (⟨0, 2, 0, 0⟩ : Quat) ∈ t2 := by decide

/-- The cover `2T -> A4` does not split: there is no map `s` from rotations to `2T` that lifts
every rotation of the image and is multiplicative on it. A section would send the half-turn
of `i` to an element of `2T` whose square is `s(1) = 1`, hence to `+-1`, which covers the
identity instead. -/
theorem t2_no_section :
    ¬ ∃ s : M3 → Quat, (∀ a ∈ t2, s (rod a) ∈ t2 ∧ rod (s (rod a)) = rod a) ∧
      ∀ a ∈ t2, ∀ b ∈ t2, s (rod (hmul a b)) = hmul (s (rod a)) (s (rod b)) := by
  rintro ⟨s, hs, hhom⟩
  have he2 : e2 ∈ t2 := by decide
  have hee : hmul e2 e2 = e2 := by decide
  have h1 := hhom e2 he2 e2 he2
  rw [hee] at h1
  have hone : s (rod e2) = e2 := t2_idempotent _ (hs e2 he2).1 h1.symm
  have hii : hmul ⟨0, 2, 0, 0⟩ ⟨0, 2, 0, 0⟩ = Quat.neg e2 := by decide
  have h2 := hhom _ i2_mem _ i2_mem
  rw [hii, rod_neg, hone] at h2
  have hy := (hs _ i2_mem)
  rcases (t2_unique_involution _ hy.1).mp h2.symm with h3 | h3
  · have := hy.2; rw [h3] at this; exact absurd this (by decide)
  · have := hy.2; rw [h3, rod_neg] at this; exact absurd this (by decide)

/-- `2T` has 24 distinct elements of norm 4 and is closed; the halving is exact. -/
theorem t2_group :
    t2.length = 24 ∧ t2.Nodup ∧ (∀ a ∈ t2, Quat.normSq a = 4) ∧
      ∀ a ∈ t2, ∀ b ∈ t2, hmul a b ∈ t2 ∧
        Quat.mul a b = ⟨2 * (hmul a b).q0, 2 * (hmul a b).q1, 2 * (hmul a b).q2, 2 * (hmul a b).q3⟩ := by
  decide

end WitnessedDifference.RationalRotationGroups
