import WitnessedDifference.CabelloParity
import WitnessedDifference.FiniteHermitianization

/-!
# Rational Gleason countermodels

Frame functions on rational rays that are additive on every orthogonal frame but are not
of the form `v ↦ <v, ρ v> / <v, v>`: the finite-field and rational side of the remark that
Gleason's theorem needs continuity (or real or complex scalars). All data are integer
representatives of rational rays; every rational statement is stated with denominators
cleared.

Source: TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`, statements reconstructed
from `lean4/BornRationalSphereObstruction.lean`, `lean4/BornRationalRayObstruction.lean`,
`code/python/src/qm/born_effect_valuation.py`, `code/python/src/qm/frame_function.py`,
`code/python/tests/test_fq_gleason_qi3_frame_functions.py` (sections 4 to 9A),
`dag/derivations/independent/fq-gap-born-uniqueness-gleason-rays.md`,
`dag/derivations/independent/fq-gleason-qi3-frame-functions.md` and
`dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md`. No proof is copied; the
TFQM Lean files use Mathlib and are not imported.

Layer: structural obstruction. Each countermodel is a function together with its frame law
and an explicit finite ray set on which no quadratic form matches it.

Contents.
* Dimension two: on `Q^2` the frame condition only pairs `v` with `v^⊥`, so the binary
  function (`1` on the axis `y = 0` and on rays with `x y > 0`) is a frame function that is
  not quadratic (`binary_frame`, `binary_not_quadratic`); on `Q(i)^2` the axis function
  likewise (`axis2_frame`, `axis2_not_quadratic`).
* The rational sphere: a ray of `S^2 ∩ Q^3` has exactly one odd coordinate (squares modulo
  `4` suffice), the parity of the third coordinate sums to `1` on every orthogonal frame, and
  six rays rule out every rational form (`parity_frame`, `parity_not_quadratic`).
* All rational rays of `Q^3`: the `2`-adic sign `sgn` (pairs of odd coordinates read
  modulo `4`) sums to `0` on every orthogonal frame, so `exotic3 = 1 + sgn`, with values
  `0, 1/3, 2/3` after the factor `3`, is a nonnegative frame function (`exotic_frame`). The
  seven-ray kernel relation `Q(1,1,1) + Σ Q(e_j) = Σ Q(e_j + e_k)` of every quadratic form
  has defect `6` on it (`kernel_relation`, `exotic_not_quadratic`).
* Tomography: six real rays determine a symmetric form and nine Gaussian rays reconstruct a
  Hermitian form (`sym_tomography_unique`, `herm_tomography_reconstruct`).
* The `3`-adic residual `s3` on `Z^3` (`0` for even `v_3(N)`, else the class of the unit part
  of `N` modulo `3`) sums to `0` on every orthogonal frame, scales away, is not quadratic,
  and oscillates on `(9m + 1, 1, 1)` against `(9m + 7, 1, 1)` arbitrarily close to `e_1`
  (`s3_frame`, `s3_smul`, `s3_not_quadratic`, `s3_oscillates_near_e1`). The frame law uses
  `N(u) N(v) N(w) = det(u, v, w)^2` and the pair identity
  `N(u) N(v) = (u × v)_1^2 + v_1^2 N(u) + u_1^2 N(v)`.
* One-sided residuals: a frame-additive residual with total weight `0` that is `≥ 0` on every
  ray vanishes (`one_sided_residual`), while `s3`, read in `Q`, is a zero-weight frame function
  that is not identically zero (`zero_weight_sign_needed`).
* Positivity gap: `4 ρ2` with trace `4` is nonnegative on the eighteen Cabello rays and on the
  twenty-four Peres rays and its norm-weighted sum is `16 = 4 · tr` on every context and
  every Peres basis, yet it is negative at `(2, 1, 0, 0)` (`cabello_positivity_gap`, `peres_positivity_gap`).

Admissions, by name: `S0_lean_core_host` (the Lean core kernel); integer representatives of
rational rays with denominators cleared; the Cabello ray and context table supplied by
`WitnessedDifference.CabelloParity`; the Peres ray and basis table supplied here as literals.
No minimum or bound is claimed.

What this is NOT: it is not Gleason's theorem nor its failure over `R` or `C`, which needs
continuity or real scalars and is not stated; it is not the `s3` function on `Q(i)^3` (its
leading-coordinate factor and Gaussian frames stay a bounded Python check); it is not the
`s7`/`s11` variants, the 277-vector non-extension certificate, or any physical claim.
-/

namespace WitnessedDifference.RationalGleasonCountermodels

open WitnessedDifference.FiniteHermitianization (int_sq_nonneg int_sq_pos int_mul_eq_zero Q)

/-! ## Integer vectors and two polynomial identities -/

/-- An integer vector `(a, b, c)`; a representative of a rational ray of `Q^3`. -/
structure Vec3 where
  a : Int
  b : Int
  c : Int
deriving DecidableEq, Repr

namespace Vec3

/-- The integer dot product. -/
def dot (u v : Vec3) : Int := u.a * v.a + u.b * v.b + u.c * v.c

/-- The squared norm `a^2 + b^2 + c^2`. -/
def normSq (v : Vec3) : Int := v.a * v.a + v.b * v.b + v.c * v.c

/-- The cross product. -/
def cross (u v : Vec3) : Vec3 :=
  ⟨u.b * v.c - u.c * v.b, u.c * v.a - u.a * v.c, u.a * v.b - u.b * v.a⟩

/-- Scaling by an integer. -/
def smul (k : Int) (v : Vec3) : Vec3 := ⟨k * v.a, k * v.b, k * v.c⟩

/-- The zero vector. -/
def zero : Vec3 := ⟨0, 0, 0⟩

end Vec3

open Vec3

/-- Lagrange's identity `N(u) N(v) = (u . v)^2 + N(u x v)`. -/
theorem lagrange (u v : Vec3) :
    u.normSq * v.normSq = u.dot v * u.dot v + (cross u v).normSq := by
  simp only [normSq, dot, cross]
  int_ring

/-- The double cross product `(u x v) x w = (u . w) v - (v . w) u`. -/
theorem cross_cross (u v w : Vec3) :
    cross (cross u v) w =
      ⟨u.dot w * v.a - v.dot w * u.a, u.dot w * v.b - v.dot w * u.b,
        u.dot w * v.c - v.dot w * u.c⟩ := by
  simp only [cross, dot, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> int_ring

/-- The part of `N(u x v)` off the first coordinate:
`(u x v)_2^2 + (u x v)_3^2 = v_1^2 N(u) + u_1^2 N(v) - 2 u_1 v_1 (u . v)`. -/
theorem cross_tail (u v : Vec3) :
    (cross u v).b * (cross u v).b + (cross u v).c * (cross u v).c =
      v.a * v.a * u.normSq + u.a * u.a * v.normSq - 2 * (u.a * v.a) * u.dot v := by
  rw [Int.mul_assoc 2, Int.two_mul]
  simp only [normSq, dot, cross]
  int_ring

theorem normSq_nonneg (v : Vec3) : 0 ≤ v.normSq := by
  have := int_sq_nonneg v.a; have := int_sq_nonneg v.b; have := int_sq_nonneg v.c
  simp only [normSq]; omega

theorem normSq_pos {v : Vec3} (h : v ≠ Vec3.zero) : 0 < v.normSq := by
  have ha := int_sq_nonneg v.a; have hb := int_sq_nonneg v.b; have hc := int_sq_nonneg v.c
  simp only [normSq]
  if h1 : v.a = 0 then
    if h2 : v.b = 0 then
      if h3 : v.c = 0 then
        exact absurd (by cases v; simp_all [Vec3.zero]) h
      else have := int_sq_pos h3; omega
    else have := int_sq_pos h2; omega
  else have := int_sq_pos h1; omega

/-! ## Positivity gap on the Cabello rays -/

open WitnessedDifference.CabelloParity (Vec4 ray context recoord h020Ray)

/-- Four times the trace-one form `rho2 = [[0, -1/4, 0, 0], [-1/4, 1/2, 0, 1/4],
[0, 0, 1/2, 0], [0, 1/4, 0, 0]]`, as a quadratic form in the source coordinates. -/
def gapForm (p : Vec4) : Int :=
  2 * (p.y * p.y) - 2 * (p.x * p.y) + 2 * (p.y * p.w) + 2 * (p.z * p.z)

/-- Squared norm in `Z^4`. -/
def norm4 (p : Vec4) : Int := CabelloParity.dot p p

/-- The diagonal of `4 rho2` sums to `4`: `rho2` has trace `1`. -/
theorem gapForm_trace :
    gapForm ⟨1, 0, 0, 0⟩ + gapForm ⟨0, 1, 0, 0⟩ + gapForm ⟨0, 0, 1, 0⟩ +
      gapForm ⟨0, 0, 0, 1⟩ = 4 := by decide

/-- `rho2` read on Cabello ray `i` (shared table of `CabelloParity`, in the source
coordinates through `recoord`), times `4 / N` so that the value is an integer. -/
def gapTerm (i : Fin 18) : Int := gapForm (recoord (ray i)) * (4 / norm4 (ray i))

/-- Every Cabello norm divides `4`, so `gapTerm` is exact. -/
theorem cabello_norms_divide : ∀ i : Fin 18, 4 % norm4 (ray i) = 0 := by decide

/-- The positivity gap on the Cabello set: `rho2` is nonnegative on all 18 rays and sums to
`1 = tr rho2` on all nine contexts (`16 = 4 * 4` after scaling), yet takes the value `-1/2`
at `(2, 1, 0, 0)`, so it is not positive semidefinite. -/
theorem cabello_positivity_gap :
    (∀ i : Fin 18, 0 ≤ gapForm (recoord (ray i))) ∧
    (∀ k : Fin 9, gapTerm (context k).a + gapTerm (context k).b + gapTerm (context k).c +
      gapTerm (context k).d = 16) ∧
    gapForm ⟨2, 1, 0, 0⟩ = -2 := by decide

/-- The H020 table read in its own coordinates gives the same nonnegativity. -/
theorem h020_gap_nonneg : ∀ i : Fin 18, 0 ≤ gapForm (h020Ray i) := by decide

/-! ## Positivity gap on the Peres rays -/

/-- The 24 Peres rays: entries in `{-1, 0, 1}`, one, two or four nonzero entries, first
nonzero entry `1`. -/
def peresRays : List Vec4 :=
  [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 1⟩,
   ⟨0, 1, -1, 0⟩, ⟨0, 1, 0, -1⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 1⟩,
   ⟨0, 1, 1, 0⟩, ⟨1, -1, -1, -1⟩, ⟨1, -1, -1, 1⟩, ⟨1, -1, 0, 0⟩,
   ⟨1, -1, 1, -1⟩, ⟨1, -1, 1, 1⟩, ⟨1, 0, -1, 0⟩, ⟨1, 0, 0, -1⟩,
   ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, -1, -1⟩,
   ⟨1, 1, -1, 1⟩, ⟨1, 1, 0, 0⟩, ⟨1, 1, 1, -1⟩, ⟨1, 1, 1, 1⟩]

/-- The 24 orthogonal bases of the Peres rays. -/
def peresBases : List (List Vec4) :=
  [[⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩],
   [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨1, -1, 0, 0⟩, ⟨1, 1, 0, 0⟩],
   [⟨0, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨1, 0, 0, 0⟩],
   [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩],
   [⟨0, 0, 1, -1⟩, ⟨0, 0, 1, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩],
   [⟨0, 0, 1, -1⟩, ⟨0, 0, 1, 1⟩, ⟨1, -1, 0, 0⟩, ⟨1, 1, 0, 0⟩],
   [⟨0, 0, 1, -1⟩, ⟨1, -1, -1, -1⟩, ⟨1, -1, 1, 1⟩, ⟨1, 1, 0, 0⟩],
   [⟨0, 0, 1, -1⟩, ⟨1, -1, 0, 0⟩, ⟨1, 1, -1, -1⟩, ⟨1, 1, 1, 1⟩],
   [⟨0, 0, 1, 0⟩, ⟨0, 1, 0, -1⟩, ⟨0, 1, 0, 1⟩, ⟨1, 0, 0, 0⟩],
   [⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, -1⟩, ⟨1, 0, 0, 1⟩],
   [⟨0, 0, 1, 1⟩, ⟨1, -1, -1, 1⟩, ⟨1, -1, 1, -1⟩, ⟨1, 1, 0, 0⟩],
   [⟨0, 0, 1, 1⟩, ⟨1, -1, 0, 0⟩, ⟨1, 1, -1, 1⟩, ⟨1, 1, 1, -1⟩],
   [⟨0, 1, -1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨1, 0, 0, 1⟩],
   [⟨0, 1, -1, 0⟩, ⟨1, -1, -1, -1⟩, ⟨1, 0, 0, 1⟩, ⟨1, 1, 1, -1⟩],
   [⟨0, 1, -1, 0⟩, ⟨1, -1, -1, 1⟩, ⟨1, 0, 0, -1⟩, ⟨1, 1, 1, 1⟩],
   [⟨0, 1, 0, -1⟩, ⟨0, 1, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩],
   [⟨0, 1, 0, -1⟩, ⟨1, -1, -1, -1⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, -1, 1⟩],
   [⟨0, 1, 0, -1⟩, ⟨1, -1, 1, -1⟩, ⟨1, 0, -1, 0⟩, ⟨1, 1, 1, 1⟩],
   [⟨0, 1, 0, 1⟩, ⟨1, -1, -1, 1⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, -1, -1⟩],
   [⟨0, 1, 0, 1⟩, ⟨1, -1, 1, 1⟩, ⟨1, 0, -1, 0⟩, ⟨1, 1, 1, -1⟩],
   [⟨0, 1, 1, 0⟩, ⟨1, -1, 1, -1⟩, ⟨1, 0, 0, 1⟩, ⟨1, 1, -1, -1⟩],
   [⟨0, 1, 1, 0⟩, ⟨1, -1, 1, 1⟩, ⟨1, 0, 0, -1⟩, ⟨1, 1, -1, 1⟩],
   [⟨1, -1, -1, -1⟩, ⟨1, -1, 1, 1⟩, ⟨1, 1, -1, 1⟩, ⟨1, 1, 1, -1⟩],
   [⟨1, -1, -1, 1⟩, ⟨1, -1, 1, -1⟩, ⟨1, 1, -1, -1⟩, ⟨1, 1, 1, 1⟩]]

/-- Pairwise orthogonality of a list of vectors (distinct slots). -/
def pairwiseOrth : List Vec4 → Bool
  | [] => true
  | u :: rest => rest.all (fun v => CabelloParity.dot u v == 0) && pairwiseOrth rest

/-- The normalized `4 rho2` sum over a basis, scaled by `4`. -/
def basisGapSum (b : List Vec4) : Int :=
  (b.map fun p => gapForm p * (4 / norm4 p)).foldl (· + ·) 0

/-- The Peres table: 24 rays, 24 bases of four pairwise orthogonal rays from the table;
`rho2` is nonnegative on every ray and sums to `1` on every basis. -/
theorem peres_positivity_gap :
    peresRays.length = 24 ∧ peresBases.length = 24 ∧
    peresBases.all (fun b => b.length == 4 && pairwiseOrth b && b.all (peresRays.contains ·)) ∧
    peresRays.all (fun p => decide (0 ≤ gapForm p) && 4 % norm4 p == 0) ∧
    peresBases.all (fun b => basisGapSum b == 16) := by decide

/-! ## Dimension two: frame additivity is a pair condition -/

/-- An integer vector `(x, y)`. -/
structure Vec2 where
  x : Int
  y : Int
deriving DecidableEq, Repr

/-- The binary ray function on `Q^2`: `1` when `y = 0` or `x y > 0`, and `0` when `x = 0`
or `x y < 0`. -/
def binary (v : Vec2) : Int := if v.y = 0 then 1 else if 0 < v.x * v.y then 1 else 0

theorem binary_values (v : Vec2) : binary v = 0 ∨ binary v = 1 := by
  unfold binary; split <;> (try split) <;> simp

/-- A nonzero vector of the plane. -/
def Vec2.NonZero (v : Vec2) : Prop := v.x ≠ 0 ∨ v.y ≠ 0

/-- Product sign facts for a nonzero orthogonal pair in the plane. -/
private theorem pair_product_sign {a b c d : Int} (hv : c ≠ 0 ∨ d ≠ 0)
    (hab : a * b ≠ 0) (h : a * c + b * d = 0) :
    (0 < a * b → c * d < 0) ∧ (a * b < 0 → 0 < c * d) := by
  have key : (a * b) * (c * d) = - ((b * d) * (b * d)) := by
    have hac : a * c = - (b * d) := by omega
    calc (a * b) * (c * d) = (a * c) * (b * d) := by int_ring
      _ = - (b * d) * (b * d) := by rw [hac]
      _ = - ((b * d) * (b * d)) := by int_ring
  have hb : b ≠ 0 := by intro hb; apply hab; rw [hb]; int_ring
  have ha : a ≠ 0 := by intro ha; apply hab; rw [ha]; int_ring
  have hcd : c * d ≠ 0 := by
    intro hcd
    rcases int_mul_eq_zero hcd with hc | hd
    · rw [hc] at h
      have : b * d = 0 := by rw [← h]; int_ring
      rcases int_mul_eq_zero this with h1 | h1
      · exact hb h1
      · rcases hv with e | e
        · exact e hc
        · exact e h1
    · rw [hd] at h
      have : a * c = 0 := by rw [← h]; int_ring
      rcases int_mul_eq_zero this with h1 | h1
      · exact ha h1
      · rcases hv with e | e
        · exact e h1
        · exact e hd
  have hsq := int_sq_nonneg (b * d)
  constructor
  · intro hp
    if hn : c * d < 0 then exact hn
    else
      have hq : 0 < c * d := by omega
      have := Int.mul_pos hp hq
      omega
  · intro hn
    if hp : 0 < c * d then exact hp
    else
      have hq : 0 < -(c * d) := by omega
      have hn' : 0 < -(a * b) := by omega
      have := Int.mul_pos hn' hq
      have e : -(a * b) * -(c * d) = (a * b) * (c * d) := by int_ring
      omega

/-- Frame additivity in the plane: on every nonzero orthogonal pair the binary values sum
to `1`. -/
theorem binary_frame {u v : Vec2} (hu : u.NonZero) (hv : v.NonZero)
    (h : u.x * v.x + u.y * v.y = 0) : binary u + binary v = 1 := by
  unfold Vec2.NonZero at hu hv
  unfold binary
  if huy : u.y = 0 then
    have hux : u.x ≠ 0 := by
      rcases hu with e | e
      · exact e
      · exact absurd huy e
    rw [huy] at h
    have hvx : u.x * v.x = 0 := by rw [← h]; int_ring
    have hvx' : v.x = 0 := (int_mul_eq_zero hvx).resolve_left hux
    have hvy : v.y ≠ 0 := by
      rcases hv with e | e
      · exact absurd hvx' e
      · exact e
    rw [hvx']
    simp [huy, hvy]
  else if hux : u.x = 0 then
    rw [hux] at h
    have hvy : u.y * v.y = 0 := by rw [← h]; int_ring
    have hvy' : v.y = 0 := (int_mul_eq_zero hvy).resolve_left huy
    have hp : ¬ 0 < u.x * u.y := by rw [hux]; simp
    simp [huy, hp, hvy']
  else
    have hab : u.x * u.y ≠ 0 := by
      intro e; rcases int_mul_eq_zero e with e | e
      · exact hux e
      · exact huy e
    obtain ⟨h1, h2⟩ := pair_product_sign hv hab h
    have hvy : v.y ≠ 0 := by
      intro hy
      rw [hy] at h
      have : u.x * v.x = 0 := by rw [← h]; int_ring
      have hvx := (int_mul_eq_zero this).resolve_left hux
      rcases hv with e | e
      · exact e hvx
      · exact e hy
    clear hu hv
    if hp : 0 < u.x * u.y then
      have := h1 hp
      have hn : ¬ 0 < v.x * v.y := by clear h1 h2; omega
      simp [huy, hp, hvy, hn]
    else
      have hn : u.x * u.y < 0 := by clear h1 h2; omega
      have := h2 hn
      simp [huy, hp, hvy, this]

/-- The binary function is invariant under nonzero integer scaling. -/
theorem binary_smul {k : Int} (hk : k ≠ 0) (v : Vec2) :
    binary ⟨k * v.x, k * v.y⟩ = binary v := by
  have hkk := int_sq_pos hk
  have e : k * v.x * (k * v.y) = (k * k) * (v.x * v.y) := by int_ring
  have hy : k * v.y = 0 ↔ v.y = 0 := by
    constructor
    · intro h; exact (int_mul_eq_zero h).resolve_left hk
    · intro h; rw [h]; int_ring
  have hs : 0 < k * v.x * (k * v.y) ↔ 0 < v.x * v.y := by
    rw [e]
    constructor
    · intro h
      if hp : 0 < v.x * v.y then exact hp
      else
        have : 0 ≤ -(v.x * v.y) := by omega
        have := Int.mul_nonneg (Int.le_of_lt hkk) this
        have e2 : k * k * -(v.x * v.y) = -((k * k) * (v.x * v.y)) := by int_ring
        omega
    · intro h; exact Int.mul_pos hkk h
  unfold binary
  simp only [hy, hs]

/-- No rational symmetric form represents the binary function: the rays `(1, 0)`, `(0, 1)`,
`(1, 1)`, `(1, 2)` already force `0 = n`. Denominators are cleared by the common factor `n`. -/
theorem binary_not_quadratic :
    ¬ ∃ n a b c : Int, n ≠ 0 ∧ ∀ v : Vec2, v.NonZero →
      a * (v.x * v.x) + 2 * b * (v.x * v.y) + c * (v.y * v.y) =
        n * binary v * (v.x * v.x + v.y * v.y) := by
  intro ⟨n, a, b, c, hn, h⟩
  have h1 := h ⟨1, 0⟩ (by unfold Vec2.NonZero; decide)
  have h2 := h ⟨0, 1⟩ (by unfold Vec2.NonZero; decide)
  have h3 := h ⟨1, 1⟩ (by unfold Vec2.NonZero; decide)
  have h4 := h ⟨1, 2⟩ (by unfold Vec2.NonZero; decide)
  simp [binary] at h1 h2 h3 h4
  omega

/-- A vector `(x, y)` of `Z[i]^2`, as `x = xr + i xi`, `y = yr + i yi`. -/
structure GVec2 where
  xr : Int
  xi : Int
  yr : Int
  yi : Int
deriving DecidableEq, Repr

/-- `conj(x) * y` for Gaussian integers, as (real part, imaginary part). -/
def gConjMulRe (pr pi qr qi : Int) : Int := pr * qr + pi * qi
def gConjMulIm (pr pi qr qi : Int) : Int := pr * qi - pi * qr

/-- The Hermitian inner product `conj(u_1) v_1 + conj(u_2) v_2` vanishes. -/
def GVec2.Orth (u v : GVec2) : Prop :=
  gConjMulRe u.xr u.xi v.xr v.xi + gConjMulRe u.yr u.yi v.yr v.yi = 0 ∧
  gConjMulIm u.xr u.xi v.xr v.xi + gConjMulIm u.yr u.yi v.yr v.yi = 0

def GVec2.NonZero (v : GVec2) : Prop := ¬ (v.xr = 0 ∧ v.xi = 0 ∧ v.yr = 0 ∧ v.yi = 0)

/-- Twice the axis function on `Q(i)^2`: `2` on `y = 0`, `0` on `x = 0`, `1` otherwise. -/
def axis2 (v : GVec2) : Int :=
  if v.yr = 0 ∧ v.yi = 0 then 2 else if v.xr = 0 ∧ v.xi = 0 then 0 else 1

/-- `conj(p) q = 0` with `p ≠ 0` forces `q = 0` in `Z[i]`. -/
private theorem gauss_conj_mul_zero {pr pi qr qi : Int} (hp : ¬ (pr = 0 ∧ pi = 0))
    (h1 : gConjMulRe pr pi qr qi = 0) (h2 : gConjMulIm pr pi qr qi = 0) : qr = 0 ∧ qi = 0 := by
  unfold gConjMulRe at h1; unfold gConjMulIm at h2
  have hn : 0 < pr * pr + pi * pi := by
    have := int_sq_nonneg pr; have := int_sq_nonneg pi
    if h : pr = 0 then
      have : pi ≠ 0 := fun e => hp ⟨h, e⟩
      have := int_sq_pos this; omega
    else have := int_sq_pos h; omega
  have er : (pr * pr + pi * pi) * qr = pr * (pr * qr + pi * qi) - pi * (pr * qi - pi * qr) := by
    int_ring
  have ei : (pr * pr + pi * pi) * qi = pi * (pr * qr + pi * qi) + pr * (pr * qi - pi * qr) := by
    int_ring
  rw [h1, h2] at er ei
  simp only [Int.mul_zero, Int.sub_zero, Int.add_zero] at er ei
  exact ⟨(int_mul_eq_zero er).resolve_left (by omega), (int_mul_eq_zero ei).resolve_left (by omega)⟩

/-- Frame additivity of the axis function on `Q(i)^2`: on every nonzero orthogonal pair the
doubled values sum to `2`, so the values `1, 0, 1/2` sum to `1`. -/
theorem axis2_frame {u v : GVec2} (hu : u.NonZero) (hv : v.NonZero) (h : u.Orth v) :
    axis2 u + axis2 v = 2 := by
  obtain ⟨hre, him⟩ := h
  unfold GVec2.NonZero at hu hv
  unfold axis2
  if huy : u.yr = 0 ∧ u.yi = 0 then
    have hux : ¬ (u.xr = 0 ∧ u.xi = 0) := fun e => hu ⟨e.1, e.2, huy.1, huy.2⟩
    have hre' : gConjMulRe u.xr u.xi v.xr v.xi = 0 := by
      simp only [gConjMulRe, huy.1, huy.2] at hre ⊢; simpa using hre
    have him' : gConjMulIm u.xr u.xi v.xr v.xi = 0 := by
      simp only [gConjMulIm, huy.1, huy.2] at him ⊢; simpa using him
    have hvx := gauss_conj_mul_zero hux hre' him'
    have hvy : ¬ (v.yr = 0 ∧ v.yi = 0) := fun e => hv ⟨hvx.1, hvx.2, e.1, e.2⟩
    simp [huy, hvy, hvx]
  else if hux : u.xr = 0 ∧ u.xi = 0 then
    have hre' : gConjMulRe u.yr u.yi v.yr v.yi = 0 := by
      simp only [gConjMulRe, hux.1, hux.2] at hre ⊢; simpa using hre
    have him' : gConjMulIm u.yr u.yi v.yr v.yi = 0 := by
      simp only [gConjMulIm, hux.1, hux.2] at him ⊢; simpa using him
    have hvy := gauss_conj_mul_zero huy hre' him'
    simp [huy, hux, hvy]
  else
    have hvx : ¬ (v.xr = 0 ∧ v.xi = 0) := by
      intro e
      have hre' : gConjMulRe u.yr u.yi v.yr v.yi = 0 := by
        simp only [gConjMulRe, e.1, e.2] at hre ⊢; simpa using hre
      have him' : gConjMulIm u.yr u.yi v.yr v.yi = 0 := by
        simp only [gConjMulIm, e.1, e.2] at him ⊢; simpa using him
      have hvy := gauss_conj_mul_zero huy hre' him'
      exact hv ⟨e.1, e.2, hvy.1, hvy.2⟩
    have hvy : ¬ (v.yr = 0 ∧ v.yi = 0) := by
      intro e
      have hre' : gConjMulRe u.xr u.xi v.xr v.xi = 0 := by
        simp only [gConjMulRe, e.1, e.2] at hre ⊢; simpa using hre
      have him' : gConjMulIm u.xr u.xi v.xr v.xi = 0 := by
        simp only [gConjMulIm, e.1, e.2] at him ⊢; simpa using him
      have hvx' := gauss_conj_mul_zero hux hre' him'
      exact hvx hvx'
    simp [huy, hux, hvx, hvy]

/-- No Gaussian-rational Hermitian form `d1 |x|^2 + d2 |y|^2 + 2 Re(conj(rho12) ...)`
represents the axis function: `(1, 0)`, `(0, 1)`, `(1, 1)`, `(2, 1)` force `n = 0`. -/
theorem axis2_not_quadratic :
    ¬ ∃ n d1 d2 ar ai : Int, n ≠ 0 ∧ ∀ v : GVec2, v.NonZero →
      2 * (d1 * (v.xr * v.xr + v.xi * v.xi) + d2 * (v.yr * v.yr + v.yi * v.yi) +
        2 * (ar * gConjMulRe v.xr v.xi v.yr v.yi - ai * gConjMulIm v.xr v.xi v.yr v.yi)) =
        n * axis2 v * (v.xr * v.xr + v.xi * v.xi + v.yr * v.yr + v.yi * v.yi) := by
  intro ⟨n, d1, d2, ar, ai, hn, h⟩
  have h1 := h ⟨1, 0, 0, 0⟩ (by unfold GVec2.NonZero; decide)
  have h2 := h ⟨0, 0, 1, 0⟩ (by unfold GVec2.NonZero; decide)
  have h3 := h ⟨1, 0, 1, 0⟩ (by unfold GVec2.NonZero; decide)
  have h4 := h ⟨2, 0, 1, 0⟩ (by unfold GVec2.NonZero; decide)
  simp [axis2, gConjMulRe, gConjMulIm] at h1 h2 h3 h4
  omega

/-! ## Parity residues -/

theorem emod_two_cases (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by omega

/-- Product parity: `x y` is odd exactly when both factors are odd. -/
theorem mul_emod_two (x y : Int) :
    x * y % 2 = if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0 := by
  have h := Int.mul_emod x y 2
  rcases emod_two_cases x with hx | hx <;> rcases emod_two_cases y with hy | hy <;>
    simp [hx, hy] at h ⊢ <;> omega

/-- Squares modulo `4`: an even square is `0`, an odd square is `1`. -/
theorem sq_emod_four (x : Int) : x * x % 4 = if x % 2 = 1 then 1 else 0 := by
  have h := Int.mul_emod x x 4
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with h4 | h4 | h4 | h4 <;> rw [h4] at h <;>
    (have : x % 2 = (x % 4) % 2 := by omega) <;> simp [h4] at this <;> simp [this] <;> omega

/-! ## A two-valued frame function on the rational sphere -/

/-- A sphere ray: not all coordinates even, and `a^2 + b^2 + c^2` a perfect square. Every
rational point of the unit sphere `S^2` has such a representative. -/
def IsSphereRay (v : Vec3) : Prop :=
  (v.a % 2 = 1 ∨ v.b % 2 = 1 ∨ v.c % 2 = 1) ∧ ∃ n : Int, v.normSq = n * n

/-- The parity function: `1` if the third coordinate is odd, `0` otherwise. -/
def parity (v : Vec3) : Int := if v.c % 2 = 1 then 1 else 0

/-- A sphere ray has exactly one odd coordinate. Squares modulo `4` suffice: two odd
coordinates give `2 (mod 4)` and three give `3 (mod 4)`, neither a square residue. -/
theorem sphere_ray_one_odd {v : Vec3} (hv : IsSphereRay v) :
    (v.a % 2 = 1 ∧ v.b % 2 = 0 ∧ v.c % 2 = 0) ∨ (v.a % 2 = 0 ∧ v.b % 2 = 1 ∧ v.c % 2 = 0) ∨
      (v.a % 2 = 0 ∧ v.b % 2 = 0 ∧ v.c % 2 = 1) := by
  obtain ⟨hne, n, hn⟩ := hv
  unfold normSq at hn
  have ha := sq_emod_four v.a; have hb := sq_emod_four v.b
  have hc := sq_emod_four v.c; have hm := sq_emod_four n
  rcases emod_two_cases v.a with h1 | h1 <;> rcases emod_two_cases v.b with h2 | h2 <;>
    rcases emod_two_cases v.c with h3 | h3 <;> rcases emod_two_cases n with h4 | h4 <;>
    simp only [h1, h2, h3, h4] at ha hb hc hm hne ⊢ <;> simp at ha hb hc hm hne ⊢ <;> omega

/-- Orthogonal sphere rays have their odd coordinates in different positions. -/
theorem sphere_odd_positions_differ {u v : Vec3} (hu : IsSphereRay u) (hv : IsSphereRay v)
    (h : u.dot v = 0) :
    ¬ ((u.a % 2 = 1 ∧ v.a % 2 = 1) ∨ (u.b % 2 = 1 ∧ v.b % 2 = 1) ∨
      (u.c % 2 = 1 ∧ v.c % 2 = 1)) := by
  have hu' := sphere_ray_one_odd hu
  have hv' := sphere_ray_one_odd hv
  have e1 := mul_emod_two u.a v.a; have e2 := mul_emod_two u.b v.b
  have e3 := mul_emod_two u.c v.c
  unfold dot at h
  have h2 : (u.a * v.a + u.b * v.b + u.c * v.c) % 2 = 0 := by rw [h]; rfl
  rcases hu' with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases hv' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    simp [a1, a2, a3, b1, b2, b3] at e1 e2 e3 ⊢ <;> omega

/-- Frame additivity: on every pairwise orthogonal triple of sphere rays the parity values
sum to `1`. -/
theorem parity_frame {u v w : Vec3} (hu : IsSphereRay u) (hv : IsSphereRay v)
    (hw : IsSphereRay w) (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0) :
    parity u + parity v + parity w = 1 := by
  have pu := sphere_ray_one_odd hu; have pv := sphere_ray_one_odd hv
  have pw := sphere_ray_one_odd hw
  have duv := sphere_odd_positions_differ hu hv huv
  have duw := sphere_odd_positions_differ hu hw huw
  have dvw := sphere_odd_positions_differ hv hw hvw
  unfold parity
  rcases pu with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases pv with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    rcases pw with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;>
    simp [a1, a2, a3, b1, b2, b3, c1, c2, c3] at duv duw dvw ⊢

theorem parity_values (v : Vec3) : parity v = 0 ∨ parity v = 1 := by
  unfold parity; split <;> simp

/-- Odd scaling preserves the parity value, so `parity` is a function of the rational ray. -/
theorem parity_odd_smul {k : Int} (hk : k % 2 = 1) (v : Vec3) :
    parity (smul k v) = parity v := by
  have e := mul_emod_two k v.c
  simp only [parity, smul]
  rcases emod_two_cases v.c with h | h <;> simp [hk, h] at e ⊢ <;> simp [e]

/-- An orthogonal frame of sphere rays with all three parity patterns, so `parity_frame`
is not vacuous. -/
theorem sphere_frame_fixture :
    IsSphereRay ⟨3, 4, 0⟩ ∧ IsSphereRay ⟨-4, 3, 0⟩ ∧ IsSphereRay ⟨0, 0, 1⟩ ∧
      dot ⟨3, 4, 0⟩ ⟨-4, 3, 0⟩ = 0 ∧ dot ⟨3, 4, 0⟩ ⟨0, 0, 1⟩ = 0 ∧
      dot ⟨-4, 3, 0⟩ ⟨0, 0, 1⟩ = 0 ∧
      parity ⟨3, 4, 0⟩ = 0 ∧ parity ⟨-4, 3, 0⟩ = 0 ∧ parity ⟨0, 0, 1⟩ = 1 :=
  ⟨⟨by decide, 5, by decide⟩, ⟨by decide, 5, by decide⟩, ⟨by decide, 1, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- No rational symmetric form `Q` has `Q(v) = parity v * N(v)` on all sphere rays; six rays
force `n = 0` after clearing denominators by `n`. The first five rays alone are consistent
(`parity_five_ray_form`). -/
theorem parity_not_quadratic :
    ¬ ∃ n r00 r11 r22 r01 r02 r12 : Int, n ≠ 0 ∧ ∀ v : Vec3, IsSphereRay v →
      r00 * (v.a * v.a) + r11 * (v.b * v.b) + r22 * (v.c * v.c) + 2 * r01 * (v.a * v.b) +
        2 * r02 * (v.a * v.c) + 2 * r12 * (v.b * v.c) = n * parity v * v.normSq := by
  intro ⟨n, r00, r11, r22, r01, r02, r12, hn, h⟩
  have h1 := h ⟨1, 0, 0⟩ ⟨by decide, 1, by decide⟩
  have h2 := h ⟨0, 1, 0⟩ ⟨by decide, 1, by decide⟩
  have h3 := h ⟨0, 0, 1⟩ ⟨by decide, 1, by decide⟩
  have h4 := h ⟨3, 4, 0⟩ ⟨by decide, 5, by decide⟩
  have h5 := h ⟨0, 3, 4⟩ ⟨by decide, 5, by decide⟩
  have h6 := h ⟨0, 4, 3⟩ ⟨by decide, 5, by decide⟩
  simp [parity, normSq] at h1 h2 h3 h4 h5 h6
  omega

/-- Negative control for the six-ray certificate: on the first five rays the form with
`3 r22 = 3`, `3 r12 = -2` (denominator `3`) and all other entries `0` matches. -/
theorem parity_five_ray_form :
    ∀ v ∈ [(⟨1, 0, 0⟩ : Vec3), ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨3, 4, 0⟩, ⟨0, 3, 4⟩],
      3 * (v.c * v.c) + 2 * (-2) * (v.b * v.c) = 3 * parity v * v.normSq := by decide

/-! ## The exotic frame function on all rational rays of `Q^3` -/

/-- A rational ray of `Q^3`: an integer vector whose coordinates are not all even. -/
def IsRay (v : Vec3) : Prop := v.a % 2 = 1 ∨ v.b % 2 = 1 ∨ v.c % 2 = 1

/-- For two odd integers: `-1` if they are congruent modulo `4`, else `+1`. -/
def pairSign (x y : Int) : Int := if (x - y) % 4 = 0 then -1 else 1

/-- `pairSign` of the two odd coordinates when exactly two coordinates are odd, else `0`. -/
def sgn (v : Vec3) : Int :=
  if v.a % 2 = 1 ∧ v.b % 2 = 1 ∧ v.c % 2 = 0 then pairSign v.a v.b
  else if v.a % 2 = 1 ∧ v.b % 2 = 0 ∧ v.c % 2 = 1 then pairSign v.a v.c
  else if v.a % 2 = 0 ∧ v.b % 2 = 1 ∧ v.c % 2 = 1 then pairSign v.b v.c
  else 0

/-- The exotic function, scaled by `3`: `exotic3 v = 1 + sgn v`, so `exotic = exotic3 / 3`
takes the values `0, 1/3, 2/3`. -/
def exotic3 (v : Vec3) : Int := 1 + sgn v

/-- The parity pattern of a vector, as three Booleans. -/
def pattern (v : Vec3) : Bool × Bool × Bool :=
  (decide (v.a % 2 = 1), decide (v.b % 2 = 1), decide (v.c % 2 = 1))

/-- Exactly two `true` entries. -/
def weightTwo : Bool × Bool × Bool → Bool
  | (true, true, false) => true
  | (true, false, true) => true
  | (false, true, true) => true
  | _ => false

/-- The `F_2` pairing of two patterns is `0`. -/
def orthF2 (p q : Bool × Bool × Bool) : Bool :=
  ((p.1 && q.1) ^^ (p.2.1 && q.2.1) ^^ (p.2.2 && q.2.2)) == false

/-- The pattern classification of an `F_2`-orthogonal triple of nonzero patterns: either no
weight-two pattern occurs, or one weight-two pattern occurs exactly twice beside a pattern
that is not of weight two, or three times. Decided over the `2^9` Boolean patterns. -/
theorem pattern_triples : ∀ p1 p2 p3 q1 q2 q3 r1 r2 r3 : Bool,
    (p1, p2, p3) ≠ (false, false, false) → (q1, q2, q3) ≠ (false, false, false) →
    (r1, r2, r3) ≠ (false, false, false) →
    orthF2 (p1, p2, p3) (q1, q2, q3) = true → orthF2 (p1, p2, p3) (r1, r2, r3) = true →
    orthF2 (q1, q2, q3) (r1, r2, r3) = true →
    (weightTwo (p1, p2, p3) = false ∧ weightTwo (q1, q2, q3) = false ∧
      weightTwo (r1, r2, r3) = false) ∨
    ((p1, p2, p3) = (q1, q2, q3) ∧ weightTwo (p1, p2, p3) = true ∧
      weightTwo (r1, r2, r3) = false) ∨
    ((p1, p2, p3) = (r1, r2, r3) ∧ weightTwo (p1, p2, p3) = true ∧
      weightTwo (q1, q2, q3) = false) ∨
    ((q1, q2, q3) = (r1, r2, r3) ∧ weightTwo (q1, q2, q3) = true ∧
      weightTwo (p1, p2, p3) = false) ∨
    ((p1, p2, p3) = (q1, q2, q3) ∧ (q1, q2, q3) = (r1, r2, r3) ∧
      weightTwo (p1, p2, p3) = true) := by decide

theorem pattern_nonzero {v : Vec3} (hv : IsRay v) : pattern v ≠ (false, false, false) := by
  intro h
  simp only [pattern, Prod.mk.injEq, decide_eq_false_iff_not] at h
  rcases hv with e | e | e
  · exact h.1 e
  · exact h.2.1 e
  · exact h.2.2 e

/-- Orthogonality reduces modulo `2` to `F_2`-orthogonality of the patterns. -/
theorem pattern_orth {u v : Vec3} (h : u.dot v = 0) : orthF2 (pattern u) (pattern v) = true := by
  have e1 := mul_emod_two u.a v.a; have e2 := mul_emod_two u.b v.b
  have e3 := mul_emod_two u.c v.c
  unfold dot at h
  have h2 : (u.a * v.a + u.b * v.b + u.c * v.c) % 2 = 0 := by rw [h]; rfl
  simp only [orthF2, pattern]
  rcases emod_two_cases u.a with a1 | a1 <;> rcases emod_two_cases u.b with a2 | a2 <;>
    rcases emod_two_cases u.c with a3 | a3 <;> rcases emod_two_cases v.a with b1 | b1 <;>
    rcases emod_two_cases v.b with b2 | b2 <;> rcases emod_two_cases v.c with b3 | b3 <;>
    simp [a1, a2, a3, b1, b2, b3] at e1 e2 e3 ⊢ <;> omega

theorem sgn_of_not_weightTwo {v : Vec3} (h : weightTwo (pattern v) = false) : sgn v = 0 := by
  unfold sgn
  rcases emod_two_cases v.a with a1 | a1 <;> rcases emod_two_cases v.b with a2 | a2 <;>
    rcases emod_two_cases v.c with a3 | a3 <;> simp [pattern, weightTwo, a1, a2, a3] at h ⊢

/-- The key congruence modulo `4`: for odd `a, b, c, d`, even `e, f` and
`a c + b d + e f = 0`, exactly one of `a = b`, `c = d` holds modulo `4`. -/
theorem pairSign_cancel {a b c d e f : Int} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hc : c % 2 = 1) (hd : d % 2 = 1) (he : e % 2 = 0) (hf : f % 2 = 0)
    (h : a * c + b * d + e * f = 0) : pairSign a b + pairSign c d = 0 := by
  have hef : e * f % 4 = 0 := by
    have hm := Int.mul_emod e f 4
    have he4 : e % 4 = 0 ∨ e % 4 = 2 := by omega
    have hf4 : f % 4 = 0 ∨ f % 4 = 2 := by omega
    rcases he4 with h1 | h1 <;> rcases hf4 with h2 | h2 <;> rw [h1, h2] at hm <;> simpa using hm
  have hac := Int.mul_emod a c 4
  have hbd := Int.mul_emod b d 4
  have hsum : (a * c + b * d) % 4 = 0 := by omega
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by omega
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
  unfold pairSign
  rw [Int.sub_emod a b 4, Int.sub_emod c d 4]
  rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4 <;> rcases hc4 with hc4 | hc4 <;>
    rcases hd4 with hd4 | hd4 <;> rw [ha4, hc4] at hac <;> rw [hb4, hd4] at hbd <;>
    simp at hac hbd <;> simp [ha4, hb4, hc4, hd4] <;> omega

private theorem even_of_iff {x y : Int} (t : x % 2 = 1 ↔ y % 2 = 1) (hx : x % 2 = 0) :
    y % 2 = 0 := by
  rcases emod_two_cases y with e | e
  · exact e
  · rw [t.mpr e] at hx; exact absurd hx (by decide)

/-- Two orthogonal rays with the same weight-two pattern have opposite signs. -/
theorem sgn_pair_cancel {u v : Vec3} (h : u.dot v = 0) (hp : pattern u = pattern v)
    (hw : weightTwo (pattern u) = true) : sgn u + sgn v = 0 := by
  unfold dot at h
  have hw' : (u.a % 2 = 1 ∧ u.b % 2 = 1 ∧ u.c % 2 = 0) ∨ (u.a % 2 = 1 ∧ u.b % 2 = 0 ∧ u.c % 2 = 1) ∨
      (u.a % 2 = 0 ∧ u.b % 2 = 1 ∧ u.c % 2 = 1) := by
    rcases emod_two_cases u.a with a1 | a1 <;> rcases emod_two_cases u.b with a2 | a2 <;>
      rcases emod_two_cases u.c with a3 | a3 <;> simp [pattern, weightTwo, a1, a2, a3] at hw ⊢
  simp only [pattern, Prod.mk.injEq, decide_eq_decide] at hp
  obtain ⟨t1, t2, t3⟩ := hp
  rcases hw' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have g1 := t1.mp h1
    have g2 := t2.mp h2
    have g3 := even_of_iff t3 h3
    have hs : sgn u = pairSign u.a u.b := by simp [sgn, h1, h2, h3]
    have hs' : sgn v = pairSign v.a v.b := by simp [sgn, g1, g2, g3]
    rw [hs, hs']
    exact pairSign_cancel h1 h2 g1 g2 h3 g3 h
  · have g1 := t1.mp h1
    have g2 := even_of_iff t2 h2
    have g3 := t3.mp h3
    have hs : sgn u = pairSign u.a u.c := by simp [sgn, h1, h2, h3]
    have hs' : sgn v = pairSign v.a v.c := by simp [sgn, g1, g2, g3]
    rw [hs, hs']
    clear t1 t2 t3
    exact pairSign_cancel h1 h3 g1 g3 h2 g2 (by omega)
  · have g1 := even_of_iff t1 h1
    have g2 := t2.mp h2
    have g3 := t3.mp h3
    have hs : sgn u = pairSign u.b u.c := by simp [sgn, h1, h2, h3]
    have hs' : sgn v = pairSign v.b v.c := by simp [sgn, g1, g2, g3]
    rw [hs, hs']
    clear t1 t2 t3
    exact pairSign_cancel h2 h3 g2 g3 h1 g1 (by omega)

theorem pairSign_values (x y : Int) : pairSign x y = -1 ∨ pairSign x y = 1 := by
  unfold pairSign; split <;> simp

theorem sgn_values (v : Vec3) : sgn v = -1 ∨ sgn v = 0 ∨ sgn v = 1 := by
  unfold sgn
  split
  · rcases pairSign_values v.a v.b with h | h <;> simp [h]
  · split
    · rcases pairSign_values v.a v.c with h | h <;> simp [h]
    · split
      · rcases pairSign_values v.b v.c with h | h <;> simp [h]
      · simp

/-- Frame additivity of the sign: on every pairwise orthogonal triple of rational rays the
signs sum to `0`. -/
theorem sgn_frame_sum {u v w : Vec3} (hu : IsRay u) (hv : IsRay v) (hw : IsRay w)
    (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0) :
    sgn u + sgn v + sgn w = 0 := by
  have cls := pattern_triples (pattern u).1 (pattern u).2.1 (pattern u).2.2
    (pattern v).1 (pattern v).2.1 (pattern v).2.2 (pattern w).1 (pattern w).2.1 (pattern w).2.2
    (pattern_nonzero hu) (pattern_nonzero hv) (pattern_nonzero hw)
    (pattern_orth huv) (pattern_orth huw) (pattern_orth hvw)
  have hvu : v.dot u = 0 := by unfold dot at huv ⊢; rw [← huv]; int_ring
  have hwu : w.dot u = 0 := by unfold dot at huw ⊢; rw [← huw]; int_ring
  have hwv : w.dot v = 0 := by unfold dot at hvw ⊢; rw [← hvw]; int_ring
  rcases cls with ⟨h1, h2, h3⟩ | ⟨e, h1, h3⟩ | ⟨e, h1, h2⟩ | ⟨e, h2, h1⟩ | ⟨e, e', h1⟩
  · rw [sgn_of_not_weightTwo h1, sgn_of_not_weightTwo h2, sgn_of_not_weightTwo h3]; rfl
  · rw [sgn_of_not_weightTwo h3, sgn_pair_cancel huv e h1]; rfl
  · have := sgn_pair_cancel huw e h1
    rw [sgn_of_not_weightTwo h2]; omega
  · have := sgn_pair_cancel hvw e h2
    rw [sgn_of_not_weightTwo h1]; omega
  · have eu : pattern u = pattern v := e
    have ev : pattern v = pattern w := e'
    have hv1 : weightTwo (pattern v) = true := eu ▸ h1
    have c1 := sgn_pair_cancel huv eu h1
    have c2 := sgn_pair_cancel huw (eu.trans ev) h1
    have c3 := sgn_pair_cancel hvw ev hv1
    omega

/-- Frame additivity of the exotic function: `exotic u + exotic v + exotic w = 1` on every
orthogonal triple of rational rays, stated with the factor `3` cleared. -/
theorem exotic_frame {u v w : Vec3} (hu : IsRay u) (hv : IsRay v) (hw : IsRay w)
    (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0) :
    exotic3 u + exotic3 v + exotic3 w = 3 := by
  have := sgn_frame_sum hu hv hw huv huw hvw
  unfold exotic3; omega

/-- The exotic values are `0, 1/3, 2/3` (scaled: `0, 1, 2`); in particular nonnegative. -/
theorem exotic_values (v : Vec3) : exotic3 v = 0 ∨ exotic3 v = 1 ∨ exotic3 v = 2 := by
  unfold exotic3; rcases sgn_values v with h | h | h <;> rw [h] <;> decide

/-- `pairSign` is invariant under a common odd scaling. -/
theorem pairSign_odd_smul {k : Int} (hk : k % 2 = 1) (x y : Int) :
    pairSign (k * x) (k * y) = pairSign x y := by
  have e : k * x - k * y = k * (x - y) := by int_ring
  have hm := Int.mul_emod k (x - y) 4
  have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
  have hxy : (x - y) % 4 = 0 ∨ (x - y) % 4 = 1 ∨ (x - y) % 4 = 2 ∨ (x - y) % 4 = 3 := by omega
  have h : (k * x - k * y) % 4 = 0 ↔ (x - y) % 4 = 0 := by
    rw [e]
    constructor <;> intro hh <;>
    rcases hk4 with hk4 | hk4 <;> rcases hxy with hxy | hxy | hxy | hxy <;>
      rw [hk4, hxy] at hm <;> simp at hm <;> omega
  unfold pairSign
  simp only [h]

/-- The sign is invariant under odd scaling (in particular under `v ↦ -v`), so `exotic` is a
function of the rational ray. -/
theorem sgn_odd_smul {k : Int} (hk : k % 2 = 1) (v : Vec3) : sgn (smul k v) = sgn v := by
  have ea := mul_emod_two k v.a; have eb := mul_emod_two k v.b
  have ec := mul_emod_two k v.c
  simp only [hk, true_and] at ea eb ec
  have ha : k * v.a % 2 = v.a % 2 := by
    rcases emod_two_cases v.a with h | h <;> simp [h] at ea <;> omega
  have hb : k * v.b % 2 = v.b % 2 := by
    rcases emod_two_cases v.b with h | h <;> simp [h] at eb <;> omega
  have hc : k * v.c % 2 = v.c % 2 := by
    rcases emod_two_cases v.c with h | h <;> simp [h] at ec <;> omega
  simp only [sgn, smul, ha, hb, hc, pairSign_odd_smul hk]

/-! ## Quadratic forms and the seven-ray kernel relation -/

/-- A symmetric `3 x 3` integer form; a rational form after a common denominator is
cleared. -/
structure Sym3 where
  r00 : Int
  r11 : Int
  r22 : Int
  r01 : Int
  r02 : Int
  r12 : Int
deriving DecidableEq, Repr

/-- The quadratic form `v^T r v`. -/
def Sym3.eval (r : Sym3) (v : Vec3) : Int :=
  r.r00 * (v.a * v.a) + r.r11 * (v.b * v.b) + r.r22 * (v.c * v.c) + 2 * r.r01 * (v.a * v.b) +
    2 * r.r02 * (v.a * v.c) + 2 * r.r12 * (v.b * v.c)

/-- The kernel relation of the ray projectors: `P(1,1,1)` is a combination of the projectors
of `e_j` and `e_j + e_k`, so every quadratic form satisfies
`Q(1,1,1) + sum_j Q(e_j) = sum_{j<k} Q(e_j + e_k)`. -/
theorem kernel_relation (r : Sym3) :
    r.eval ⟨1, 1, 1⟩ + r.eval ⟨1, 0, 0⟩ + r.eval ⟨0, 1, 0⟩ + r.eval ⟨0, 0, 1⟩ =
      r.eval ⟨1, 1, 0⟩ + r.eval ⟨1, 0, 1⟩ + r.eval ⟨0, 1, 1⟩ := by
  simp [Sym3.eval]; omega

/-- The exotic function violates the kernel relation: with the norms restored, the defect is
`6` (that is `2` before the factor `3` is cleared). -/
theorem exotic_kernel_defect :
    exotic3 ⟨1, 1, 1⟩ * 3 + exotic3 ⟨1, 0, 0⟩ + exotic3 ⟨0, 1, 0⟩ + exotic3 ⟨0, 0, 1⟩ -
      (exotic3 ⟨1, 1, 0⟩ * 2 + exotic3 ⟨1, 0, 1⟩ * 2 + exotic3 ⟨0, 1, 1⟩ * 2) = 6 := by decide

/-- No rational symmetric form `Q` has `Q(v) = exotic v * N(v)` on all rational rays; the
seven rays of the kernel relation force `n = 0` after clearing denominators by `n`. -/
theorem exotic_not_quadratic :
    ¬ ∃ (n : Int) (r : Sym3), n ≠ 0 ∧ ∀ v : Vec3, IsRay v →
      3 * r.eval v = n * exotic3 v * v.normSq := by
  intro ⟨n, r, hn, h⟩
  have k := kernel_relation r
  have h1 := h ⟨1, 1, 1⟩ (by unfold IsRay; decide)
  have h2 := h ⟨1, 0, 0⟩ (by unfold IsRay; decide)
  have h3 := h ⟨0, 1, 0⟩ (by unfold IsRay; decide)
  have h4 := h ⟨0, 0, 1⟩ (by unfold IsRay; decide)
  have h5 := h ⟨1, 1, 0⟩ (by unfold IsRay; decide)
  have h6 := h ⟨1, 0, 1⟩ (by unfold IsRay; decide)
  have h7 := h ⟨0, 1, 1⟩ (by unfold IsRay; decide)
  simp [exotic3, sgn, pairSign, normSq] at h1 h2 h3 h4 h5 h6 h7
  omega

/-- An orthogonal frame of rational rays with all three exotic values, so `exotic_frame` is
not vacuous: `(1, 1, 0)`, `(1, -1, 1)`, `(-1, 1, 2)` carry `0, 1, 2` (that is `0, 1/3, 2/3`). -/
theorem exotic_frame_fixture :
    IsRay ⟨1, 1, 0⟩ ∧ IsRay ⟨1, -1, 1⟩ ∧ IsRay ⟨-1, 1, 2⟩ ∧
      dot ⟨1, 1, 0⟩ ⟨1, -1, 1⟩ = 0 ∧ dot ⟨1, 1, 0⟩ ⟨-1, 1, 2⟩ = 0 ∧
      dot ⟨1, -1, 1⟩ ⟨-1, 1, 2⟩ = 0 ∧
      exotic3 ⟨1, 1, 0⟩ = 0 ∧ exotic3 ⟨1, -1, 1⟩ = 1 ∧ exotic3 ⟨-1, 1, 2⟩ = 2 := by
  unfold IsRay; decide

/-! ## The 3-adic residual on `Z^3` -/

/-- `val3Aux n x = (k, u)` with `x = 3^k u` and `3 ∤ u`, by repeated division with fuel
`n`. -/
def val3Aux : Nat → Int → Nat × Int
  | 0, x => (0, x)
  | n + 1, x =>
    if x % 3 = 0 ∧ x ≠ 0 then ((val3Aux n (x / 3)).1 + 1, (val3Aux n (x / 3)).2) else (0, x)

/-- The `3`-adic valuation and unit part of an integer. -/
def val3 (x : Int) : Nat × Int := val3Aux x.natAbs x

theorem val3Aux_spec : ∀ (n : Nat) (x : Int), x ≠ 0 → x.natAbs ≤ n →
    x = 3 ^ (val3Aux n x).1 * (val3Aux n x).2 ∧ (val3Aux n x).2 % 3 ≠ 0 := by
  intro n
  induction n with
  | zero => intro x hx hn; exact absurd (Int.natAbs_eq_zero.mp (Nat.le_zero.mp hn)) hx
  | succ n ih =>
    intro x hx hn
    unfold val3Aux
    split
    · rename_i h
      have h3 : x / 3 ≠ 0 := by omega
      have hn3 : (x / 3).natAbs ≤ n := by omega
      obtain ⟨e, hu⟩ := ih (x / 3) h3 hn3
      refine ⟨?_, hu⟩
      rw [Int.pow_succ, Int.mul_comm (3 ^ _) 3, Int.mul_assoc, ← e]
      omega
    · rename_i h
      refine ⟨by simp, ?_⟩
      simp only
      exact fun h3 => h ⟨h3, hx⟩

theorem val3_spec {x : Int} (hx : x ≠ 0) :
    x = 3 ^ (val3 x).1 * (val3 x).2 ∧ (val3 x).2 % 3 ≠ 0 :=
  val3Aux_spec _ _ hx (Nat.le_refl _)

theorem pow3_pos (k : Nat) : 0 < (3 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

/-- The decomposition `3^k a` with `3 ∤ a` is unique. -/
theorem decomp3_unique : ∀ (k l : Nat) (a b : Int), a % 3 ≠ 0 → b % 3 ≠ 0 →
    3 ^ k * a = 3 ^ l * b → k = l ∧ a = b := by
  intro k
  induction k with
  | zero =>
    intro l a b ha hb h
    cases l with
    | zero => simp at h; exact ⟨rfl, h⟩
    | succ l =>
      rw [Int.pow_succ, Int.pow_zero, Int.one_mul] at h
      have : a = 3 * (3 ^ l * b) := by rw [h]; int_ring
      exfalso; omega
  | succ k ih =>
    intro l a b ha hb h
    cases l with
    | zero =>
      rw [Int.pow_succ, Int.pow_zero, Int.one_mul] at h
      have : b = 3 * (3 ^ k * a) := by rw [← h]; int_ring
      exfalso; omega
    | succ l =>
      rw [Int.pow_succ, Int.pow_succ] at h
      have h' : 3 ^ k * a = 3 ^ l * b := by
        have e : 3 * (3 ^ k * a) = 3 * (3 ^ l * b) := by
          rw [← Int.mul_assoc, Int.mul_comm 3 (3 ^ k), h]; int_ring
        omega
      obtain ⟨e1, e2⟩ := ih l a b ha hb h'
      exact ⟨congrArg (· + 1) e1, e2⟩

/-- The `3`-adic residual on `Z^3`: `0` when `v_3(N(v))` is even, and otherwise `+1` or `-1`
as the unit part of `N(v)` is `1` or `2` modulo `3`. On a real vector this is the TFQM `s3`
of `Q(i)^3`, whose leading-coordinate factor is a square and so drops out. -/
def s3 (v : Vec3) : Int :=
  if (val3 v.normSq).1 % 2 = 1 then (if (val3 v.normSq).2 % 3 = 1 then 1 else -1) else 0

/-- `s3` read off any decomposition `N(v) = 3^k a` with `3 ∤ a`. -/
theorem s3_of_decomp {v : Vec3} {k : Nat} {a : Int} (hv : v.normSq = 3 ^ k * a)
    (ha : a % 3 ≠ 0) : s3 v = if k % 2 = 1 then (if a % 3 = 1 then 1 else -1) else 0 := by
  have hN : v.normSq ≠ 0 := by
    intro h0
    rw [h0] at hv
    rcases int_mul_eq_zero hv.symm with h | h
    · have := pow3_pos k; omega
    · rw [h] at ha; exact ha rfl
  obtain ⟨e, hu⟩ := val3_spec hN
  obtain ⟨e1, e2⟩ := decomp3_unique _ _ _ _ hu ha (e.symm.trans hv)
  unfold s3
  rw [e1, e2]

theorem s3_values (v : Vec3) : s3 v = -1 ∨ s3 v = 0 ∨ s3 v = 1 := by
  unfold s3; split
  · split <;> simp
  · simp

theorem sq_emod_three (x : Int) : x * x % 3 = if x % 3 = 0 then 0 else 1 := by
  have h := Int.mul_emod x x 3
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h3 | h3 | h3 <;> rw [h3] at h <;> simp [h3] <;> omega

theorem mul_emod_three_ne {x y : Int} (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) : x * y % 3 ≠ 0 := by
  have h := Int.mul_emod x y 3
  have h1 : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have h2 : y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h <;> simp at h <;> omega

/-- A square has even `3`-adic valuation: `c^2 = 3^k t` with `k` odd and `3 ∤ t` is
impossible. -/
theorem no_odd_square : ∀ (m : Nat) (c t : Int), t % 3 ≠ 0 → c * c ≠ 3 ^ (2 * m + 1) * t := by
  intro m
  induction m with
  | zero =>
    intro c t ht h
    simp at h
    have hc : c % 3 = 0 := by
      have := sq_emod_three c
      split at this <;> omega
    obtain ⟨d, rfl⟩ : ∃ d, c = 3 * d := ⟨c / 3, by omega⟩
    have : 3 * d * (3 * d) = 3 * (3 * (d * d)) := by int_ring
    omega
  | succ m ih =>
    intro c t ht h
    have e : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [e, Int.pow_succ, Int.pow_succ] at h
    have hc : c % 3 = 0 := by
      have := sq_emod_three c
      have h' : c * c = 3 * (3 ^ (2 * m + 1) * 3 * t) := by rw [h]; int_ring
      split at this <;> omega
    obtain ⟨d, rfl⟩ : ∃ d, c = 3 * d := ⟨c / 3, by omega⟩
    apply ih d t ht
    have h1 : 3 * d * (3 * d) = 3 * (3 * (d * d)) := by int_ring
    have h2 : 3 ^ (2 * m + 1) * 3 * 3 * t = 3 * (3 * (3 ^ (2 * m + 1) * t)) := by int_ring
    omega

theorem no_odd_square_pow {k : Nat} (hk : k % 2 = 1) {c t : Int} (ht : t % 3 ≠ 0) :
    c * c ≠ 3 ^ k * t := by
  have e : k = 2 * (k / 2) + 1 := by omega
  rw [e]; exact no_odd_square _ c t ht

/-- A vector with not all coordinates divisible by `3`. Every rational ray has such a
representative. -/
def Prim3 (v : Vec3) : Prop := v.a % 3 ≠ 0 ∨ v.b % 3 ≠ 0 ∨ v.c % 3 ≠ 0

/-- If `3 | N(v)` and `v` is `3`-primitive, every coordinate is prime to `3`. -/
theorem prim3_units {v : Vec3} (hv : Prim3 v) (hN : v.normSq % 3 = 0) :
    v.a % 3 ≠ 0 ∧ v.b % 3 ≠ 0 ∧ v.c % 3 ≠ 0 := by
  unfold normSq at hN
  have ha := sq_emod_three v.a; have hb := sq_emod_three v.b; have hc := sq_emod_three v.c
  unfold Prim3 at hv
  refine ⟨?_, ?_, ?_⟩ <;> (split at ha <;> split at hb <;> split at hc <;> omega)

theorem pow3_mod {k : Nat} (hk : k % 2 = 1) (a : Int) : 3 ^ k * a % 3 = 0 := by
  have e : k = (k - 1) + 1 := by omega
  rw [e, Int.pow_succ]
  have : 3 ^ (k - 1) * 3 * a = 3 * (3 ^ (k - 1) * a) := by int_ring
  omega

/-- The orthogonal-pair identity `N(u) N(v) = (u x v)_1^2 + v_1^2 N(u) + u_1^2 N(v)` for
`u . v = 0`. -/
theorem orth_pair_identity {u v : Vec3} (h : u.dot v = 0) :
    u.normSq * v.normSq =
      (cross u v).a * (cross u v).a + v.a * v.a * u.normSq + u.a * u.a * v.normSq := by
  have l := lagrange u v
  have t := cross_tail u v
  rw [h] at l t
  have n : (cross u v).normSq = (cross u v).a * (cross u v).a +
      ((cross u v).b * (cross u v).b + (cross u v).c * (cross u v).c) := by
    unfold normSq; omega
  rw [n, t] at l
  simp at l
  omega

/-- Valuations of an orthogonal pair with odd norm valuations: the smaller cannot be
strictly smaller. -/
private theorem pair_lt {u v : Vec3} (hva : v.a % 3 ≠ 0) (h : u.dot v = 0) {k l : Nat}
    {a b : Int} (hk : k % 2 = 1) (ha : a % 3 ≠ 0) (hu : u.normSq = 3 ^ k * a)
    (hv : v.normSq = 3 ^ l * b) (hkl : k < l) : False := by
  have key := orth_pair_identity h
  obtain ⟨d, rfl⟩ : ∃ d, l = k + d + 1 := ⟨l - k - 1, by omega⟩
  rw [hu, hv, Int.pow_succ, Int.pow_add] at key
  have hc : (cross u v).a * (cross u v).a = 3 ^ k *
      (3 * (a * 3 ^ k * 3 ^ d * b - u.a * u.a * 3 ^ d * b) - v.a * v.a * a) := by
    have : (cross u v).a * (cross u v).a = 3 ^ k * a * (3 ^ k * 3 ^ d * 3 * b) -
        v.a * v.a * (3 ^ k * a) - u.a * u.a * (3 ^ k * 3 ^ d * 3 * b) := by omega
    rw [this]; int_ring
  have hv2 : v.a * v.a % 3 ≠ 0 := mul_emod_three_ne hva hva
  have hm : v.a * v.a * a % 3 ≠ 0 := mul_emod_three_ne hv2 ha
  exact no_odd_square_pow hk (t := 3 * (a * 3 ^ k * 3 ^ d * b - u.a * u.a * 3 ^ d * b) -
    v.a * v.a * a) (by omega) hc

/-- Two orthogonal `3`-primitive vectors whose norms both have odd `3`-adic valuation have
unit parts in different classes modulo `3`, so their `s3` values cancel. -/
theorem s3_pair_units {u v : Vec3} (hu : Prim3 u) (hv : Prim3 v) (h : u.dot v = 0)
    {k l : Nat} {a b : Int} (hk : k % 2 = 1) (hl : l % 2 = 1) (ha : a % 3 ≠ 0)
    (hb : b % 3 ≠ 0) (hNu : u.normSq = 3 ^ k * a) (hNv : v.normSq = 3 ^ l * b) :
    a % 3 ≠ b % 3 := by
  have uu := prim3_units hu (by rw [hNu]; exact pow3_mod hk a)
  have vu := prim3_units hv (by rw [hNv]; exact pow3_mod hl b)
  have h' : v.dot u = 0 := by unfold dot at h ⊢; rw [← h]; int_ring
  intro hab
  if hkl : k < l then exact pair_lt vu.1 h hk ha hNu hNv hkl
  else if hlk : l < k then exact pair_lt uu.1 h' hl hb hNv hNu hlk
  else
    have e : l = k := by omega
    subst e
    have key := orth_pair_identity h
    rw [hNu, hNv] at key
    obtain ⟨j, hj⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have hc : (cross u v).a * (cross u v).a = 3 ^ l *
        (3 * (3 ^ j * a * b) - (v.a * v.a * a + u.a * u.a * b)) := by
      have : (cross u v).a * (cross u v).a = 3 ^ l * a * (3 ^ l * b) -
          v.a * v.a * (3 ^ l * a) - u.a * u.a * (3 ^ l * b) := by omega
      rw [this]
      have p : (3 : Int) ^ l = 3 ^ j * 3 := by rw [hj, Int.pow_succ]
      conv => lhs; rw [p]
      conv => rhs; rw [p]
      int_ring
    have su := sq_emod_three u.a; have sv := sq_emod_three v.a
    simp [uu.1, vu.1] at su sv
    have m1 := Int.mul_emod (v.a * v.a) a 3
    have m2 := Int.mul_emod (u.a * u.a) b 3
    rw [sv] at m1; rw [su] at m2
    simp at m1 m2
    have ht : (3 * (3 ^ j * a * b) - (v.a * v.a * a + u.a * u.a * b)) % 3 ≠ 0 := by omega
    exact no_odd_square_pow hk ht hc

/-- `N(u) N(v) N(w) = det(u, v, w)^2` on a pairwise orthogonal triple. -/
theorem frame_norm_product {u v w : Vec3} (huv : u.dot v = 0) (huw : u.dot w = 0)
    (hvw : v.dot w = 0) :
    u.normSq * v.normSq * w.normSq = (cross u v).dot w * (cross u v).dot w := by
  have l1 := lagrange u v
  have l2 := lagrange (cross u v) w
  have cc := cross_cross u v w
  rw [huv] at l1; rw [huw, hvw] at cc
  simp at l1 cc
  have hz : (cross (cross u v) w).normSq = 0 := by rw [cc]; decide
  rw [hz, ← l1] at l2
  simp at l2
  exact l2

theorem prim3_ne_zero {v : Vec3} (hv : Prim3 v) : v ≠ Vec3.zero := by
  intro e
  rw [e] at hv
  rcases hv with h | h | h <;> exact h (by decide)

theorem normSq_ne_zero_of_prim3 {v : Vec3} (hv : Prim3 v) : v.normSq ≠ 0 := by
  have := normSq_pos (prim3_ne_zero hv); omega

/-- Opposite unit classes modulo `3` give opposite signs. -/
private theorem unit_sign_cancel {a b : Int} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    (hab : a % 3 ≠ b % 3) :
    ((if a % 3 = 1 then 1 else -1) + (if b % 3 = 1 then 1 else -1) : Int) = 0 := by
  split <;> split <;> omega

/-- Frame additivity of `s3` on `3`-primitive representatives. -/
theorem s3_frame_prim {u v w : Vec3} (hu : Prim3 u) (hv : Prim3 v) (hw : Prim3 w)
    (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0) :
    s3 u + s3 v + s3 w = 0 := by
  obtain ⟨eu, au⟩ := val3_spec (normSq_ne_zero_of_prim3 hu)
  obtain ⟨ev, av⟩ := val3_spec (normSq_ne_zero_of_prim3 hv)
  obtain ⟨ew, aw⟩ := val3_spec (normSq_ne_zero_of_prim3 hw)
  generalize (val3 u.normSq).1 = k1 at eu au
  generalize (val3 u.normSq).2 = a1 at eu au
  generalize (val3 v.normSq).1 = k2 at ev av
  generalize (val3 v.normSq).2 = a2 at ev av
  generalize (val3 w.normSq).1 = k3 at ew aw
  generalize (val3 w.normSq).2 = a3 at ew aw
  have hpar : (k1 + k2 + k3) % 2 = 0 := by
    have fp := frame_norm_product huv huw hvw
    rw [eu, ev, ew] at fp
    if hodd : (k1 + k2 + k3) % 2 = 1 then
      exfalso
      have hm : a1 * a2 * a3 % 3 ≠ 0 := mul_emod_three_ne (mul_emod_three_ne au av) aw
      apply no_odd_square_pow hodd (c := (cross u v).dot w) hm
      rw [← fp, Int.pow_add, Int.pow_add]; int_ring
    else omega
  rw [s3_of_decomp eu au, s3_of_decomp ev av, s3_of_decomp ew aw]
  have q1 : k1 % 2 = 0 ∨ k1 % 2 = 1 := by omega
  have q2 : k2 % 2 = 0 ∨ k2 % 2 = 1 := by omega
  have q3 : k3 % 2 = 0 ∨ k3 % 2 = 1 := by omega
  rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> rcases q3 with q3 | q3 <;>
    simp only [q1, q2, q3, Nat.zero_ne_one, ↓reduceIte, Int.add_zero, Int.zero_add]
  · exfalso; omega
  · exfalso; omega
  · exact unit_sign_cancel av aw (s3_pair_units hv hw hvw q2 q3 av aw ev ew)
  · exfalso; omega
  · exact unit_sign_cancel au aw (s3_pair_units hu hw huw q1 q3 au aw eu ew)
  · exact unit_sign_cancel au av (s3_pair_units hu hv huv q1 q2 au av eu ev)
  · exfalso; omega

theorem dot_smul (m n : Int) (u v : Vec3) : (smul m u).dot (smul n v) = m * n * u.dot v := by
  simp only [smul, dot]; int_ring

theorem normSq_smul (m : Int) (v : Vec3) : (smul m v).normSq = m * m * v.normSq := by
  simp only [smul, normSq]; int_ring

/-- Every nonzero vector is `3^i` times a `3`-primitive vector. -/
theorem exists_prim3 : ∀ (n : Nat) (v : Vec3), v ≠ Vec3.zero →
    v.a.natAbs + v.b.natAbs + v.c.natAbs ≤ n → ∃ (i : Nat) (w : Vec3), Prim3 w ∧
      v = smul (3 ^ i) w := by
  intro n
  induction n with
  | zero =>
    intro ⟨a, b, c⟩ hv hn
    exfalso; apply hv
    simp only [Vec3.zero, Vec3.mk.injEq] at hn ⊢
    refine ⟨?_, ?_, ?_⟩ <;> omega
  | succ n ih =>
    intro ⟨a, b, c⟩ hv hn
    if hp : a % 3 ≠ 0 ∨ b % 3 ≠ 0 ∨ c % 3 ≠ 0 then
      exact ⟨0, ⟨a, b, c⟩, hp, by simp [smul]⟩
    else
      have ha : a % 3 = 0 := by
        if h : a % 3 = 0 then exact h else exact absurd (Or.inl h) hp
      have hb : b % 3 = 0 := by
        if h : b % 3 = 0 then exact h else exact absurd (Or.inr (Or.inl h)) hp
      have hc : c % 3 = 0 := by
        if h : c % 3 = 0 then exact h else exact absurd (Or.inr (Or.inr h)) hp
      clear hp
      have hw : (⟨a / 3, b / 3, c / 3⟩ : Vec3) ≠ Vec3.zero := by
        intro e
        simp only [Vec3.zero, Vec3.mk.injEq] at e
        obtain ⟨e1, e2, e3⟩ := e
        apply hv
        simp only [Vec3.zero, Vec3.mk.injEq]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      have hwn : (a / 3).natAbs + (b / 3).natAbs + (c / 3).natAbs ≤ n := by
        simp only at hn; omega
      obtain ⟨i, w', hw', e⟩ := ih ⟨a / 3, b / 3, c / 3⟩ hw hwn
      refine ⟨i + 1, w', hw', ?_⟩
      simp only [smul, Vec3.mk.injEq] at e ⊢
      obtain ⟨e1, e2, e3⟩ := e
      rw [Int.pow_succ]
      refine ⟨?_, ?_, ?_⟩
      · have : a = 3 * (a / 3) := by omega
        rw [this, e1]; int_ring
      · have : b = 3 * (b / 3) := by omega
        rw [this, e2]; int_ring
      · have : c = 3 * (c / 3) := by omega
        rw [this, e3]; int_ring

/-- `s3` is invariant under every nonzero integer scaling, so it is a function of the
rational ray. -/
theorem s3_smul {m : Int} (hm : m ≠ 0) (v : Vec3) : s3 (smul m v) = s3 v := by
  if hv : v = Vec3.zero then
    rw [hv]; simp only [smul, Vec3.zero, Int.mul_zero]
  else
  have hN : v.normSq ≠ 0 := by have := normSq_pos hv; omega
  obtain ⟨ev, av⟩ := val3_spec hN
  obtain ⟨em, am⟩ := val3_spec hm
  generalize (val3 v.normSq).1 = k at ev av
  generalize (val3 v.normSq).2 = a at ev av
  generalize (val3 m).1 = i at em am
  generalize (val3 m).2 = m' at em am
  have hsm : (smul m v).normSq = 3 ^ (2 * i + k) * (m' * m' * a) := by
    rw [normSq_smul, ev]
    conv => lhs; rw [em]
    rw [Int.pow_add, show 2 * i = i + i by omega, Int.pow_add]
    int_ring
  have hu : m' * m' * a % 3 = a % 3 := by
    have s := sq_emod_three m'
    simp [am] at s
    have := Int.mul_emod (m' * m') a 3
    rw [s] at this; simp at this; omega
  have hu' : m' * m' * a % 3 ≠ 0 := by rw [hu]; exact av
  rw [s3_of_decomp hsm hu', s3_of_decomp ev av, hu]
  have : (2 * i + k) % 2 = k % 2 := by omega
  rw [this]

/-- A frame: three nonzero pairwise orthogonal integer vectors. -/
def IsFrame (u v w : Vec3) : Prop :=
  u ≠ Vec3.zero ∧ v ≠ Vec3.zero ∧ w ≠ Vec3.zero ∧ u.dot v = 0 ∧ u.dot w = 0 ∧ v.dot w = 0

/-- Frame additivity of `s3` on all integer frames: `s3` is a zero-weight frame function on
the rational rays of `Q^3`. -/
theorem s3_frame {u v w : Vec3} (h : IsFrame u v w) : s3 u + s3 v + s3 w = 0 := by
  obtain ⟨hu, hv, hw, huv, huw, hvw⟩ := h
  have d := fun (x : Vec3) (hx : x ≠ Vec3.zero) =>
    exists_prim3 (x.a.natAbs + x.b.natAbs + x.c.natAbs) x hx (Nat.le_refl _)
  obtain ⟨i, u', pu, eu⟩ := d u hu
  obtain ⟨j, v', pv, ev⟩ := d v hv
  obtain ⟨l, w', pw, ew⟩ := d w hw
  have nz : ∀ i : Nat, (3 : Int) ^ i ≠ 0 := fun i => by have := pow3_pos i; omega
  have orth : ∀ (i j : Nat) (x y : Vec3), (smul (3 ^ i) x).dot (smul (3 ^ j) y) = 0 →
      x.dot y = 0 := by
    intro i j x y hxy
    rw [dot_smul] at hxy
    rcases int_mul_eq_zero hxy with h | h
    · rcases int_mul_eq_zero h with h | h
      · exact absurd h (nz i)
      · exact absurd h (nz j)
    · exact h
  rw [eu, ev] at huv; rw [eu, ew] at huw; rw [ev, ew] at hvw
  rw [eu, ev, ew, s3_smul (nz i), s3_smul (nz j), s3_smul (nz l)]
  exact s3_frame_prim pu pv pw (orth _ _ _ _ huv) (orth _ _ _ _ huw) (orth _ _ _ _ hvw)

/-- `s3` vanishes on the six real tomography rays (norms `1` and `2`) and is `1` at
`(1, 1, 1)`, `-1` at `(1, 1, -2)` (norm `6`); `(1, 1, 1)`, `(1, -1, 0)`, `(1, 1, -2)` is a
frame carrying `1, 0, -1`. -/
theorem s3_fixtures :
    s3 ⟨1, 0, 0⟩ = 0 ∧ s3 ⟨0, 1, 0⟩ = 0 ∧ s3 ⟨0, 0, 1⟩ = 0 ∧ s3 ⟨1, 1, 0⟩ = 0 ∧
      s3 ⟨1, 0, 1⟩ = 0 ∧ s3 ⟨0, 1, 1⟩ = 0 ∧ s3 ⟨1, 1, 1⟩ = 1 ∧ s3 ⟨1, -1, 0⟩ = 0 ∧
      s3 ⟨1, 1, -2⟩ = -1 ∧ IsFrame ⟨1, 1, 1⟩ ⟨1, -1, 0⟩ ⟨1, 1, -2⟩ := by
  unfold IsFrame; decide

/-- The nonnegative `3`-adic frame function, scaled by `3`: `1 + s3` takes the values
`0, 1, 2` (that is `0, 1/3, 2/3`) and sums to `3` on every frame. -/
theorem exotic3adic_frame {u v w : Vec3} (h : IsFrame u v w) :
    (1 + s3 u) + (1 + s3 v) + (1 + s3 w) = 3 := by
  have := s3_frame h; omega

/-- `s3` is not a quadratic residual: no rational symmetric form has `Q(v) = s3 v * N(v)` on
the nonzero vectors (kernel relation). -/
theorem s3_not_quadratic :
    ¬ ∃ (n : Int) (r : Sym3), n ≠ 0 ∧ ∀ v : Vec3, v ≠ Vec3.zero →
      r.eval v = n * s3 v * v.normSq := by
  intro ⟨n, r, hn, h⟩
  have k := kernel_relation r
  have fx := s3_fixtures
  have h1 := h ⟨1, 1, 1⟩ (by decide)
  have h2 := h ⟨1, 0, 0⟩ (by decide)
  have h3 := h ⟨0, 1, 0⟩ (by decide)
  have h4 := h ⟨0, 0, 1⟩ (by decide)
  have h5 := h ⟨1, 1, 0⟩ (by decide)
  have h6 := h ⟨1, 0, 1⟩ (by decide)
  have h7 := h ⟨0, 1, 1⟩ (by decide)
  rw [fx.2.2.2.2.2.2.1] at h1; rw [fx.1] at h2; rw [fx.2.1] at h3; rw [fx.2.2.1] at h4
  rw [fx.2.2.2.1] at h5; rw [fx.2.2.2.2.1] at h6; rw [fx.2.2.2.2.2.1] at h7
  simp [normSq] at h1 h2 h3 h4 h5 h6 h7
  omega

/-- No rational symmetric form represents `(1 + s3) / 3` on the nonzero vectors. -/
theorem exotic3adic_not_quadratic :
    ¬ ∃ (n : Int) (r : Sym3), n ≠ 0 ∧ ∀ v : Vec3, v ≠ Vec3.zero →
      3 * r.eval v = n * (1 + s3 v) * v.normSq := by
  intro ⟨n, r, hn, h⟩
  have k := kernel_relation r
  have fx := s3_fixtures
  have h1 := h ⟨1, 1, 1⟩ (by decide)
  have h2 := h ⟨1, 0, 0⟩ (by decide)
  have h3 := h ⟨0, 1, 0⟩ (by decide)
  have h4 := h ⟨0, 0, 1⟩ (by decide)
  have h5 := h ⟨1, 1, 0⟩ (by decide)
  have h6 := h ⟨1, 0, 1⟩ (by decide)
  have h7 := h ⟨0, 1, 1⟩ (by decide)
  rw [fx.2.2.2.2.2.2.1] at h1; rw [fx.1] at h2; rw [fx.2.1] at h3; rw [fx.2.2.1] at h4
  rw [fx.2.2.2.1] at h5; rw [fx.2.2.2.2.1] at h6; rw [fx.2.2.2.2.2.1] at h7
  simp [normSq] at h1 h2 h3 h4 h5 h6 h7
  omega

/-- Archimedean discontinuity at `e_1`: along `(9m + 1, 1, 1)` the value is `+1` and along
`(9m + 7, 1, 1)` it is `-1` for every `m`, while `s3 e_1 = 0`; both families approach the
ray of `e_1`, whose off-axis weight `2 / N` tends to `0`. -/
theorem s3_oscillates_near_e1 (m : Nat) :
    s3 ⟨9 * m + 1, 1, 1⟩ = 1 ∧ s3 ⟨9 * m + 7, 1, 1⟩ = -1 ∧ s3 ⟨1, 0, 0⟩ = 0 := by
  have q0 : (9 : Int) * m * (9 * m) = 81 * ((m : Int) * m) := by
    rw [Int.mul_assoc, Int.mul_left_comm (m : Int) 9 m, ← Int.mul_assoc]; rfl
  have q1 : ((9 : Int) * m + 1) * (9 * m + 1) = 81 * ((m : Int) * m) + 18 * m + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, q0]; omega
  have q2 : ((9 : Int) * m + 7) * (9 * m + 7) = 81 * ((m : Int) * m) + 126 * m + 49 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, q0]; omega
  have e1 : (⟨9 * m + 1, 1, 1⟩ : Vec3).normSq = 3 ^ 1 * (27 * (m * m) + 6 * m + 1) := by
    simp only [normSq, Int.pow_one]; omega
  have e2 : (⟨9 * m + 7, 1, 1⟩ : Vec3).normSq = 3 ^ 1 * (27 * (m * m) + 42 * m + 17) := by
    simp only [normSq, Int.pow_one]; omega
  refine ⟨?_, ?_, by decide⟩
  · rw [s3_of_decomp e1 (by omega)]
    have : (27 * ((m : Int) * m) + 6 * m + 1) % 3 = 1 := by omega
    simp [this]
  · rw [s3_of_decomp e2 (by omega)]
    have : (27 * ((m : Int) * m) + 42 * m + 17) % 3 = 2 := by omega
    simp [this]

/-! ## One-sided residuals vanish without continuity -/

theorem dot_cross_left (u v : Vec3) : u.dot (cross u v) = 0 := by
  simp only [dot, cross]; int_ring

theorem dot_cross_right (u v : Vec3) : v.dot (cross u v) = 0 := by
  simp only [dot, cross]; int_ring

/-- Every nonzero integer vector completes to an integer frame: `w = (-b, a, 0)` (or `e_1`
when `a = b = 0`) and `v x w`. -/
theorem frame_completion {v : Vec3} (hv : v ≠ Vec3.zero) : ∃ w x : Vec3, IsFrame v w x := by
  if h : v.a = 0 ∧ v.b = 0 then
    refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, hv, by decide, by decide, ?_, ?_, by decide⟩ <;>
      simp [dot, h.1, h.2]
  else
    refine ⟨⟨-v.b, v.a, 0⟩, cross v ⟨-v.b, v.a, 0⟩, hv, ?_, ?_, ?_, dot_cross_left _ _,
      dot_cross_right _ _⟩
    · intro e
      simp only [Vec3.zero, Vec3.mk.injEq] at e
      exact h ⟨e.2.1, by omega⟩
    · intro e
      have e3 := congrArg Vec3.c e
      simp only [cross, Vec3.zero] at e3
      have : 0 < v.a * v.a + v.b * v.b := by
        have := int_sq_nonneg v.a; have := int_sq_nonneg v.b
        if ha : v.a = 0 then
          have hb : v.b ≠ 0 := fun hb => h ⟨ha, hb⟩
          have := int_sq_pos hb; omega
        else have := int_sq_pos ha; omega
      have e' : v.a * v.a - v.b * -v.b = v.a * v.a + v.b * v.b := by int_ring
      omega
    · simp only [dot]; int_ring

theorem q_eq_zero_of_nonneg_add {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      change 0 * x.den ≤ x.num * 1 at hx
      change 0 * y.den ≤ y.num * 1 at hy
      have h' := (FiniteHermitianization.Q.mk_eq_zero_iff (FiniteHermitianization.RawRat.add x y)).1 h
      change x.num * y.den + y.num * x.den = 0 at h'
      apply (FiniteHermitianization.Q.mk_eq_zero_iff x).2
      have hxd := x.den_pos; have hyd := y.den_pos
      have h1 : 0 ≤ x.num * y.den := Int.mul_nonneg (by omega) (Int.le_of_lt hyd)
      have h2 : 0 ≤ y.num * x.den := Int.mul_nonneg (by omega) (Int.le_of_lt hxd)
      have h3 : x.num * y.den = 0 := by omega
      exact (int_mul_eq_zero h3).resolve_right (by omega)

/-- A nonnegative zero-weight frame function vanishes: every nonzero vector lies in a frame,
and three nonnegative values summing to `0` are `0`. No continuity is used. -/
theorem zero_weight_nonneg_vanishes (g : Vec3 → Q)
    (hz : ∀ u v w, IsFrame u v w → g u + g v + g w = 0)
    (hn : ∀ v, v ≠ Vec3.zero → 0 ≤ g v) {v : Vec3} (hv : v ≠ Vec3.zero) : g v = 0 := by
  obtain ⟨w, x, hf⟩ := frame_completion hv
  have hs := hz v w x hf
  rw [FiniteHermitianization.Q.add_assoc] at hs
  exact q_eq_zero_of_nonneg_add (hn v hv)
    (FiniteHermitianization.Q.add_nonneg (hn w hf.2.1) (hn x hf.2.2.1)) hs

theorem q_sub3 (a b c d e f : Q) : (a - d) + (b - e) + (c - f) = (a + b + c) - (d + e + f) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  induction c using Quotient.ind; induction d using Quotient.ind
  induction e using Quotient.ind; induction f using Quotient.ind
  raw_law

/-- One-sided residual rigidity: if two frame functions of the same weight satisfy `q ≤ f` on
every nonzero vector, then `f = q` there. With `q` a quadratic (Born) frame function, a frame
function whose residual is one-sided is quadratic, with no continuity hypothesis. -/
theorem one_sided_residual (f q : Vec3 → Q) (c : Q)
    (hf : ∀ u v w, IsFrame u v w → f u + f v + f w = c)
    (hq : ∀ u v w, IsFrame u v w → q u + q v + q w = c)
    (hle : ∀ v, v ≠ Vec3.zero → q v ≤ f v) {v : Vec3} (hv : v ≠ Vec3.zero) : f v = q v := by
  have hz : ∀ u v w, IsFrame u v w →
      (f u - q u) + (f v - q v) + (f w - q w) = 0 := by
    intro u v w h
    rw [q_sub3, hf u v w h, hq u v w h, FiniteHermitianization.Q.sub_self]
  have hn : ∀ v, v ≠ Vec3.zero → 0 ≤ f v - q v :=
    fun v hv => (FiniteHermitianization.Q.le_iff_sub_nonneg _ _).1 (hle v hv)
  exact FiniteHermitianization.Q.eq_of_sub_eq_zero
    (zero_weight_nonneg_vanishes (fun v => f v - q v) hz hn hv)

theorem ofInt_add3 (a b c : Int) :
    FiniteHermitianization.Q.ofInt a + FiniteHermitianization.Q.ofInt b +
      FiniteHermitianization.Q.ofInt c = FiniteHermitianization.Q.ofInt (a + b + c) := by
  apply Quotient.sound
  change _ * 1 = _ * (1 * 1 * 1)
  simp [FiniteHermitianization.RawRat.add, FiniteHermitianization.RawRat.ofInt]

/-- The sign hypothesis cannot be dropped: `s3`, read in `Q`, is a zero-weight frame function
that is not identically zero. -/
theorem zero_weight_sign_needed :
    ∃ g : Vec3 → Q, (∀ u v w, IsFrame u v w → g u + g v + g w = 0) ∧ g ⟨1, 1, 1⟩ ≠ 0 := by
  refine ⟨fun v => FiniteHermitianization.Q.ofInt (s3 v), ?_, ?_⟩
  · intro u v w h
    show FiniteHermitianization.Q.ofInt (s3 u) + FiniteHermitianization.Q.ofInt (s3 v) +
      FiniteHermitianization.Q.ofInt (s3 w) = 0
    rw [ofInt_add3, s3_frame h]; rfl
  · show FiniteHermitianization.Q.ofInt (s3 ⟨1, 1, 1⟩) ≠ 0
    rw [s3_fixtures.2.2.2.2.2.2.1]
    intro h
    have := (FiniteHermitianization.Q.mk_eq_zero_iff _).1 h
    exact absurd this (by decide)

/-! ## Tomography: six real rays and nine Gaussian rays -/

/-- Six rays determine a symmetric form: the values on `e_j` and `e_j + e_k` fix all six
entries. -/
theorem sym_tomography_unique (r s : Sym3)
    (h1 : r.eval ⟨1, 0, 0⟩ = s.eval ⟨1, 0, 0⟩) (h2 : r.eval ⟨0, 1, 0⟩ = s.eval ⟨0, 1, 0⟩)
    (h3 : r.eval ⟨0, 0, 1⟩ = s.eval ⟨0, 0, 1⟩) (h4 : r.eval ⟨1, 1, 0⟩ = s.eval ⟨1, 1, 0⟩)
    (h5 : r.eval ⟨1, 0, 1⟩ = s.eval ⟨1, 0, 1⟩) (h6 : r.eval ⟨0, 1, 1⟩ = s.eval ⟨0, 1, 1⟩) :
    r = s := by
  cases r; cases s
  simp [Sym3.eval] at h1 h2 h3 h4 h5 h6
  simp only [Sym3.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A vector of `Z[i]^3`: `(xr + i xi, yr + i yi, zr + i zi)`. -/
structure GVec3 where
  xr : Int
  xi : Int
  yr : Int
  yi : Int
  zr : Int
  zi : Int
deriving DecidableEq, Repr

/-- A Hermitian `3 x 3` form: real diagonal `d_j`, off-diagonal `a_jk + i b_jk`; a
Gaussian-rational form after a common denominator is cleared. -/
structure Herm3 where
  d1 : Int
  d2 : Int
  d3 : Int
  a12 : Int
  a13 : Int
  a23 : Int
  b12 : Int
  b13 : Int
  b23 : Int
deriving DecidableEq, Repr

/-- The Hermitian form `v^* h v`, real-valued:
`sum_j d_j |v_j|^2 + 2 sum_{j<k} (a_jk Re(conj(v_j) v_k) - b_jk Im(conj(v_j) v_k))`. -/
def Herm3.eval (h : Herm3) (v : GVec3) : Int :=
  h.d1 * (v.xr * v.xr + v.xi * v.xi) + h.d2 * (v.yr * v.yr + v.yi * v.yi) +
    h.d3 * (v.zr * v.zr + v.zi * v.zi) +
    2 * (h.a12 * gConjMulRe v.xr v.xi v.yr v.yi - h.b12 * gConjMulIm v.xr v.xi v.yr v.yi) +
    2 * (h.a13 * gConjMulRe v.xr v.xi v.zr v.zi - h.b13 * gConjMulIm v.xr v.xi v.zr v.zi) +
    2 * (h.a23 * gConjMulRe v.yr v.yi v.zr v.zi - h.b23 * gConjMulIm v.yr v.yi v.zr v.zi)

/-- The nine tomography rays `e_j`, `e_j + e_k`, `e_j + i e_k`. -/
def nineRays : List GVec3 :=
  [⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩,
   ⟨1, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0⟩,
   ⟨1, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 1, 0, 0, 1⟩]

/-- Nine-ray reconstruction: the entries of a Hermitian form are read off its values on the
nine rays (`d_j` from `e_j`, `2 a_jk` from `e_j + e_k`, `2 b_jk` from `e_j + i e_k`). -/
theorem herm_tomography_reconstruct (h : Herm3) :
    h.d1 = h.eval ⟨1, 0, 0, 0, 0, 0⟩ ∧ h.d2 = h.eval ⟨0, 0, 1, 0, 0, 0⟩ ∧
    h.d3 = h.eval ⟨0, 0, 0, 0, 1, 0⟩ ∧
    2 * h.a12 = h.eval ⟨1, 0, 1, 0, 0, 0⟩ - h.d1 - h.d2 ∧
    2 * h.b12 = h.d1 + h.d2 - h.eval ⟨1, 0, 0, 1, 0, 0⟩ ∧
    2 * h.a13 = h.eval ⟨1, 0, 0, 0, 1, 0⟩ - h.d1 - h.d3 ∧
    2 * h.b13 = h.d1 + h.d3 - h.eval ⟨1, 0, 0, 0, 0, 1⟩ ∧
    2 * h.a23 = h.eval ⟨0, 0, 1, 0, 1, 0⟩ - h.d2 - h.d3 ∧
    2 * h.b23 = h.d2 + h.d3 - h.eval ⟨0, 0, 1, 0, 0, 1⟩ := by
  simp only [Herm3.eval, gConjMulRe, gConjMulIm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- Nine-ray uniqueness: two Hermitian forms that agree on the nine rays are equal. -/
theorem herm_tomography_unique (h k : Herm3) (hag : ∀ v ∈ nineRays, h.eval v = k.eval v) :
    h = k := by
  have rh := herm_tomography_reconstruct h
  have rk := herm_tomography_reconstruct k
  simp only [nineRays, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at hag
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hag
  cases h; cases k
  simp only at rh rk
  simp only [Herm3.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end WitnessedDifference.RationalGleasonCountermodels
