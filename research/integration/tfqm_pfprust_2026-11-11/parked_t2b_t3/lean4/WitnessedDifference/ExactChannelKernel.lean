import WitnessedDifference.ClassicalCorner
import WitnessedDifference.ComponentQuantum

/-!
# Exact channel kernel: negative-witness identities and the H/3 Kraus split

Sources (read-only references, statements reconstructed; no legacy proof is copied):
- PFP `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_linear_algebra/src/exact_field/ordered.rs` (LDL* without pivoting, the
  stopping witnesses of `ldlt` and `hermitian_ldl`: `[[1,2],[2,1]]` with `(-2,1)`,
  `[[0,1],[1,0]]`, `[[1,1,0],[1,1,1],[0,1,1]]` with a lifted prefix, `sigma_y` with
  `(i/2, 1)`), `code/rust/core_linear_algebra/src/exact_field/congruence.rs`,
  `code/rust/core_quantum_physics/src/exact_hermitian.rs` (`decide_psd`, the
  `diag(0,2,-1)` trap), `code/rust/core_quantum_physics/src/exact_channel.rs`
  (the `dp8_controls` tests: SWAP Choi, `H = [[1, 1+i], [1-i, -1]]`, two unit Kraus
  operators `(1+i)/3 H` and `H/3`), and
  `code/rust/tests/core_quantum_physics/channels/completely_positive_import_boundary.rs`
  (the amplitude-damping pair `diag(1, 3/5)`, `[[0, 4/5], [0, 0]]`).
- TFQM `127b1519ded2786543d727ecb666dcdf079c1795`:
  `code/python/src/linear_algebra/entropy_dichotomy.py` and
  `code/rust/src/linear_algebra/entropy_dichotomy.rs` (`validate_psd`, the two refusal
  branches whose witnesses are made explicit here),
  `code/python/src/qm/born_effect_valuation.py` (`gram_decomposition`, `_lift_witness`).

Layer: formal distinction and structural obstruction over declared finite integer and
Gaussian-integer tables. No physical reading, no channel dynamics.

What is carried.
1. `not_psd_of_witness`, `not_hermitian_psd_of_witness`: one vector with a negative form
   value refutes positivity of that form on all vectors. The four LDL* stopping witnesses
   of the sources, with denominators cleared (a witness scaled by `k` has value `k^2`
   times the source value): `[[1,2],[2,1]]` at `(-2,1)` gives `-3` (negative pivot);
   `[[0,1],[1,0]]` at `(-1,2)` gives `-4` (zero pivot, source `(-1/2, 1)` with `-1`);
   `[[1,1,0],[1,1,1],[0,1,1]]` at `(1,-1,1)` gives `-1` (zero second pivot, index 1, lifted
   through the computed prefix); `sigma_y` at `(i, 2)` gives `-4` (source `(i/2, 1)`
   with `-1`).
2. The leading-minor trap computed from the matrix `diag(0,2,-1)`: its three leading
   principal minors are `0`, its trace is `1`, and `e_3` has value `-1`
   (`leading_minor_trap_matrix`). ComponentQuantum's `leading_minor_trap` records the
   same numbers as bare arithmetic; here they are evaluated from the table.
3. The SWAP Choi matrix: `qf_four_eq_quad4` identifies this module's form with
   ComponentQuantum's `quad4` for every table and vector, so `choi_transpose_negative`
   gives `transpose_choi_not_psd`.
4. A Kraus family gives a positive Choi form: for the amplitude-damping pair (cleared by
   5) the Choi table `J = vec(K0) vec(K0)^T + vec(K1) vec(K1)^T`, computed from the two
   Kraus tables, has `qf J v = (5 v0 + 3 v3)^2 + (4 v2)^2` for every `v`
   (`ad_choi_gram`), hence `ad_choi_psd`; its output partial trace is `25 I`
   (`ad_choi_tp`) and the Kraus completeness sum is `25 I` (`ad_kraus_complete`).
5. The H/3 split over `Z[i]` (ClassicalCorner `GaussInt`): `H* H = 3 I`
   (`h_star_h`); the two unit operators `(1+i) H` and `H` over the common denominator 3
   are complete, `(c1 H)*(c1 H) + (c2 H)*(c2 H) = 9 I` (`two_unit_split`); for every
   Gaussian integer `c` the `(0,0)` entry of `(c H)*(c H)` is `3 |c|^2`
   (`scaled_h_entry`), and `3 (a^2 + b^2) = d^2` has no solution with `d != 0`
   (`no_rational_third`, from ComponentQuantum's `mod_three_descent`), so no single
   operator `(c / d) H` with `c` in `Z[i]` and `d != 0` is complete
   (`no_single_unit_kraus`).

Admissions: Lean 4.33 core as host logic; the carriers `Int`, `Nat -> Nat -> Int`
tables, and ClassicalCorner `GaussInt`; cleared denominators (rational data only, never
real-valued data); the Choi index convention `i * d_out + r` of the PFP source. No
minimum or bound is claimed: the H/3 statement is a nonexistence statement for the
declared family `{(c / d) H}`, not a minimum over all Kraus families.

Not carried here: LDL* or congruence as an algorithm, Sylvester's law of inertia, the
general Choi theorem (every PSD Choi matrix with `Tr_out J = I` has a Kraus family), the
Kraus-rank statement that every single Kraus operator of the H/3 channel is a multiple of
`H` (the Python kernel checks the Choi rank 1), Stinespring dilations, instruments,
densities, and every other kernel fixture; those are exact Python checks in
`scripts/check_exact_channel_kernel.py`.
-/

namespace WitnessedDifference.ExactChannelKernel

open WitnessedDifference.ClassicalCorner
open WitnessedDifference.ComponentQuantum

set_option linter.unusedSimpArgs false

macro "ck_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_zero, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

/-! ## Integer quadratic forms -/

/-- `f 0 + ... + f (n - 1)`. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

/-- The quadratic form `v^T A v` of an `n x n` table. -/
def qf (n : Nat) (A : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumN n (fun i => sumN n (fun j => v i * A i j * v j))

/-- One negative value refutes positivity of the form on all vectors. -/
theorem not_psd_of_witness (n : Nat) (A : Nat → Nat → Int) (v : Nat → Int)
    (h : qf n A v < 0) : ¬ ∀ w : Nat → Int, 0 ≤ qf n A w := by
  intro hall
  have := hall v
  omega

/-- `[[1,2],[2,1]]`. -/
def negPivotTable : Nat → Nat → Int
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 1
  | _, _ => 0

/-- The lifted negative-pivot witness `(-2, 1)`. -/
def negPivotVec : Nat → Int
  | 0 => -2 | 1 => 1 | _ => 0

/-- Negative pivot: `d = (1, -3)` and the witness has value `-3`. -/
theorem neg_pivot_witness :
    qf 2 negPivotTable negPivotVec = -3 ∧ ¬ ∀ w, 0 ≤ qf 2 negPivotTable w :=
  ⟨by decide, not_psd_of_witness 2 _ negPivotVec (by decide)⟩

/-- `[[0,1],[1,0]]`. -/
def zeroPivotTable : Nat → Nat → Int
  | 0, 1 => 1 | 1, 0 => 1
  | _, _ => 0

/-- `2 (-1/2, 1)`. -/
def zeroPivotVec : Nat → Int
  | 0 => -1 | 1 => 2 | _ => 0

/-- Zero pivot with a nonzero Schur column, cleared by 2: value `4 * (-1)`. -/
theorem zero_pivot_witness :
    qf 2 zeroPivotTable zeroPivotVec = -4 ∧ ¬ ∀ w, 0 ≤ qf 2 zeroPivotTable w :=
  ⟨by decide, not_psd_of_witness 2 _ zeroPivotVec (by decide)⟩

/-- `[[1,1,0],[1,1,1],[0,1,1]]`. -/
def liftedTable : Nat → Nat → Int
  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 2, 1 => 1 | 2, 2 => 1
  | _, _ => 0

/-- `(1, -1, 1)`: the witness `(0, -1, 1)` at the second pivot (index 1) lifted through `L^T`. -/
def liftedVec : Nat → Int
  | 0 => 1 | 1 => -1 | 2 => 1 | _ => 0

/-- Zero second pivot (index 1) with a lifted prefix: value `-1`, while the unlifted step vector
`(0, -1, 1)` has value `0` on the table, so the lift is needed. -/
theorem lifted_prefix_witness :
    qf 3 liftedTable liftedVec = -1 ∧
      qf 3 liftedTable (fun i => if i = 1 then -1 else if i = 2 then 1 else 0) = 0 ∧
      ¬ ∀ w, 0 ≤ qf 3 liftedTable w :=
  ⟨by decide, by decide, not_psd_of_witness 3 _ liftedVec (by decide)⟩

/-- `diag(0, 2, -1)`. -/
def trapTable : Nat → Nat → Int
  | 1, 1 => 2 | 2, 2 => -1
  | _, _ => 0

/-- The determinant of the leading `3 x 3` block. -/
def det3 (A : Nat → Nat → Int) : Int :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
    A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

/-- The leading-minor trap from the table: trace 1, the three leading principal minors
are 0, and `e_3` has value `-1`. -/
theorem leading_minor_trap_matrix :
    trapTable 0 0 + trapTable 1 1 + trapTable 2 2 = 1 ∧
      trapTable 0 0 = 0 ∧
      trapTable 0 0 * trapTable 1 1 - trapTable 0 1 * trapTable 1 0 = 0 ∧
      det3 trapTable = 0 ∧
      qf 3 trapTable (fun i => if i = 2 then 1 else 0) = -1 ∧
      ¬ ∀ w, 0 ≤ qf 3 trapTable w :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    not_psd_of_witness 3 _ (fun i => if i = 2 then 1 else 0) (by decide)⟩

/-- This module's form on four coordinates is ComponentQuantum's `quad4`. -/
theorem qf_four_eq_quad4 (A : Nat → Nat → Int) (v : Nat → Int) : qf 4 A v = quad4 A v := by
  simp only [qf, sumN, quad4]
  ck_ring

/-- The transpose map is not completely positive: its Choi table (SWAP) has a negative
direction, by `choi_transpose_negative`. -/
theorem transpose_choi_not_psd : ¬ ∀ w, 0 ≤ qf 4 choiTranspose w :=
  not_psd_of_witness 4 _ swapVec (by rw [qf_four_eq_quad4, choi_transpose_negative]; decide)

/-! ## A Kraus family gives a Gram Choi form -/

/-- Amplitude damping cleared by 5: `K0 = diag(5, 3)`, `K1 = [[0, 4], [0, 0]]`. -/
def adK0 : Nat → Nat → Int
  | 0, 0 => 5 | 1, 1 => 3
  | _, _ => 0

def adK1 : Nat → Nat → Int
  | 0, 1 => 4
  | _, _ => 0

/-- `vec(K)[i * 2 + r] = K[r][i]`, the Choi index convention of the PFP source. -/
def vec2 (K : Nat → Nat → Int) (a : Nat) : Int := K (a % 2) (a / 2)

/-- The Choi table `vec(K0) vec(K0)^T + vec(K1) vec(K1)^T`. -/
def adChoi (a b : Nat) : Int := vec2 adK0 a * vec2 adK0 b + vec2 adK1 a * vec2 adK1 b

/-- Kraus completeness `K0^T K0 + K1^T K1 = 25 I`, computed from the tables. -/
theorem ad_kraus_complete :
    ∀ i, i < 2 → ∀ j, j < 2 →
      sumN 2 (fun r => adK0 r i * adK0 r j) + sumN 2 (fun r => adK1 r i * adK1 r j) =
        if i = j then 25 else 0 := by
  decide

/-- `Tr_out J = 25 I`: `J[2i][2j] + J[2i+1][2j+1] = 25 [i = j]`. -/
theorem ad_choi_tp :
    ∀ i, i < 2 → ∀ j, j < 2 →
      adChoi (2 * i) (2 * j) + adChoi (2 * i + 1) (2 * j + 1) = if i = j then 25 else 0 := by
  decide

/-- The Choi form is the Gram sum of the two Kraus vectors, for every vector. -/
theorem ad_choi_gram (v : Nat → Int) :
    qf 4 adChoi v = (5 * v 0 + 3 * v 3) * (5 * v 0 + 3 * v 3) + (4 * v 2) * (4 * v 2) := by
  simp only [qf, sumN, adChoi, vec2, adK0, adK1, Nat.reduceMod, Nat.reduceDiv]
  ck_ring

theorem ad_choi_psd (v : Nat → Int) : 0 ≤ qf 4 adChoi v := by
  rw [ad_choi_gram]
  exact Int.add_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ## Gaussian-integer `2 x 2` matrices -/

def gadd (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩

/-- `[[a, b], [c, d]]` over `Z[i]`. -/
structure GM2 where
  a : GaussInt
  b : GaussInt
  c : GaussInt
  d : GaussInt
  deriving DecidableEq

namespace GM2

def mul (x y : GM2) : GM2 :=
  ⟨gadd (x.a.mul y.a) (x.b.mul y.c), gadd (x.a.mul y.b) (x.b.mul y.d),
   gadd (x.c.mul y.a) (x.d.mul y.c), gadd (x.c.mul y.b) (x.d.mul y.d)⟩

def add (x y : GM2) : GM2 := ⟨gadd x.a y.a, gadd x.b y.b, gadd x.c y.c, gadd x.d y.d⟩

def adj (x : GM2) : GM2 := ⟨x.a.conj, x.c.conj, x.b.conj, x.d.conj⟩

def smul (z : GaussInt) (x : GM2) : GM2 := ⟨z.mul x.a, z.mul x.b, z.mul x.c, z.mul x.d⟩

/-- `k I`. -/
def scalar (k : Int) : GM2 := ⟨⟨k, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨k, 0⟩⟩

/-- The Hermitian form `v* A v` on `Z[i]^2`. -/
def hform (A : GM2) (v0 v1 : GaussInt) : GaussInt :=
  gadd (gadd (v0.conj.mul (A.a.mul v0)) (v0.conj.mul (A.b.mul v1)))
    (gadd (v1.conj.mul (A.c.mul v0)) (v1.conj.mul (A.d.mul v1)))

end GM2

/-- One negative value of the Hermitian form refutes positivity on all vectors. -/
theorem not_hermitian_psd_of_witness (A : GM2) (v0 v1 : GaussInt)
    (h : (GM2.hform A v0 v1).re < 0) : ¬ ∀ w0 w1, 0 ≤ (GM2.hform A w0 w1).re := by
  intro hall
  have := hall v0 v1
  omega

/-- `sigma_y = [[0, -i], [i, 0]]`. -/
def sigmaY : GM2 := ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩

/-- The Hermitian zero-pivot witness `2 (i/2, 1) = (i, 2)`: value `4 * (-1)`, real. -/
theorem sigma_y_witness :
    GM2.hform sigmaY ⟨0, 1⟩ ⟨2, 0⟩ = ⟨-4, 0⟩ ∧ ¬ ∀ w0 w1, 0 ≤ (GM2.hform sigmaY w0 w1).re :=
  ⟨by decide, not_hermitian_psd_of_witness _ ⟨0, 1⟩ ⟨2, 0⟩ (by decide)⟩

/-! ## The H/3 channel: Kraus rank one, two unit operators over Q(i) -/

/-- `H = [[1, 1+i], [1-i, -1]]`. -/
def hMat : GM2 := ⟨⟨1, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-1, 0⟩⟩

/-- `H* H = 3 I`, so `rho -> H rho H* / 3` is trace preserving. -/
theorem h_star_h : GM2.mul (GM2.adj hMat) hMat = GM2.scalar 3 := by decide

/-- The two unit operators `(1+i) H / 3` and `H / 3`: cleared by 9, their completeness sum
is `9 I` (`|1+i|^2 + |1|^2 = 3`). -/
theorem two_unit_split :
    GM2.add (GM2.mul (GM2.adj (GM2.smul ⟨1, 1⟩ hMat)) (GM2.smul ⟨1, 1⟩ hMat))
        (GM2.mul (GM2.adj (GM2.smul ⟨1, 0⟩ hMat)) (GM2.smul ⟨1, 0⟩ hMat)) =
      GM2.scalar 9 := by
  decide

/-- The `(0,0)` entry of `(c H)* (c H)` is `3 |c|^2`, for every Gaussian integer `c`. -/
theorem scaled_h_entry (c : GaussInt) :
    (GM2.mul (GM2.adj (GM2.smul c hMat)) (GM2.smul c hMat)).a =
      ⟨3 * (c.re * c.re + c.im * c.im), 0⟩ := by
  cases c with
  | mk x y =>
    simp only [GM2.mul, GM2.adj, GM2.smul, hMat, gadd, GaussInt.mul, GaussInt.conj,
      GaussInt.mk.injEq]
    constructor
    · ck_ring
      simp only [← Int.mul_assoc]
      omega
    · ck_ring

/-- `3 (a^2 + b^2) = d^2` forces `d = 0`: `1/3` is not a sum of two rational squares. -/
theorem no_rational_third (a b d : Int) (hd : d ≠ 0) : 3 * (a * a + b * b) ≠ d * d := by
  intro h
  have e1 : ((3 * (a.natAbs * a.natAbs + b.natAbs * b.natAbs) : Nat) : Int) =
      ((d.natAbs * d.natAbs : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natAbs_mul_self, Int.natAbs_mul_self,
      Int.natAbs_mul_self]
    exact h
  have := (mod_three_descent _ _ _ (Int.ofNat.inj e1)).2.2
  exact hd (Int.natAbs_eq_zero.mp this)

/-- No single operator `(c / d) H`, `c` in `Z[i]`, `d != 0`, is complete: cleared by
`d^2`, `(c H)* (c H) = d^2 I` fails. -/
theorem no_single_unit_kraus (c : GaussInt) (d : Int) (hd : d ≠ 0) :
    GM2.mul (GM2.adj (GM2.smul c hMat)) (GM2.smul c hMat) ≠ GM2.scalar (d * d) := by
  intro h
  have ha := congrArg GM2.a h
  rw [scaled_h_entry] at ha
  have hre := congrArg GaussInt.re ha
  exact no_rational_third c.re c.im d hd hre

end WitnessedDifference.ExactChannelKernel
