import WitnessedDifference.WeylHeisenbergWigner

/-!
# Hypercharge anomaly traces as polynomial identities, and finite-group commuting and surface counts on Q8 and S3

Sources (read-only, reconstructed, not copied):
* TFQM (theory_of_finite_quantum_mechanics) at revision
  `127b1519ded2786543d727ecb666dcdf079c1795`:
  `dag/derivations/24_dressing_field/electroweak_dfm_weinberg_finite_map.md` (the hypercharges
  and the `N_c = 1` values), `dag/derivations/24_dressing_field/sources/dressing_field_proofs.md`
  (the anomaly polynomials for general `N_c` and the `delta^2 = 1/4` reduction),
  `dag/derivations/24_dressing_field/tfq_1121_dfm_sm_anomaly_nc_three.md` (the corrected cubic
  `(3 - N_c)/4`), `dag/derivations/14_finite_gauge/tfq_1051_fgauge_mednykh_2d_yang_mills.md`
  (the surface-group count as an open target) and `code/python/src/fqcd/strong_coupling_area_law.py`
  (`temporal_gauge_perron_frobenius_and_2d_mednykh_pachner_rational`, the Q8 table).
* PFP (proposal_fidelity_protocol_pfp) at revision `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_lie_theory/src/finite_group.rs` (`commuting_pairs`, `commuting_probability`,
  `from_table`) and `code/rust/tests/core_lie_theory/finite_group.rs` (the counts and the
  non-associative Latin-square loop).

Layer: formal distinction (exact identities of integer polynomials and decided counts over
explicit finite tables). Nothing here is a triangle-diagram computation, a statement about a
quantum field theory, an operational specification or a performed witnessing.

Carriers. Hypercharges are integers: the declared values `Y` times 6, so `Y_Q, Y_u, Y_d, Y_L, Y_e`
become `1, 4, -2, -3, -6`; a rational colour number `N_c = n / m` enters through the cleared
pair `(n, m)`. Finite groups are multiplication functions on `Fin 8` (Q8, elements
`1, -1, i, -i, j, -j, k, -k` in this order) and `Fin 6` (S3 as permutations of three points).

Content.

A. Anomaly traces. For declared charges, `su3Trace q u d = 2q - u - d` (the `SU(3)^2 U(1)` trace),
`gravTrace n m q u d l e = n (2q - u - d) + m (2l - e)`, `su2Trace n m q l = n q + m l` and
`cubeTrace n m q u d l e = n (2q^3 - u^3 - d^3) + m (2l^3 - e^3)`, each the trace for
`N_c = n / m` multiplied by `m` (and, at the declared charges, by `6` or `216`). At the declared
charges: `sm_su3` (`su3Trace = 0`), `sm_grav` (`gravTrace = 0` for every `n, m`), `sm_su2`
(`su2Trace = n - 3m`, the trace `(N_c - 3)/6`), `sm_cube` (`cubeTrace = 54 (3m - n)`, the trace
`(3 - N_c)/4`), and `sm_su2_vanish_iff`, `sm_cube_vanish_iff` (each vanishes iff `n = 3m`, i.e.
`N_c = 3`). `cube_sum` is the expansion `(u + v)^3 + (u - v)^3 = 2u^3 + 6uv^2`. `cube_reduction`: with `Y_Q = 1/(2N)`, `Y_u, Y_d = Y_Q +- delta`, `delta = c/(2 N b)`,
`Y_L = -1/2`, `Y_e = -1`, all cleared by `2 N b`, the cleared cubic trace is `6 N b (N^2 b^2 - c^2)`;
`cube_reduction_vanish_iff`: for `N != 0` and `b != 0` it vanishes iff `(N b)^2 = c^2`, i.e.
`delta^2 = 1/4`. Each hypothesis is needed (`N = 0` or `b = 0` makes the trace vanish for
`c = 1`).

B. Q8 and S3. `q8_laws` and `s3_laws` (associativity on all triples, two-sided unit, inverse
function) are decided. `q8_commuting_pairs`: 40 ordered commuting pairs, and `q8_classes`:
5 conjugacy classes (counted as the elements that are the least of their class), so
`40 = 8 * 5`; `s3_commuting_pairs`: `18 = 6 * 3`. `q8_commutator_census`: the commutator
`a b a^-1 b^-1` equals `1` for 40 pairs, `-1` for 24 and nothing else. `q8_genus_two` and
`s3_genus_two`: the number of 4-tuples with `[a, b] [c, d] = 1` is 2176 and 486, decided over
all `8^4` and `6^4` tuples, and these equal the Frobenius-Mednykh values
`|G|^3 sum_R (dim R)^-2` for the declared degree lists `(1, 1, 1, 1, 2)` and `(1, 1, 2)`
(cleared: `4 * 2176 = 512 * 17`, `4 * 486 = 216 * 9`). The degree lists are typed literals
checked only by `sum d^2 = |G|` and their length being the class count (`q8_degrees`,
`s3_degrees`). `q8_generated`: the elements reachable from `i` and `j` are all eight, by
`closed_exploration_exact` of `WeylHeisenbergWigner`. `latin_loop_not_group`: the order-5 Latin
square of the source has a two-sided unit and every element is its own inverse, and it is
not associative, so it is not a group table.

Admissions, by name: `S0_lean_core_host`; the declared hypercharges (scaled by 6) and the
cleared reading `N_c = n / m` (rational data only); the chosen tables for Q8, S3 and the loop;
the typed degree lists (not derived from a character table); `DecidableEq` on `Fin n`.

Restated. (1) The legacy dossier prints the cubic as `(3/4)(3 - N_c)`; the identity carried is
`(3 - N_c)/4` (cleared `54 (3m - n)` at scale 216), as the later legacy note corrects. (2) The
legacy docstring of the area-law module says S3 is brute-forced; only Q8 is enumerated there.
Here both are decided over all 4-tuples. (3) The legacy Rust values `8 * 272`, `1080 * 17`,
`120 * 27576` are literal products; here the Q8 and S3 values are counts.

Left out (carried by `scripts/check_modular_recoupling.py`, or not carried): the general
Frobenius-Mednykh formula (it needs column orthogonality); larger groups (D4, A4, S4, SL(2,3),
SL(2,5)) and genus 3 are Python counts; Sigma(1080) is not carried; the class equation, centres,
commutator subgroups and quotients are Python; modular data, recoupling symbols and braid
images are Python only. No minimum or bound is claimed.
-/

namespace WitnessedDifference.ModularRecoupling

open WitnessedDifference.WeylHeisenbergWigner (Reachable closed_exploration_exact)

/-! ## 1. Hypercharge anomaly traces -/

/-- `SU(3)^2 U(1)`: one left-handed doublet (two components) against two right-handed singlets. -/
def su3Trace (q u d : Int) : Int := q + q - u - d

/-- Linear (mixed gravitational) trace for `N_c = n / m`, multiplied by `m`. -/
def gravTrace (n m q u d l e : Int) : Int := n * (q + q - u - d) + m * (l + l - e)

/-- `SU(2)^2 U(1)` trace for `N_c = n / m`, multiplied by `m`. -/
def su2Trace (n m q l : Int) : Int := n * q + m * l

/-- `U(1)^3` trace for `N_c = n / m`, multiplied by `m`. -/
def cubeTrace (n m q u d l e : Int) : Int :=
  n * (q * q * q + q * q * q - u * u * u - d * d * d) + m * (l * l * l + l * l * l - e * e * e)

theorem sm_su3 : su3Trace 1 4 (-2) = 0 := by decide

theorem sm_grav (n m : Int) : gravTrace n m 1 4 (-2) (-3) (-6) = 0 := by
  simp only [gravTrace]; omega

theorem sm_su2 (n m : Int) : su2Trace n m 1 (-3) = n - 3 * m := by
  simp only [su2Trace]; omega

theorem sm_cube (n m : Int) : cubeTrace n m 1 4 (-2) (-3) (-6) = 54 * (3 * m - n) := by
  simp only [cubeTrace]; omega

theorem sm_su2_vanish_iff (n m : Int) : su2Trace n m 1 (-3) = 0 ↔ n = 3 * m := by
  rw [sm_su2]
  constructor
  · intro h; omega
  · intro h; omega

theorem sm_cube_vanish_iff (n m : Int) : cubeTrace n m 1 4 (-2) (-3) (-6) = 0 ↔ n = 3 * m := by
  rw [sm_cube]
  constructor
  · intro h; omega
  · intro h; omega

theorem cube_sum (u v : Int) :
    (u + v) * (u + v) * (u + v) + (u - v) * (u - v) * (u - v) =
      u * u * u + u * u * u + (u * v * v + u * v * v + u * v * v) +
        (u * v * v + u * v * v + u * v * v) := by
  simp only [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

/-- The cleared cubic trace with `Y_Q = 1/(2N)`, `Y_u, Y_d = Y_Q +- c/(2Nb)`, `Y_L = -1/2`, `Y_e = -1`
(all multiplied by `2 N b`, colour number `N`). -/
theorem cube_reduction (N b c : Int) :
    cubeTrace N 1 b (b + c) (b - c) (-(N * b)) (-(N * b) - N * b) =
      6 * (N * b * (N * b * (N * b) - c * c)) := by
  have h := cube_sum b c
  have key : cubeTrace N 1 b (b + c) (b - c) (-(N * b)) (-(N * b) - N * b) =
      N * b * (N * b * (N * b) - c * c) + N * b * (N * b * (N * b) - c * c) +
      N * b * (N * b * (N * b) - c * c) + N * b * (N * b * (N * b) - c * c) +
      N * b * (N * b * (N * b) - c * c) + N * b * (N * b * (N * b) - c * c) := by
    simp only [cubeTrace, Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_neg, Int.mul_one,
      Int.mul_comm, Int.mul_left_comm] at h ⊢
    omega
  rw [key]
  omega

theorem cube_reduction_vanish_iff (N b c : Int) (hN : N ≠ 0) (hb : b ≠ 0) :
    cubeTrace N 1 b (b + c) (b - c) (-(N * b)) (-(N * b) - N * b) = 0 ↔
      N * b * (N * b) = c * c := by
  rw [cube_reduction]
  have hNb : N * b ≠ 0 := Int.mul_ne_zero hN hb
  constructor
  · intro h
    have h1 : N * b * (N * b * (N * b) - c * c) = 0 := by omega
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hNb
    · omega
  · intro h
    rw [h, Int.sub_self, Int.mul_zero]
    rfl

/-! ## 2. Q8 and S3 tables -/

/-- Quaternion units `1, i, j, k` as indices `0..3`: product sign (true = minus) and index. -/
def qbasis : Nat → Nat → Bool × Nat
  | 0, c => (false, c)
  | b, 0 => (false, b)
  | 1, 1 => (true, 0)
  | 1, 2 => (false, 3)
  | 1, 3 => (true, 2)
  | 2, 1 => (true, 3)
  | 2, 2 => (true, 0)
  | 2, 3 => (false, 1)
  | 3, 1 => (false, 2)
  | 3, 2 => (true, 1)
  | _, _ => (true, 0)

/-- Q8 on `Fin 8`: element `2 b + s` is `(-1)^s` times the unit of index `b`. -/
def q8mul (x y : Fin 8) : Fin 8 :=
  let p := qbasis (x.val / 2) (y.val / 2)
  ⟨(2 * p.2 + (x.val % 2 + y.val % 2 + (if p.1 then 1 else 0)) % 2) % 8, Nat.mod_lt _ (by decide)⟩

/-- Inverse in Q8: `1, -1` are fixed, every other element changes sign. -/
def q8inv (x : Fin 8) : Fin 8 := if x.val < 2 then x else ⟨(x.val ^^^ 1) % 8, Nat.mod_lt _ (by decide)⟩

/-- Image of point `p` under the S3 element `x`: `0` the identity, `1, 2, 3` the transpositions
`(01), (12), (02)`, `4, 5` the 3-cycles `0 -> 1 -> 2 -> 0` and `0 -> 2 -> 1 -> 0`. -/
def s3img : Fin 6 → Nat → Nat
  | 0, p => p
  | 1, p => if p = 0 then 1 else if p = 1 then 0 else p
  | 2, p => if p = 1 then 2 else if p = 2 then 1 else p
  | 3, p => if p = 0 then 2 else if p = 2 then 0 else p
  | 4, p => (p + 1) % 3
  | 5, p => (p + 2) % 3

/-- `(x * y) p = x (y p)`, found by comparing images on `0, 1, 2`. -/
def s3mul (x y : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun z =>
    s3img z 0 = s3img x (s3img y 0) ∧ s3img z 1 = s3img x (s3img y 1) ∧
      s3img z 2 = s3img x (s3img y 2)).getD 0

def s3inv (x : Fin 6) : Fin 6 := if x = 4 then 5 else if x = 5 then 4 else x

/-- Group laws of a table on `Fin n` with unit `0`, decided on all triples. -/
def GroupLaws (n : Nat) (mul : Fin n → Fin n → Fin n) (inv : Fin n → Fin n) (one : Fin n) : Prop :=
  (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧ (∀ a, mul one a = a ∧ mul a one = a) ∧
    (∀ a, mul a (inv a) = one ∧ mul (inv a) a = one)

theorem q8_laws : GroupLaws 8 q8mul q8inv 0 := by unfold GroupLaws; decide

theorem s3_laws : GroupLaws 6 s3mul s3inv 0 := by unfold GroupLaws; decide

/-- Number of ordered pairs satisfying `P`. -/
def pairCount (n : Nat) (P : Fin n → Fin n → Bool) : Nat :=
  ((List.finRange n).flatMap fun a => (List.finRange n).filter fun b => P a b).length

def comm8 (a b : Fin 8) : Fin 8 := q8mul (q8mul a b) (q8mul (q8inv a) (q8inv b))

def comm6 (a b : Fin 6) : Fin 6 := s3mul (s3mul a b) (s3mul (s3inv a) (s3inv b))

theorem q8_commuting_pairs : pairCount 8 (fun a b => q8mul a b == q8mul b a) = 40 := by decide

theorem s3_commuting_pairs : pairCount 6 (fun a b => s3mul a b == s3mul b a) = 18 := by decide

/-- The elements that are the least member of their conjugacy class; one per class. -/
def classLeaders (n : Nat) (mul : Fin n → Fin n → Fin n) (inv : Fin n → Fin n) : List (Fin n) :=
  (List.finRange n).filter fun a => (List.finRange n).all fun g => a.val ≤ (mul (mul g a) (inv g)).val

theorem q8_classes : (classLeaders 8 q8mul q8inv).length = 5 ∧
    pairCount 8 (fun a b => q8mul a b == q8mul b a) = 8 * (classLeaders 8 q8mul q8inv).length := by
  decide

theorem s3_classes : (classLeaders 6 s3mul s3inv).length = 3 ∧
    pairCount 6 (fun a b => s3mul a b == s3mul b a) = 6 * (classLeaders 6 s3mul s3inv).length := by
  decide

/-- The commutator takes the value `1` (index 0) on 40 pairs, `-1` (index 1) on 24, nothing else. -/
theorem q8_commutator_census :
    pairCount 8 (fun a b => comm8 a b == 0) = 40 ∧ pairCount 8 (fun a b => comm8 a b == 1) = 24 ∧
      ∀ a b, comm8 a b = 0 ∨ comm8 a b = 1 := by
  decide

/-! ## 3. Genus-two surface counts -/

/-- Number of 4-tuples `(a, b, c, d)` with `[a, b] [c, d] = 1`. -/
def genusTwo (n : Nat) (mul : Fin n → Fin n → Fin n) (comm : Fin n → Fin n → Fin n) (one : Fin n) :
    Nat :=
  ((List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    (List.finRange n).flatMap fun c => (List.finRange n).filter fun d =>
      mul (comm a b) (comm c d) == one).length

/-- Cleared Frobenius-Mednykh value `4 |G|^3 sum_R d_R^-2`; the factor `4 / d^2` is exact for the
degrees 1 and 2 used here. -/
def mednykhCleared (order : Nat) (degrees : List Nat) : Nat :=
  order ^ 3 * (degrees.map fun d => 4 / (d * d)).sum

theorem q8_degrees : ([1, 1, 1, 1, 2].map fun d => d * d).sum = 8 ∧
    [1, 1, 1, 1, 2].length = (classLeaders 8 q8mul q8inv).length := by decide

theorem s3_degrees : ([1, 1, 2].map fun d => d * d).sum = 6 ∧
    [1, 1, 2].length = (classLeaders 6 s3mul s3inv).length := by decide

theorem q8_genus_two : genusTwo 8 q8mul comm8 0 = 2176 ∧
    4 * genusTwo 8 q8mul comm8 0 = mednykhCleared 8 [1, 1, 1, 1, 2] := by decide +kernel

theorem s3_genus_two : genusTwo 6 s3mul comm6 0 = 486 ∧
    4 * genusTwo 6 s3mul comm6 0 = mednykhCleared 6 [1, 1, 2] := by decide +kernel

/-! ## 4. Generation and a non-group loop -/

theorem q8_generated : ∀ x : Fin 8, Reachable q8mul 0 [2, 4] x := by
  have sound : ∀ x ∈ (List.finRange 8), Reachable q8mul 0 [2, 4] x := by
    intro x _
    match x with
    | 0 => exact ⟨[], by decide, rfl⟩
    | 1 => exact ⟨[2, 2], by decide, by decide⟩
    | 2 => exact ⟨[2], by decide, by decide⟩
    | 3 => exact ⟨[2, 2, 2], by decide, by decide⟩
    | 4 => exact ⟨[4], by decide, by decide⟩
    | 5 => exact ⟨[4, 4, 4], by decide, by decide⟩
    | 6 => exact ⟨[2, 4], by decide, by decide⟩
    | 7 => exact ⟨[4, 2], by decide, by decide⟩
  intro x
  exact (closed_exploration_exact q8mul 0 [2, 4] (List.finRange 8) (by decide) (by decide) sound x).1
    (List.mem_finRange x)

/-- The order-5 Latin square of the source: unit 0, every element its own inverse. -/
def loop5 (a b : Fin 5) : Fin 5 :=
  match a, b with
  | 0, b => b | a, 0 => a
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 2
  | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 3
  | 3, 1 => 2 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 1
  | 4, 1 => 3 | 4, 2 => 1 | 4, 3 => 2 | _, _ => 0

theorem latin_loop_not_group :
    (∀ a, loop5 0 a = a ∧ loop5 a 0 = a) ∧ (∀ a, loop5 a a = 0) ∧
      (∀ a c, ∃ b, loop5 a b = c) ∧ ¬ (∀ a b c, loop5 (loop5 a b) c = loop5 a (loop5 b c)) := by
  decide

end WitnessedDifference.ModularRecoupling
