import WitnessedDifference.FiniteHermitianization

/-!
# CayleyMengerSchlafli: Squared-Link Gram / Cayley-Menger Certificates, Partial-Inverse `QuadExt D`, Radical-Free Rational Schlafli (`d = 3, 4`), and Stellar Regge Stiffness (`DER-15010`, `DER-15011`)

Constructive Lean 4.33.0 core module over `WitnessedDifference.FiniteHermitianization.Q`
(zero Mathlib, zero `Classical.choice`, zero compiler-trusted decide; kernel dependencies restricted
to `{propext, Quot.sound}`).

**Units convention (radian units):** All dihedral variations `dTheta`, Schlafli summands,
and Regge Hessian entries in this file are in **radian units**. Full-turn curvature deficits
are kept strictly separate in `WitnessedDifference.CurvatureRefinement`.

**Read-only reference provenance:** `QuadExt` norm/conjugate ideas adapted from
`theory_of_finite_quantum_mechanics@8938928218` (`U1QuadraticTowerAndCayleyStone.lean`),
ported to Lean 4.33.0 core over `Q` with norm-checked partial inversion (`Except GeoRefused`)
instead of an unrestricted field instance.

Main results:
1. **`DER-15010` (Partial-inverse `QuadExt D`, Gram / Cayley-Menger normalization, and
   mixed-radical separation):**
   - `QuadExt D` over `Q` with `qnorm`, `qconj`, ring laws, and norm-checked partial inversion
     `quadInv : QuadExt D → Except GeoRefused (QuadExt D)` refusing split zero divisors at
     `D = 1` (`(1, 1) * (1, -1) = 0`, `quadInv_split_zero_divisor_refused`).
   - Constructive irrationality of `sqrt 2`, `sqrt 3`, `sqrt 6` over `Q` and the
     non-containment theorem `no_single_quadExt_contains_sqrt2_and_sqrt3` showing no single
     `QuadExt D` (`D : Int`) contains square roots of both `2` and `3`.
   - Column-0 Laplace determinant `det` over `Q` with elementary row-operation algebra and
     multiplicative law `det_mul : det (matMul A B) = det A * det B`.
   - Squared-link tables `SqTable d`, vertex-0 Gram matrix `gramMat`, bordered Cayley-Menger
     matrix `cmMat`, Heron `16 A^2` identity (`heron_16_area_sq`), and all-dimension
     Cayley-Menger identity `det_cmMat_eq : det (cmMat T) = negOnePow (d + 1) * qPow 2 d * det (gramMat T)`
     specialized to `d = 2, 3, 4` (`cayley_menger_d2`, `cayley_menger_d3`, `cayley_menger_d4`).
   - Concrete fixtures: corner tetrahedron `(0, e_1, e_2, e_3)` (`det G = 1`, `det CM = 8`,
     sloping link `s = 2`, opposite face `(2 A)^2 = 3`), unit regular tetrahedron (`det G = 1/2`,
     `det CM = 4`, face `(4 A)^2 = 3`, dihedral `(3 sin / 2)^2 = 2`), and unit regular
     4-simplex (`det G = 5/16`, `det CM = -5`).
2. **`DER-15011` (Radical-free rational Schlafli identity in `d = 3, 4` and stellar Regge
   stiffness):**
   - Barycentric-gradient Gram matrix `baryGram Ginv` (`b_{ij}` with vanishing row/column sums)
     and tangent `dBaryGram Ginv dG` via `d(G^{-1}) = -G^{-1} (dG) G^{-1}`.
   - Purely rational quantities `schlafliP B i j = b_{ii} b_{jj} - b_{ij}^2` and
     `schlafliT B dB i j = db_{ij} - (b_{ij} / 2) * (db_{ii} / b_{ii} + db_{jj} / b_{jj})`.
   - All-dimension Jacobi `2 x 2` complementary minor identity `jacobi_complementary_minor_2x2`
     plus vertex-reindexing invariance `reindex_gramMat_eq` establishing
     `((d - 2)!)^2 H_{ij}^2 = det(G) * P_{ij}` directly in `Q` for `d = 3` (`hinge_content_sq_d3_12`)
     and `d = 4` (`hinge_content_sq_d4_12`).
   - Algebraic geometric bridge `schlafli_cosSq_add_sinSq`, `schlafli_dCosSq`, and
     `schlafli_geometric_sum_zero` linking `cos theta_{ij} = -b_{ij} / sqrt(b_{ii} b_{jj})`,
     `d theta_{ij} = T_{ij} / sqrt(P_{ij})`, and `H_{ij} d theta_{ij} = (sqrt(det G) / (d - 2)!) T_{ij}`
     to the radical-free rational cancellation `schlafli_upper_sum_zero` (`sum_{0 <= i < j <= d} T_{ij} = 0`),
     explicitly specialized to `d = 3` (`schlafli_rational_d3`) and `d = 4` (`schlafli_rational_d4`).
   - Origin stellar subdivision of regular outer tetrahedron `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`
     (fixed outer `s = 8`, varied internal `s_i = 3`, exterior boundary term included):
     all 16 entries of `stellarHessian` equal `1 / 4` (`stellarHessian_all_quarter`),
     the 3 translation gauge modes `ds_i = -2 (v_i · w)` are linearly independent and span
     `ker stellarHessian = {v | v 0 + v 1 + v 2 + v 3 = 0}` (`stellar_translation_modes_span_kernel`),
     and quotient rank equals `1` (`stellar_quotient_rank_one`).

Terms used: `S0_lean_core_host` (`OWE-01`).
-/

set_option autoImplicit false

namespace WitnessedDifference.CayleyMengerSchlafli

open WitnessedDifference.FiniteHermitianization

/-! ## 1. Constructive `Q` arithmetic and irrationality of `sqrt 2`, `sqrt 3`, `sqrt 6` -/

def intToQ (z : Int) : Q := Q.ofInt z
def natToQ (n : Nat) : Q := Q.ofInt (Int.ofNat n)

theorem q_two_ne_zero : (2 : Q) ≠ 0 := by decide
theorem q_four_ne_zero : (4 : Q) ≠ 0 := by decide

theorem q_mul_left_cancel {a b c : Q} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by
    have heq : a * (b - c) = a * b - a * c := by rat_ring
    rw [heq, h, Q.sub_self]
  have hbc : b - c = 0 := (Q.mul_eq_zero.mp h0).resolve_left ha
  exact Q.eq_of_sub_eq_zero hbc

theorem q_two_mul_div_two_eq (a : Q) : (2 * a) / 2 = a := by
  rw [Q.div_def, Q.mul_comm 2 a, Q.mul_assoc, Q.mul_inv_cancel 2 q_two_ne_zero, Q.mul_one]

theorem q_half_add_half (a : Q) : a / 2 + a / 2 = a := by
  rw [Q.add_div, ← Q.two_mul, q_two_mul_div_two_eq]

theorem q_div_two_mul_two (a : Q) : (a / 2) * 2 = a :=
  Q.div_mul_cancel q_two_ne_zero

theorem q_two_mul_div_two (a : Q) : 2 * (a / 2) = a :=
  Q.mul_div_cancel q_two_ne_zero

theorem q_inv_ne_zero {a : Q} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h0
  have h1 := Q.mul_inv_cancel a ha
  rw [h0, Q.mul_zero] at h1
  exact (by decide : (1 : Q) ≠ 0) h1.symm

theorem q_div_eq_div_iff {a b c d : Q} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (· * (b * d)) h
    have hL : a / b * (b * d) = a * d := by
      calc a / b * (b * d) = (a / b * b) * d := by rat_ring
        _ = a * d := by rw [Q.div_mul_cancel hb]
    have hR : c / d * (b * d) = c * b := by
      calc c / d * (b * d) = (c / d * d) * b := by rat_ring
        _ = c * b := by rw [Q.div_mul_cancel hd]
    rw [hL, hR] at h1
    exact h1
  · intro h
    rw [Q.div_eq_iff hb]
    have h1 : c / d * b * d = a * d := by
      calc c / d * b * d = (c / d * d) * b := by rat_ring
        _ = c * b := by rw [Q.div_mul_cancel hd]
        _ = a * d := h.symm
    have h2 : d * a = d * (c / d * b) := by
      calc d * a = a * d := Q.mul_comm d a
        _ = c / d * b * d := h1.symm
        _ = d * (c / d * b) := Q.mul_comm _ d
    exact q_mul_left_cancel hd h2

theorem q_ofInt_add (a b : Int) : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b := by
  apply Quotient.sound
  change RawRat.equiv _ _
  dsimp [RawRat.equiv, RawRat.ofInt, RawRat.add]
  int_ring

theorem q_ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b := by
  apply Quotient.sound
  change RawRat.equiv _ _
  dsimp [RawRat.equiv, RawRat.ofInt, RawRat.mul]

theorem q_ofInt_neg (a : Int) : Q.ofInt (-a) = -Q.ofInt a := by
  apply Quotient.sound
  change RawRat.equiv _ _
  dsimp [RawRat.equiv, RawRat.ofInt, RawRat.neg]

def qPow (c : Q) : Nat → Q
  | 0 => 1
  | n + 1 => c * qPow c n

def negOnePow (n : Nat) : Q :=
  if n % 2 = 0 then 1 else -1

theorem negOnePow_zero : negOnePow 0 = 1 := rfl

theorem negOnePow_succ (n : Nat) : negOnePow (n + 1) = -negOnePow n := by
  unfold negOnePow
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, Q.neg_neg]

theorem qPow_neg_two (d : Nat) : qPow (-2 : Q) d = negOnePow d * qPow 2 d := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [qPow, negOnePow_succ, ih]
    rat_ring

/-! ### Constructive irrationality of `sqrt 2`, `sqrt 3`, and `sqrt 6` -/

private theorem nat_two_dvd_of_sq_even {a : Nat} (h : (a * a) % 2 = 0) : a % 2 = 0 := by
  have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hm with h0 | h1
  · exact h0
  · let q := a / 2
    have ha : a = 2 * q + 1 := by omega
    have hexp : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by
      have h1' : (2 * q + 1) * (2 * q + 1) = (2 * q) * (2 * q) + 2 * q + 2 * q + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have h2' : (2 * q) * (2 * q) = 2 * (2 * q * q) := by
        rw [Nat.mul_assoc 2 q (2 * q), Nat.mul_left_comm q 2 q, ← Nat.mul_assoc 2 q q]
      have h3' : 2 * (2 * q * q + 2 * q) = 2 * (2 * q * q) + 2 * (2 * q) := Nat.mul_add _ _ _
      omega
    rw [ha, hexp] at h
    omega

private theorem nat_three_dvd_of_sq_mod3 {a : Nat} (h : (a * a) % 3 = 0) : a % 3 = 0 := by
  have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · exact h0
  · let q := a / 3
    have ha : a = 3 * q + 1 := by omega
    have hexp : (3 * q + 1) * (3 * q + 1) = 3 * (3 * q * q + 2 * q) + 1 := by
      have h1' : (3 * q + 1) * (3 * q + 1) = (3 * q) * (3 * q) + 3 * q + 3 * q + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have h2' : (3 * q) * (3 * q) = 3 * (3 * q * q) := by
        rw [Nat.mul_assoc 3 q (3 * q), Nat.mul_left_comm q 3 q, ← Nat.mul_assoc 3 q q]
      have h3' : 3 * (3 * q * q + 2 * q) = 3 * (3 * q * q) + 3 * (2 * q) := Nat.mul_add _ _ _
      omega
    rw [ha, hexp] at h
    omega
  · let q := a / 3
    have ha : a = 3 * q + 2 := by omega
    have hexp : (3 * q + 2) * (3 * q + 2) = 3 * (3 * q * q + 4 * q + 1) + 1 := by
      have h1' : (3 * q + 2) * (3 * q + 2) = (3 * q) * (3 * q) + 2 * (3 * q) + 2 * (3 * q) + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (3 * q) 2]
        omega
      have h2' : (3 * q) * (3 * q) = 3 * (3 * q * q) := by
        rw [Nat.mul_assoc 3 q (3 * q), Nat.mul_left_comm q 3 q, ← Nat.mul_assoc 3 q q]
      have h3' : 3 * (3 * q * q + 4 * q + 1) = 3 * (3 * q * q) + 3 * (4 * q) + 3 := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    rw [ha, hexp] at h
    omega

theorem not_nat_sq_eq_two_mul_sq (a : Nat) : ∀ b : Nat, b ≠ 0 → a * a ≠ 2 * (b * b) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hb heq
    have ha_even : a % 2 = 0 := nat_two_dvd_of_sq_even (by omega)
    have ha_pos : 0 < a := by
      by_cases h0 : a = 0
      · subst h0
        have hb2 : 0 < b * b := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
        omega
      · exact Nat.pos_of_ne_zero h0
    let a' := a / 2
    have ha_eq : a = 2 * a' := by omega
    have hbb : b * b = 2 * (a' * a') := by
      have h4 : (2 * a') * (2 * a') = 4 * (a' * a') := by
        rw [Nat.mul_assoc, Nat.mul_left_comm a' 2 a', ← Nat.mul_assoc]
      rw [ha_eq, h4] at heq
      omega
    have hb_even : b % 2 = 0 := nat_two_dvd_of_sq_even (by omega)
    let b' := b / 2
    have hb_eq : b = 2 * b' := by omega
    have hb'_ne : b' ≠ 0 := by omega
    have hnext : a' * a' = 2 * (b' * b') := by
      have h4 : (2 * b') * (2 * b') = 4 * (b' * b') := by
        rw [Nat.mul_assoc, Nat.mul_left_comm b' 2 b', ← Nat.mul_assoc]
      rw [hb_eq, h4] at hbb
      omega
    exact ih a' (by omega) b' hb'_ne hnext

theorem not_nat_sq_eq_three_mul_sq (a : Nat) : ∀ b : Nat, b ≠ 0 → a * a ≠ 3 * (b * b) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hb heq
    have ha_mod3 : a % 3 = 0 := nat_three_dvd_of_sq_mod3 (by omega)
    have ha_pos : 0 < a := by
      by_cases h0 : a = 0
      · subst h0
        have hb2 : 0 < b * b := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
        omega
      · exact Nat.pos_of_ne_zero h0
    let a' := a / 3
    have ha_eq : a = 3 * a' := by omega
    have hbb : b * b = 3 * (a' * a') := by
      have h9 : (3 * a') * (3 * a') = 9 * (a' * a') := by
        rw [Nat.mul_assoc, Nat.mul_left_comm a' 3 a', ← Nat.mul_assoc]
      rw [ha_eq, h9] at heq
      omega
    have hb_mod3 : b % 3 = 0 := nat_three_dvd_of_sq_mod3 (by omega)
    let b' := b / 3
    have hb_eq : b = 3 * b' := by omega
    have hb'_ne : b' ≠ 0 := by omega
    have hnext : a' * a' = 3 * (b' * b') := by
      have h9 : (3 * b') * (3 * b') = 9 * (b' * b') := by
        rw [Nat.mul_assoc, Nat.mul_left_comm b' 3 b', ← Nat.mul_assoc]
      rw [hb_eq, h9] at hbb
      omega
    exact ih a' (by omega) b' hb'_ne hnext

theorem not_nat_sq_eq_six_mul_sq (a : Nat) : ∀ b : Nat, b ≠ 0 → a * a ≠ 6 * (b * b) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hb heq
    have ha_even : a % 2 = 0 := nat_two_dvd_of_sq_even (by omega)
    have ha_pos : 0 < a := by
      by_cases h0 : a = 0
      · subst h0
        have hb2 : 0 < b * b := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
        omega
      · exact Nat.pos_of_ne_zero h0
    let a' := a / 2
    have ha_eq : a = 2 * a' := by omega
    have h3bb : 3 * (b * b) = 2 * (a' * a') := by
      have h4 : (2 * a') * (2 * a') = 4 * (a' * a') := by
        rw [Nat.mul_assoc, Nat.mul_left_comm a' 2 a', ← Nat.mul_assoc]
      rw [ha_eq, h4] at heq
      omega
    have hb_even : b % 2 = 0 := nat_two_dvd_of_sq_even (by omega)
    let b' := b / 2
    have hb_eq : b = 2 * b' := by omega
    have hb'_ne : b' ≠ 0 := by omega
    have hnext : a' * a' = 6 * (b' * b') := by
      have h4 : (2 * b') * (2 * b') = 4 * (b' * b') := by
        rw [Nat.mul_assoc, Nat.mul_left_comm b' 2 b', ← Nat.mul_assoc]
      rw [hb_eq, h4] at h3bb
      omega
    exact ih a' (by omega) b' hb'_ne hnext

private theorem natAbs_sq_of_int_eq {a b : Int} {k : Nat}
    (h : a * a = Int.ofNat k * (b * b)) :
    a.natAbs * a.natAbs = k * (b.natAbs * b.natAbs) := by
  have hL : (a * a).natAbs = a.natAbs * a.natAbs := Int.natAbs_mul a a
  have hR : (Int.ofNat k * (b * b)).natAbs = k * (b.natAbs * b.natAbs) := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    rfl
  rw [← hL, ← hR, h]

theorem not_rat_sq_eq_two (r : Q) : r * r ≠ 2 := by
  induction r using Quotient.ind with
  | _ a =>
    intro h
    have heq := Quotient.exact h
    change (a.num * a.num) * 1 = 2 * (a.den * a.den) at heq
    have h1 : a.num * a.num = Int.ofNat 2 * (a.den * a.den) := by
      change a.num * a.num = 2 * (a.den * a.den)
      rw [Int.mul_one] at heq
      exact heq
    have hnat := natAbs_sq_of_int_eq h1
    have hden_ne : a.den.natAbs ≠ 0 := by
      have hdp := a.den_pos
      omega
    exact not_nat_sq_eq_two_mul_sq a.num.natAbs a.den.natAbs hden_ne hnat

theorem not_rat_sq_eq_three (r : Q) : r * r ≠ 3 := by
  induction r using Quotient.ind with
  | _ a =>
    intro h
    have heq := Quotient.exact h
    change (a.num * a.num) * 1 = 3 * (a.den * a.den) at heq
    have h1 : a.num * a.num = Int.ofNat 3 * (a.den * a.den) := by
      change a.num * a.num = 3 * (a.den * a.den)
      rw [Int.mul_one] at heq
      exact heq
    have hnat := natAbs_sq_of_int_eq h1
    have hden_ne : a.den.natAbs ≠ 0 := by
      have hdp := a.den_pos
      omega
    exact not_nat_sq_eq_three_mul_sq a.num.natAbs a.den.natAbs hden_ne hnat

theorem not_rat_sq_eq_six (r : Q) : r * r ≠ 6 := by
  induction r using Quotient.ind with
  | _ a =>
    intro h
    have heq := Quotient.exact h
    change (a.num * a.num) * 1 = 6 * (a.den * a.den) at heq
    have h1 : a.num * a.num = Int.ofNat 6 * (a.den * a.den) := by
      change a.num * a.num = 6 * (a.den * a.den)
      rw [Int.mul_one] at heq
      exact heq
    have hnat := natAbs_sq_of_int_eq h1
    have hden_ne : a.den.natAbs ≠ 0 := by
      have hdp := a.den_pos
      omega
    exact not_nat_sq_eq_six_mul_sq a.num.natAbs a.den.natAbs hden_ne hnat

/-! ## 2. `GeoRefused` and partial-inverse `QuadExt D` (`DER-15010`) -/

/-- Typed geometric refusal values matching the Rust checked oracle. -/
inductive GeoRefused where
  | zeroNorm (D : Int) (re im : Q)
  | nonPositiveGramMinor (dim : Nat)
  | degenerateSimplex
  | invalidTable
  deriving DecidableEq

/-- Quadratic ring extension `Q[rho]/(rho^2 - D)` represented as `re + im * rho`.
Do NOT equip `QuadExt D` with a total field inverse: at `D = 1` it carries split zero divisors. -/
structure QuadExt (D : Int) where
  re : Q
  im : Q
  deriving DecidableEq

namespace QuadExt

def ofQ (D : Int) (r : Q) : QuadExt D := ⟨r, 0⟩
def qzero (D : Int) : QuadExt D := ⟨0, 0⟩
def qone (D : Int) : QuadExt D := ⟨1, 0⟩
def qrad (D : Int) : QuadExt D := ⟨0, 1⟩
def qadd {D : Int} (x y : QuadExt D) : QuadExt D := ⟨x.re + y.re, x.im + y.im⟩
def qsub {D : Int} (x y : QuadExt D) : QuadExt D := ⟨x.re - y.re, x.im - y.im⟩
def qneg {D : Int} (x : QuadExt D) : QuadExt D := ⟨-x.re, -x.im⟩
def qmul {D : Int} (x y : QuadExt D) : QuadExt D :=
  ⟨x.re * y.re + intToQ D * x.im * y.im, x.re * y.im + x.im * y.re⟩
def qconj {D : Int} (x : QuadExt D) : QuadExt D := ⟨x.re, -x.im⟩
def qnorm {D : Int} (x : QuadExt D) : Q := x.re * x.re - intToQ D * x.im * x.im

theorem ext {D : Int} {x y : QuadExt D} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  simp only [QuadExt.mk.injEq] at hre him ⊢
  exact ⟨hre, him⟩

theorem qadd_comm {D : Int} (x y : QuadExt D) : qadd x y = qadd y x := by
  apply ext <;> simp only [qadd] <;> rat_ring

theorem qadd_assoc {D : Int} (x y z : QuadExt D) : qadd (qadd x y) z = qadd x (qadd y z) := by
  apply ext <;> simp only [qadd] <;> rat_ring

theorem qmul_comm {D : Int} (x y : QuadExt D) : qmul x y = qmul y x := by
  apply ext <;> simp only [qmul] <;> rat_ring

theorem qmul_assoc {D : Int} (x y z : QuadExt D) : qmul (qmul x y) z = qmul x (qmul y z) := by
  apply ext
  · simp only [qmul]
    have h1 : (x.re * y.re + intToQ D * x.im * y.im) * z.re =
        x.re * (y.re * z.re) + intToQ D * x.im * (y.im * z.re) := by rat_ring
    have h2 : intToQ D * (x.re * y.im + x.im * y.re) * z.im =
        x.re * (intToQ D * y.im * z.im) + intToQ D * x.im * (y.re * z.im) := by rat_ring
    rw [h1, h2]
    have h3 : x.re * (y.re * z.re + intToQ D * y.im * z.im) =
        x.re * (y.re * z.re) + x.re * (intToQ D * y.im * z.im) := Q.mul_add _ _ _
    have h4 : intToQ D * x.im * (y.re * z.im + y.im * z.re) =
        intToQ D * x.im * (y.re * z.im) + intToQ D * x.im * (y.im * z.re) := Q.mul_add _ _ _
    rw [h3, h4]
    rat_ring
  · simp only [qmul]
    have h1 : (x.re * y.re + intToQ D * x.im * y.im) * z.im =
        x.re * (y.re * z.im) + x.im * (intToQ D * y.im * z.im) := by rat_ring
    have h2 : (x.re * y.im + x.im * y.re) * z.re =
        x.re * (y.im * z.re) + x.im * (y.re * z.re) := by rat_ring
    rw [h1, h2]
    have h3 : x.re * (y.re * z.im + y.im * z.re) =
        x.re * (y.re * z.im) + x.re * (y.im * z.re) := Q.mul_add _ _ _
    have h4 : x.im * (y.re * z.re + intToQ D * y.im * z.im) =
        x.im * (y.re * z.re) + x.im * (intToQ D * y.im * z.im) := Q.mul_add _ _ _
    rw [h3, h4]
    rat_ring

theorem qmul_add {D : Int} (x y z : QuadExt D) :
    qmul x (qadd y z) = qadd (qmul x y) (qmul x z) := by
  apply ext <;> simp only [qmul, qadd] <;> rat_ring

theorem qrad_sq (D : Int) : qmul (qrad D) (qrad D) = ofQ D (intToQ D) := by
  apply ext <;> simp only [qmul, qrad, ofQ] <;> rat_ring

theorem qmul_qconj {D : Int} (x : QuadExt D) :
    qmul x (qconj x) = ofQ D (qnorm x) := by
  apply ext <;> simp only [qmul, qconj, ofQ, qnorm] <;> rat_ring

theorem qnorm_mul {D : Int} (x y : QuadExt D) :
    qnorm (qmul x y) = qnorm x * qnorm y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  let k := intToQ D
  change (a * c + k * b * d) * (a * c + k * b * d) -
      k * (a * d + b * c) * (a * d + b * c) =
      (a * a - k * b * b) * (c * c - k * d * d)
  have h1 : (a * c + k * b * d) * (a * c + k * b * d) =
      (a * a) * (c * c) + 2 * k * a * b * c * d + (k * b * b) * (k * d * d) := by
    have t1 : (a * c + k * b * d) * (a * c + k * b * d) =
        (a * c) * (a * c) + (a * c) * (k * b * d) + (k * b * d) * (a * c) + (k * b * d) * (k * b * d) := by
      rw [Q.add_mul, Q.mul_add, Q.mul_add, ← Q.add_assoc]
    rw [t1]
    have t2 : (a * c) * (a * c) = (a * a) * (c * c) := by rat_ring
    have t3 : (a * c) * (k * b * d) = k * a * b * c * d := by rat_ring
    have t4 : (k * b * d) * (a * c) = k * a * b * c * d := by rat_ring
    have t5 : (k * b * d) * (k * b * d) = (k * b * b) * (k * d * d) := by rat_ring
    have hcombine : ∀ p q r : Q, p + q + q + r = p + 2 * q + r := by
      intro p q r; rat_ring
    rw [t2, t3, t4, t5]
    have h2q : 2 * (k * a * b * c * d) = 2 * k * a * b * c * d := by rat_ring
    rw [hcombine, h2q]
  have h2 : k * (a * d + b * c) * (a * d + b * c) =
      (a * a) * (k * d * d) + 2 * k * a * b * c * d + (k * b * b) * (c * c) := by
    have t1 : (a * d + b * c) * (a * d + b * c) =
        (a * d) * (a * d) + (a * d) * (b * c) + (b * c) * (a * d) + (b * c) * (b * c) := by
      rw [Q.add_mul, Q.mul_add, Q.mul_add, ← Q.add_assoc]
    rw [Q.mul_assoc, t1]
    have t2 : k * ((a * d) * (a * d)) = (a * a) * (k * d * d) := by rat_ring
    have t3 : k * ((a * d) * (b * c)) = k * a * b * c * d := by rat_ring
    have t4 : k * ((b * c) * (a * d)) = k * a * b * c * d := by rat_ring
    have t5 : k * ((b * c) * (b * c)) = (k * b * b) * (c * c) := by rat_ring
    have hcombine : ∀ p q r : Q, p + q + q + r = p + 2 * q + r := by
      intro p q r; rat_ring
    rw [Q.mul_add, Q.mul_add, Q.mul_add, t2, t3, t4, t5]
    have h2q : 2 * (k * a * b * c * d) = 2 * k * a * b * c * d := by rat_ring
    rw [hcombine, h2q]
  have h3 : (a * a - k * b * b) * (c * c - k * d * d) =
      (a * a) * (c * c) - (a * a) * (k * d * d) - (k * b * b) * (c * c) + (k * b * b) * (k * d * d) := by
    have hfo : ∀ p q r s : Q, (p - q) * (r - s) = p * r - p * s - q * r + q * s := by
      intro p q r s; rat_ring
    exact hfo _ _ _ _
  have hfin : ∀ p q r s t : Q, (p + q + r) - (s + q + t) = p - s - t + r := by
    intro p q r s t; rat_ring
  rw [h1, h2, h3]
  exact hfin _ _ _ _ _

/-- Norm-checked partial inversion on `QuadExt D`, refusing zero-norm elements (including
split zero divisors at `D = 1`). -/
def quadInv {D : Int} (x : QuadExt D) : Except GeoRefused (QuadExt D) :=
  let n := qnorm x
  if n = 0 then Except.error (GeoRefused.zeroNorm D x.re x.im)
  else Except.ok ⟨x.re / n, -x.im / n⟩

theorem quadInv_error_iff {D : Int} (x : QuadExt D) :
    quadInv x = Except.error (GeoRefused.zeroNorm D x.re x.im) ↔ qnorm x = 0 := by
  unfold quadInv
  dsimp only
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    constructor
    · intro hEq; cases hEq
    · intro h0; exact (h h0).elim

theorem quadInv_mul_cancel {D : Int} {x y : QuadExt D} (h : quadInv x = Except.ok y) :
    qmul x y = qone D ∧ qmul y x = qone D := by
  unfold quadInv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hn
    cases h
    have hright : qmul x ⟨x.re / qnorm x, -x.im / qnorm x⟩ = qone D := by
      apply ext
      · simp only [qmul, qone]
        have hcalc : x.re * (x.re / qnorm x) + intToQ D * x.im * (-x.im / qnorm x) =
            qnorm x / qnorm x := by
          simp only [qnorm, Q.div_def]
          rat_ring
        rw [hcalc, Q.div_self hn]
      · simp only [qmul, qone, Q.div_def]
        rat_ring
    exact ⟨hright, by rw [qmul_comm, hright]⟩

/-- At `D = 1`, `(1, 1)` and `(1, -1)` are nonzero split zero divisors whose product is `0`,
and `quadInv` refuses `(1, 1)` with `GeoRefused.zeroNorm`. -/
theorem quadInv_split_zero_divisor_refused :
    let u : QuadExt 1 := ⟨1, 1⟩
    let v : QuadExt 1 := ⟨1, -1⟩
    u ≠ qzero 1 ∧ v ≠ qzero 1 ∧ qmul u v = qzero 1 ∧
      quadInv u = Except.error (GeoRefused.zeroNorm 1 1 1) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [quadInv_error_iff]
  decide

/-- No single quadratic extension `QuadExt D` (`D : Int`) contains square roots of both `2`
and `3` simultaneously. -/
theorem no_single_quadExt_contains_sqrt2_and_sqrt3 (D : Int) :
    ¬ ((∃ x : QuadExt D, qmul x x = ofQ D 2) ∧ (∃ y : QuadExt D, qmul y y = ofQ D 3)) := by
  rintro ⟨⟨⟨a, b⟩, hx⟩, ⟨⟨c, d⟩, hy⟩⟩
  have hx_re : a * a + intToQ D * b * b = 2 := congrArg QuadExt.re hx
  have hx_im : a * b + b * a = 0 := congrArg QuadExt.im hx
  have hy_re : c * c + intToQ D * d * d = 3 := congrArg QuadExt.re hy
  have hy_im : c * d + d * c = 0 := congrArg QuadExt.im hy
  have hab : a = 0 ∨ b = 0 := by
    have h2ab : 2 * (a * b) = 0 := by
      have : 2 * (a * b) = a * b + b * a := by rat_ring
      rw [this, hx_im]
    exact Q.mul_eq_zero.mp ((Q.mul_eq_zero.mp h2ab).resolve_left q_two_ne_zero)
  have hcd : c = 0 ∨ d = 0 := by
    have h2cd : 2 * (c * d) = 0 := by
      have : 2 * (c * d) = c * d + d * c := by rat_ring
      rw [this, hy_im]
    exact Q.mul_eq_zero.mp ((Q.mul_eq_zero.mp h2cd).resolve_left q_two_ne_zero)
  have ha0 : a = 0 := by
    rcases hab with ha | hb
    · exact ha
    · rw [hb] at hx_re
      have ha2 : a * a = 2 := by
        calc a * a = a * a + intToQ D * 0 * 0 := by rat_ring
          _ = 2 := hx_re
      exact (not_rat_sq_eq_two a ha2).elim
  have hc0 : c = 0 := by
    rcases hcd with hc | hd
    · exact hc
    · rw [hd] at hy_re
      have hc2 : c * c = 3 := by
        calc c * c = c * c + intToQ D * 0 * 0 := by rat_ring
          _ = 3 := hy_re
      exact (not_rat_sq_eq_three c hc2).elim
  rw [ha0] at hx_re
  rw [hc0] at hy_re
  have hDb : intToQ D * (b * b) = 2 := by
    calc intToQ D * (b * b) = 0 * 0 + intToQ D * b * b := by rat_ring
      _ = 2 := hx_re
  have hDd : intToQ D * (d * d) = 3 := by
    calc intToQ D * (d * d) = 0 * 0 + intToQ D * d * d := by rat_ring
      _ = 3 := hy_re
  have hsq6 : (intToQ D * b * d) * (intToQ D * b * d) = 6 := by
    calc (intToQ D * b * d) * (intToQ D * b * d)
      _ = (intToQ D * (b * b)) * (intToQ D * (d * d)) := by rat_ring
      _ = 2 * 3 := by rw [hDb, hDd]
      _ = 6 := by decide
  exact not_rat_sq_eq_six (intToQ D * b * d) hsq6

end QuadExt

/-! ## 3. Finite sums, `succAbove`, matrices over `Q`, determinant, and `det_mul` -/

/-- Self-contained Lean-core `succAbove : Fin (n + 1) → Fin n → Fin (n + 1)`. -/
def succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem succAbove_val_of_lt {n : Nat} {p : Fin (n + 1)} {i : Fin n} (h : i.val < p.val) :
    (succAbove p i).val = i.val := by
  dsimp [succAbove]
  rw [if_pos h]

theorem succAbove_val_of_ge {n : Nat} {p : Fin (n + 1)} {i : Fin n} (h : ¬ i.val < p.val) :
    (succAbove p i).val = i.val + 1 := by
  dsimp [succAbove]
  rw [if_neg h]

theorem succAbove_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : succAbove p i ≠ p := by
  intro hEq
  have hv := congrArg Fin.val hEq
  dsimp [succAbove] at hv
  split at hv <;> dsimp at hv <;> omega

theorem succAbove_injective {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : succAbove p i = succAbove p j) : i = j := by
  have hv := congrArg Fin.val h
  dsimp [succAbove] at hv
  split at hv <;> split at hv <;> dsimp at hv <;> (apply Fin.ext; omega)

theorem succAbove_zero_eq_succ {n : Nat} (r : Fin n) :
    succAbove (0 : Fin (n + 1)) r = r.succ := by
  apply Fin.ext
  exact succAbove_val_of_ge (by change ¬ (r.val < 0); omega)

theorem succAbove_one_zero {n : Nat} :
    succAbove (1 : Fin (n + 2)) (0 : Fin (n + 1)) = (0 : Fin (n + 2)) := by
  apply Fin.ext
  exact succAbove_val_of_lt (by change 0 < 1; omega)

theorem succAbove_one_succ {n : Nat} (r : Fin n) :
    succAbove (1 : Fin (n + 2)) r.succ = r.succ.succ := by
  apply Fin.ext
  exact succAbove_val_of_ge (by change ¬ (r.val + 1 < 1); omega)

def sumFin : (n : Nat) → (Fin n → Q) → Q
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

theorem sumFin_zero (f : Fin 0 → Q) : sumFin 0 f = 0 := rfl

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Q) :
    sumFin (n + 1) f = f 0 + sumFin n (fun i => f i.succ) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ, h 0]
    rw [ih (fun i => h i.succ)]

theorem sumFin_zero_fn (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ, ih]
    rat_ring

theorem sumFin_add {n : Nat} (f g : Fin n → Q) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp only [sumFin_zero]; rat_ring
  | succ n ih =>
    simp only [sumFin_succ, ih]
    rat_ring

theorem sumFin_sub {n : Nat} (f g : Fin n → Q) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp only [sumFin_zero]; rat_ring
  | succ n ih =>
    simp only [sumFin_succ, ih]
    rat_ring

theorem sumFin_neg {n : Nat} (f : Fin n → Q) :
    sumFin n (fun i => -f i) = -sumFin n f := by
  induction n with
  | zero => simp only [sumFin_zero]; rat_ring
  | succ n ih =>
    simp only [sumFin_succ, ih]
    rat_ring

theorem sumFin_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp only [sumFin_zero]; rat_ring
  | succ n ih =>
    simp only [sumFin_succ, ih]
    rat_ring

theorem sumFin_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp only [sumFin_zero]; rat_ring
  | succ n ih =>
    simp only [sumFin_succ, ih]
    rat_ring

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Q) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin_zero]
    exact (sumFin_zero_fn n).symm
  | succ m ih =>
    simp only [sumFin_succ, ih, sumFin_add]

theorem sumFin_single {n : Nat} (k : Fin n) (v : Q) :
    sumFin n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ ?_ k
    · simp only [sumFin_succ, ↓reduceIte]
      have hz : sumFin n (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 0) = 0 := by
        rw [sumFin_congr (fun i => if_neg (Fin.succ_ne_zero i))]
        exact sumFin_zero_fn n
      rw [hz, Q.add_zero]
    · intro k'
      simp only [sumFin_succ, (Fin.succ_ne_zero k').symm, ↓reduceIte, Q.zero_add]
      have hc : (fun i : Fin n => if i.succ = k'.succ then v else 0) =
          (fun i : Fin n => if i = k' then v else 0) := by
        funext i
        by_cases h : i = k'
        · subst h; simp
        · have hs : i.succ ≠ k'.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp [h, hs]
      rw [hc, ih k']

theorem sumFin_single_left {n : Nat} (k : Fin n) (v : Q) :
    sumFin n (fun i => if k = i then v else 0) = v := by
  have hc : (fun i : Fin n => if k = i then v else 0) =
      (fun i : Fin n => if i = k then v else 0) := by
    funext i
    by_cases h : k = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hc]
  exact sumFin_single k v

def sumUpper : (n : Nat) → (Fin n → Fin n → Q) → Q
  | 0, _ => 0
  | n + 1, f => sumFin n (fun j => f 0 j.succ) + sumUpper n (fun i j => f i.succ j.succ)

theorem two_mul_sumUpper {n : Nat} (f : Fin n → Fin n → Q)
    (hsym : ∀ i j, f j i = f i j) (hdiag : ∀ i, f i i = 0) :
    2 * sumUpper n f = sumFin n (fun i => sumFin n (fun j => f i j)) := by
  induction n with
  | zero =>
    simp only [sumUpper, sumFin_zero]
    rat_ring
  | succ n ih =>
    simp only [sumUpper, sumFin_succ, hdiag 0, Q.zero_add]
    have hsplit :
        sumFin n (fun i => f i.succ 0 + sumFin n (fun j => f i.succ j.succ)) =
          sumFin n (fun i => f i.succ 0) +
            sumFin n (fun i => sumFin n (fun j => f i.succ j.succ)) :=
      sumFin_add _ _
    rw [hsplit]
    have hcol : sumFin n (fun i => f i.succ 0) = sumFin n (fun j => f 0 j.succ) :=
      sumFin_congr (fun i => hsym 0 i.succ)
    rw [hcol, ← ih (fun i j => f i.succ j.succ) (fun i j => hsym i.succ j.succ) (fun i => hdiag i.succ)]
    rat_ring

abbrev Mat (n : Nat) := Fin n → Fin n → Q

def matId (n : Nat) : Mat n := fun i j => if i = j then 1 else 0
def zeroMat (n : Nat) : Mat n := fun _ _ => 0
def matAdd {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j
def matNeg {n : Nat} (A : Mat n) : Mat n := fun i j => -A i j
def matSmul {n : Nat} (c : Q) (A : Mat n) : Mat n := fun i j => c * A i j
def matTrans {n : Nat} (A : Mat n) : Mat n := fun i j => A j i
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => sumFin n (fun k => A i k * B k j)
def matVec {n : Nat} (A : Mat n) (v : Fin n → Q) : Fin n → Q :=
  fun i => sumFin n (fun j => A i j * v j)

theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp [matMul]
  calc sumFin n (fun k => sumFin n (fun l => A i l * B l k) * C k j)
    _ = sumFin n (fun k => sumFin n (fun l => A i l * B l k * C k j)) := by
      exact sumFin_congr (fun k => (sumFin_mul_right _ _).symm)
    _ = sumFin n (fun l => sumFin n (fun k => A i l * B l k * C k j)) := sumFin_comm _
    _ = sumFin n (fun l => sumFin n (fun k => A i l * (B l k * C k j))) := by
      exact sumFin_congr (fun l => sumFin_congr (fun k => Q.mul_assoc _ _ _))
    _ = sumFin n (fun l => A i l * sumFin n (fun k => B l k * C k j)) := by
      exact sumFin_congr (fun l => sumFin_mul_left _ _)

theorem matMul_id_left {n : Nat} (A : Mat n) : matMul (matId n) A = A := by
  funext i j
  dsimp [matMul, matId]
  have hc : (fun k => (if i = k then (1 : Q) else 0) * A k j) =
      (fun k => if i = k then A i j else 0) := by
    funext k
    by_cases h : i = k
    · subst h; simp [Q.one_mul]
    · simp [h, Q.zero_mul]
  rw [hc]
  exact sumFin_single_left i (A i j)

theorem matMul_id_right {n : Nat} (A : Mat n) : matMul A (matId n) = A := by
  funext i j
  dsimp [matMul, matId]
  have hc : (fun k => A i k * (if k = j then (1 : Q) else 0)) =
      (fun k => if k = j then A i j else 0) := by
    funext k
    by_cases h : k = j
    · subst h; simp [Q.mul_one]
    · simp [h, Q.mul_zero]
  rw [hc]
  exact sumFin_single j (A i j)

/-! ### Column-0 Laplace determinant and row-operation theorems -/

def submatCol0 {n : Nat} (M : Mat (n + 1)) (i : Fin (n + 1)) : Mat n :=
  fun r c => M (succAbove i r) c.succ

def det : {n : Nat} → Mat n → Q
  | 0, _ => 1
  | n + 1, M => sumFin (n + 1) (fun i => negOnePow i.val * M i 0 * det (submatCol0 M i))

theorem det_zero (M : Mat 0) : det M = 1 := rfl

theorem det_succ {n : Nat} (M : Mat (n + 1)) :
    det M = sumFin (n + 1) (fun i => negOnePow i.val * M i 0 * det (submatCol0 M i)) := rfl

theorem det_congr {n : Nat} {A B : Mat n} (h : ∀ i j, A i j = B i j) : det A = det B := by
  have hEq : A = B := by funext i j; exact h i j
  rw [hEq]

def setRow {n : Nat} (M : Mat n) (r : Fin n) (v : Fin n → Q) : Mat n :=
  fun i j => if i = r then v j else M i j

theorem submatCol0_setRow_eq {n : Nat} (M : Mat (n + 1)) (r : Fin (n + 1)) (v : Fin (n + 1) → Q) :
    submatCol0 (setRow M r v) r = submatCol0 M r := by
  funext a b
  dsimp [submatCol0, setRow]
  rw [if_neg (succAbove_ne r a)]

theorem submatCol0_setRow_ne {n : Nat} (M : Mat (n + 1)) {i r : Fin (n + 1)} (hir : i ≠ r)
    (v : Fin (n + 1) → Q) :
    ∃ r' : Fin n, succAbove i r' = r ∧
      submatCol0 (setRow M r v) i = setRow (submatCol0 M i) r' (fun c => v c.succ) := by
  have hlt_or_gt : r.val < i.val ∨ i.val < r.val := by
    have hne : i.val ≠ r.val := fun h => hir (Fin.ext h)
    omega
  rcases hlt_or_gt with hlt | hgt
  · refine ⟨⟨r.val, by omega⟩, ?_, ?_⟩
    · apply Fin.ext
      exact succAbove_val_of_lt hlt
    · funext a b
      dsimp [submatCol0, setRow]
      by_cases ha : a = ⟨r.val, by omega⟩
      · subst ha
        have heq : succAbove i ⟨r.val, by omega⟩ = r := by
          apply Fin.ext; exact succAbove_val_of_lt hlt
        simp [heq]
      · have hne : succAbove i a ≠ r := by
          intro hEq
          apply ha
          apply Fin.ext
          have hv := congrArg Fin.val hEq
          dsimp [succAbove] at hv ⊢
          split at hv <;> dsimp at hv <;> omega
        simp [ha, hne]
  · refine ⟨⟨r.val - 1, by omega⟩, ?_, ?_⟩
    · apply Fin.ext
      rw [succAbove_val_of_ge (by dsimp; omega)]
      dsimp; omega
    · funext a b
      dsimp [submatCol0, setRow]
      by_cases ha : a = ⟨r.val - 1, by omega⟩
      · subst ha
        have heq : succAbove i ⟨r.val - 1, by omega⟩ = r := by
          apply Fin.ext; rw [succAbove_val_of_ge (by dsimp; omega)]; dsimp; omega
        simp [heq]
      · have hne : succAbove i a ≠ r := by
          intro hEq
          apply ha
          apply Fin.ext
          have hv := congrArg Fin.val hEq
          dsimp [succAbove] at hv ⊢
          split at hv <;> dsimp at hv <;> omega
        simp [ha, hne]

theorem det_setRow_add {n : Nat} (M : Mat n) (r : Fin n) (u v : Fin n → Q) :
    det (setRow M r (fun j => u j + v j)) = det (setRow M r u) + det (setRow M r v) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    simp only [det_succ, ← sumFin_add]
    apply sumFin_congr
    intro i
    by_cases hir : i = r
    · subst hir
      simp only [setRow, ↓reduceIte, submatCol0_setRow_eq]
      rat_ring
    · rcases submatCol0_setRow_ne M hir (fun j => u j + v j) with ⟨r', hr', hsubUV⟩
      rcases submatCol0_setRow_ne M hir u with ⟨r'u, hr'u, hsubU⟩
      rcases submatCol0_setRow_ne M hir v with ⟨r'v, hr'v, hsubV⟩
      have hru : r'u = r' := succAbove_injective i (hr'u.trans hr'.symm)
      have hrv : r'v = r' := succAbove_injective i (hr'v.trans hr'.symm)
      rw [hru] at hsubU
      rw [hrv] at hsubV
      simp only [setRow, hir, ↓reduceIte]
      rw [hsubUV, hsubU, hsubV, ih (submatCol0 M i) r' (fun c => u c.succ) (fun c => v c.succ)]
      rat_ring

theorem det_setRow_smul {n : Nat} (M : Mat n) (r : Fin n) (c : Q) (u : Fin n → Q) :
    det (setRow M r (fun j => c * u j)) = c * det (setRow M r u) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    simp only [det_succ, ← sumFin_mul_left]
    apply sumFin_congr
    intro i
    by_cases hir : i = r
    · subst hir
      simp only [setRow, ↓reduceIte, submatCol0_setRow_eq]
      rat_ring
    · rcases submatCol0_setRow_ne M hir (fun j => c * u j) with ⟨r', hr', hsubC⟩
      rcases submatCol0_setRow_ne M hir u with ⟨r'u, hr'u, hsubU⟩
      have hru : r'u = r' := succAbove_injective i (hr'u.trans hr'.symm)
      rw [hru] at hsubU
      simp only [setRow, hir, ↓reduceIte]
      rw [hsubC, hsubU, ih (submatCol0 M i) r' (fun j => u j.succ)]
      rat_ring

theorem det_row_zero {n : Nat} (M : Mat n) (r : Fin n) (hz : ∀ j, M r j = 0) :
    det M = 0 := by
  have hM : M = setRow M r (fun j => 0 * M r j) := by
    funext i j
    dsimp [setRow]
    by_cases h : i = r
    · subst h; simp [hz j, Q.zero_mul]
    · simp [h]
  rw [hM, det_setRow_smul, Q.zero_mul]

theorem det_mat1 (M : Mat 1) : det M = M 0 0 := by
  rw [det_succ, sumFin_succ, sumFin_zero, det_zero]
  change negOnePow 0 * M 0 0 * 1 + 0 = M 0 0
  rw [negOnePow_zero]
  rat_ring

theorem det_mat2 (M : Mat 2) : det M = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
  rw [det_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
  rw [det_mat1, det_mat1]
  have h0 : submatCol0 M 0 0 0 = M 1 1 := rfl
  have h1 : submatCol0 M 1 0 0 = M 0 1 := rfl
  change negOnePow 0 * M 0 0 * submatCol0 M 0 0 0 +
    negOnePow 1 * M 1 0 * submatCol0 M 1 0 0 = M 0 0 * M 1 1 - M 1 0 * M 0 1
  rw [h0, h1, negOnePow_succ, negOnePow_zero]
  rat_ring

theorem det_eq_zero_of_adj_rows_eq {n : Nat} (M : Mat (n + 2)) (k : Fin (n + 1))
    (hEq : ∀ j, M k.castSucc j = M k.succ j) : det M = 0 := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    rw [det_mat2]
    have h0 : M 0 0 = M 1 0 := hEq 0
    have h1 : M 0 1 = M 1 1 := hEq 1
    rw [h0, h1, Q.mul_comm (M 1 0) (M 1 1), Q.sub_self]
  | succ m ih =>
    by_cases hk0 : k.val = 0
    · have hk : k = 0 := Fin.ext hk0
      subst hk
      rw [det_succ, sumFin_succ, sumFin_succ]
      have hsubEq : submatCol0 M 0 = submatCol0 M 1 := by
        funext r c
        dsimp [submatCol0]
        refine Fin.cases ?_ ?_ r
        · rw [succAbove_zero_eq_succ, succAbove_one_zero]
          exact (hEq c.succ).symm
        · intro r'
          rw [succAbove_zero_eq_succ, succAbove_one_succ]
      have htail : sumFin (m + 1)
          (fun i => negOnePow i.succ.succ.val * M i.succ.succ 0 * det (submatCol0 M i.succ.succ)) = 0 := by
        rw [sumFin_congr (fun i => by
          have hz : det (submatCol0 M i.succ.succ) = 0 := by
            apply ih (submatCol0 M i.succ.succ) 0
            intro j
            dsimp [submatCol0]
            have ha0 : succAbove i.succ.succ (0 : Fin (m + 2)) = (0 : Fin (m + 3)) := by
              apply Fin.ext; exact succAbove_val_of_lt (by dsimp [Fin.succ]; omega)
            have ha1 : succAbove i.succ.succ (1 : Fin (m + 2)) = (1 : Fin (m + 3)) := by
              apply Fin.ext; exact succAbove_val_of_lt (by dsimp [Fin.succ]; omega)
            change M (succAbove i.succ.succ 0) j.succ = M (succAbove i.succ.succ 1) j.succ
            rw [ha0, ha1]
            exact hEq j.succ
          rw [hz, Q.mul_zero])]
        exact sumFin_zero_fn (m + 1)
      have h0eq : M 0 0 = M 1 0 := hEq 0
      rw [htail, Q.add_zero]
      change negOnePow 0 * M 0 0 * det (submatCol0 M 0) +
        negOnePow 1 * M 1 0 * det (submatCol0 M 1) = 0
      rw [hsubEq, h0eq, negOnePow_succ, negOnePow_zero]
      rat_ring
    · rw [det_succ]
      have hterm : ∀ i : Fin (m + 3),
          i ≠ k.castSucc → i ≠ k.succ → det (submatCol0 M i) = 0 := by
        intro i hi1 hi2
        by_cases hlt : i.val < k.val
        · apply ih (submatCol0 M i) ⟨k.val - 1, by omega⟩
          intro j
          dsimp [submatCol0]
          have ha1 : succAbove i (⟨k.val - 1, by omega⟩ : Fin (m + 2)) = k.castSucc := by
            apply Fin.ext; rw [succAbove_val_of_ge (by dsimp; omega)]; dsimp; omega
          have ha2 : succAbove i (⟨k.val - 1 + 1, by omega⟩ : Fin (m + 2)) = k.succ := by
            apply Fin.ext; rw [succAbove_val_of_ge (by dsimp; omega)]; dsimp; omega
          rw [ha1, ha2]
          exact hEq j.succ
        · have hgt : k.val + 1 < i.val := by
            have h1 : i.val ≠ k.val := fun h => hi1 (Fin.ext h)
            have h2 : i.val ≠ k.val + 1 := fun h => hi2 (Fin.ext h)
            omega
          apply ih (submatCol0 M i) ⟨k.val, by omega⟩
          intro j
          dsimp [submatCol0]
          have ha1 : succAbove i k = k.castSucc := by
            apply Fin.ext; rw [succAbove_val_of_lt (by omega)]; rfl
          have ha2 : succAbove i (⟨k.val + 1, by omega⟩ : Fin (m + 2)) = k.succ := by
            apply Fin.ext; rw [succAbove_val_of_lt (by dsimp; omega)]; rfl
          rw [ha1, ha2]
          exact hEq j.succ
      have hsubPair : submatCol0 M k.castSucc = submatCol0 M k.succ := by
        funext r c
        dsimp [submatCol0]
        by_cases hr : r.val < k.val
        · have h1 : succAbove k.castSucc r = r.castSucc := by
            apply Fin.ext; exact succAbove_val_of_lt hr
          have h2 : succAbove k.succ r = r.castSucc := by
            apply Fin.ext; exact succAbove_val_of_lt (by dsimp [Fin.succ]; omega)
          rw [h1, h2]
        · by_cases hreq : r.val = k.val
          · have h1 : succAbove k.castSucc r = k.succ := by
              apply Fin.ext; rw [succAbove_val_of_ge hr]; dsimp [Fin.succ]; omega
            have h2 : succAbove k.succ r = k.castSucc := by
              apply Fin.ext; rw [succAbove_val_of_lt (by dsimp [Fin.succ]; omega)]; dsimp; omega
            rw [h1, h2]
            exact (hEq c.succ).symm
          · have h1 : succAbove k.castSucc r = r.succ := by
              apply Fin.ext; exact succAbove_val_of_ge hr
            have h2 : succAbove k.succ r = r.succ := by
              apply Fin.ext; exact succAbove_val_of_ge (by dsimp [Fin.succ]; omega)
            rw [h1, h2]
      let f := fun i : Fin (m + 3) => negOnePow i.val * M i 0 * det (submatCol0 M i)
      have htwo : ∀ i : Fin (m + 3), f i =
          (if i = k.castSucc then f k.castSucc else 0) + (if i = k.succ then f k.succ else 0) := by
        intro i
        have hnePair : k.castSucc ≠ k.succ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        by_cases h1 : i = k.castSucc
        · subst h1; simp [hnePair, Q.add_zero]
        · by_cases h2 : i = k.succ
          · subst h2; simp [hnePair.symm, Q.zero_add]
          · simp [h1, h2, f, hterm i h1 h2, Q.mul_zero, Q.add_zero]
      rw [sumFin_congr htwo, sumFin_add, sumFin_single, sumFin_single]
      dsimp [f]
      rw [hsubPair, hEq 0]
      change negOnePow k.val * M k.succ 0 * det (submatCol0 M k.succ) +
        negOnePow (k.val + 1) * M k.succ 0 * det (submatCol0 M k.succ) = 0
      rw [negOnePow_succ]
      rat_ring

def swapRows {n : Nat} (r1 r2 : Fin n) (M : Mat n) : Mat n :=
  fun i j => if i = r1 then M r2 j else if i = r2 then M r1 j else M i j

theorem swapRows_self {n : Nat} (r : Fin n) (M : Mat n) : swapRows r r M = M := by
  funext i j
  dsimp [swapRows]
  by_cases h : i = r <;> simp [h]

theorem swapRows_comm {n : Nat} (r1 r2 : Fin n) (M : Mat n) :
    swapRows r1 r2 M = swapRows r2 r1 M := by
  funext i j
  dsimp [swapRows]
  by_cases h1 : i = r1
  · subst h1
    by_cases h2 : i = r2
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = r2
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem det_swap_adj {n : Nat} (M : Mat (n + 2)) (k : Fin (n + 1)) :
    det (swapRows k.castSucc k.succ M) = -det M := by
  let u := fun j => M k.castSucc j
  let v := fun j => M k.succ j
  let uv := fun j => u j + v j
  have hne : k.castSucc ≠ k.succ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hzero : det (setRow (setRow M k.castSucc uv) k.succ uv) = 0 := by
    apply det_eq_zero_of_adj_rows_eq _ k
    intro j
    dsimp [setRow]
    rw [if_neg hne, if_pos rfl, if_pos rfl]
  have h1 : det (setRow (setRow M k.castSucc uv) k.succ uv) =
      det (setRow (setRow M k.castSucc uv) k.succ u) +
        det (setRow (setRow M k.castSucc uv) k.succ v) :=
    det_setRow_add _ k.succ u v
  have hsetComm : ∀ (a b : Fin (n + 2) → Q),
      setRow (setRow M k.castSucc a) k.succ b = setRow (setRow M k.succ b) k.castSucc a := by
    intro a b; funext i j; dsimp [setRow]
    by_cases h1 : i = k.succ
    · subst h1; rw [if_pos rfl, if_neg hne.symm, if_pos rfl]
    · by_cases h2 : i = k.castSucc
      · subst h2; rw [if_neg h1, if_pos rfl, if_pos rfl]
      · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
  have h2 : det (setRow (setRow M k.castSucc uv) k.succ u) =
      det (setRow (setRow M k.succ u) k.castSucc u) +
        det (setRow (setRow M k.succ u) k.castSucc v) := by
    rw [hsetComm uv u]
    exact det_setRow_add _ k.castSucc u v
  have h3 : det (setRow (setRow M k.castSucc uv) k.succ v) =
      det (setRow (setRow M k.succ v) k.castSucc u) +
        det (setRow (setRow M k.succ v) k.castSucc v) := by
    rw [hsetComm uv v]
    exact det_setRow_add _ k.castSucc u v
  have huu : det (setRow (setRow M k.succ u) k.castSucc u) = 0 := by
    apply det_eq_zero_of_adj_rows_eq _ k; intro j; dsimp [setRow]
    rw [if_pos rfl, if_neg hne.symm, if_pos rfl]
  have hvv : det (setRow (setRow M k.succ v) k.castSucc v) = 0 := by
    apply det_eq_zero_of_adj_rows_eq _ k; intro j; dsimp [setRow]
    rw [if_pos rfl, if_neg hne.symm, if_pos rfl]
  have hvu : setRow (setRow M k.succ u) k.castSucc v = swapRows k.castSucc k.succ M := by
    funext i j; dsimp [setRow, swapRows, u, v]
  have huv : setRow (setRow M k.succ v) k.castSucc u = M := by
    funext i j; dsimp [setRow, u, v]
    by_cases h1 : i = k.castSucc
    · subst h1; simp
    · by_cases h2 : i = k.succ
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [h2, h3, huu, hvv, hvu, huv, Q.zero_add, Q.add_zero] at h1
  rw [hzero] at h1
  have hsub : det (swapRows k.castSucc k.succ M) - (-det M) = 0 := by
    calc det (swapRows k.castSucc k.succ M) - (-det M)
      _ = det (swapRows k.castSucc k.succ M) + det M := by rat_ring
      _ = 0 := h1.symm
  exact Q.eq_of_sub_eq_zero hsub

private theorem det_swap_lt {n : Nat} :
    ∀ (d : Nat) (M : Mat n) (r1 r2 : Fin n),
      r1.val + d + 1 = r2.val → det (swapRows r1 r2 M) = -det M := by
  intro d
  induction d with
  | zero =>
    intro M r1 r2 h
    match n with
    | 0 => exact Fin.elim0 r1
    | 1 => exact False.elim (by omega)
    | m + 2 =>
      let k : Fin (m + 1) := ⟨r1.val, by omega⟩
      have hr1 : r1 = k.castSucc := Fin.ext rfl
      have hr2 : r2 = k.succ := Fin.ext (by dsimp [k]; omega)
      rw [hr1, hr2]
      exact det_swap_adj M k
  | succ d ih =>
    intro M r1 r2 h
    match n with
    | 0 => exact Fin.elim0 r1
    | 1 => exact False.elim (by omega)
    | m + 2 =>
      let rm : Fin (m + 2) := ⟨r1.val + 1, by omega⟩
      have hdecomp : swapRows r1 r2 M =
          swapRows r1 rm (swapRows rm r2 (swapRows r1 rm M)) := by
        funext i j
        dsimp [swapRows]
        have h1m : r1 ≠ rm := by intro hEq; have := congrArg Fin.val hEq; dsimp [rm] at this; omega
        have h12 : r1 ≠ r2 := by intro hEq; have := congrArg Fin.val hEq; omega
        have hm2 : rm ≠ r2 := by intro hEq; have := congrArg Fin.val hEq; dsimp [rm] at this; omega
        by_cases hi1 : i = r1
        · subst hi1
          simp [h12.symm, hm2.symm]
        · by_cases him : i = rm
          · subst him
            simp [hi1, h1m, h12, hm2]
          · by_cases hi2 : i = r2
            · subst hi2
              simp [hi1, him, h1m.symm]
            · simp [hi1, him, hi2]
      let k : Fin (m + 1) := ⟨r1.val, by omega⟩
      have hr1k : r1 = k.castSucc := Fin.ext rfl
      have hrmk : rm = k.succ := Fin.ext rfl
      rw [hdecomp, hr1k, hrmk, det_swap_adj, ← hr1k, ← hrmk]
      rw [ih (swapRows r1 rm M) rm r2 (by dsimp [rm]; omega)]
      rw [hr1k, hrmk, det_swap_adj]
      rat_ring

theorem det_swap_rows {n : Nat} (M : Mat n) {r1 r2 : Fin n} (hne : r1 ≠ r2) :
    det (swapRows r1 r2 M) = -det M := by
  have hval : r1.val < r2.val ∨ r2.val < r1.val := by
    have hv : r1.val ≠ r2.val := fun h => hne (Fin.ext h)
    omega
  rcases hval with hlt | hgt
  · exact det_swap_lt (r2.val - r1.val - 1) M r1 r2 (by omega)
  · rw [swapRows_comm]
    exact det_swap_lt (r1.val - r2.val - 1) M r2 r1 (by omega)

theorem det_eq_zero_of_rows_eq {n : Nat} (M : Mat n) {r1 r2 : Fin n} (hne : r1 ≠ r2)
    (hEq : ∀ j, M r1 j = M r2 j) : det M = 0 := by
  have hsw : swapRows r1 r2 M = M := by
    funext i j
    dsimp [swapRows]
    by_cases h1 : i = r1
    · subst h1; simp [hEq j]
    · by_cases h2 : i = r2
      · subst h2; simp [h1, hEq j]
      · simp [h1, h2]
  have hneg := det_swap_rows M hne
  rw [hsw] at hneg
  have h2 : 2 * det M = 0 := by
    calc 2 * det M = det M + det M := Q.two_mul _
      _ = det M + -det M := by rw [← hneg]
      _ = 0 := Q.add_neg_cancel _
  exact (Q.mul_eq_zero.mp h2).resolve_left q_two_ne_zero

def smulRow {n : Nat} (r : Fin n) (c : Q) (M : Mat n) : Mat n :=
  setRow M r (fun j => c * M r j)

def addMulRow {n : Nat} (src dst : Fin n) (c : Q) (M : Mat n) : Mat n :=
  setRow M dst (fun j => M dst j + c * M src j)

theorem det_smulRow {n : Nat} (r : Fin n) (c : Q) (M : Mat n) :
    det (smulRow r c M) = c * det M := by
  have hset : setRow M r (fun j => M r j) = M := by
    funext i j; dsimp [setRow]; split <;> rename_i h
    · subst h; rfl
    · rfl
  unfold smulRow
  rw [det_setRow_smul, hset]

theorem det_addMulRow {n : Nat} {src dst : Fin n} (hne : src ≠ dst) (c : Q) (M : Mat n) :
    det (addMulRow src dst c M) = det M := by
  unfold addMulRow
  rw [det_setRow_add, det_setRow_smul]
  have hset : setRow M dst (fun j => M dst j) = M := by
    funext i j; dsimp [setRow]; split <;> rename_i h
    · subst h; rfl
    · rfl
  have hdup : det (setRow M dst (fun j => M src j)) = 0 := by
    apply det_eq_zero_of_rows_eq _ hne
    intro j
    simp [setRow, hne]
  rw [hset, hdup, Q.mul_zero, Q.add_zero]

theorem det_col0_e0 {n : Nat} (M : Mat (n + 1)) (h0 : M 0 0 = 1)
    (hrest : ∀ i : Fin n, M i.succ 0 = 0) :
    det M = det (fun r c : Fin n => M r.succ c.succ) := by
  rw [det_succ, sumFin_succ]
  have htail : sumFin n (fun i => negOnePow i.succ.val * M i.succ 0 * det (submatCol0 M i.succ)) = 0 := by
    rw [sumFin_congr (fun i => by rw [hrest i, Q.mul_zero, Q.zero_mul])]
    exact sumFin_zero_fn n
  have hsub : submatCol0 M 0 = fun r c : Fin n => M r.succ c.succ := by
    funext r c
    dsimp [submatCol0]
    rw [succAbove_zero_eq_succ]
  rw [htail, Q.add_zero, h0, hsub]
  change negOnePow 0 * 1 * det (fun r c => M r.succ c.succ) = det (fun r c => M r.succ c.succ)
  rw [negOnePow_zero, Q.one_mul, Q.one_mul]

theorem det_matId (n : Nat) : det (matId n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [det_col0_e0 (matId (n + 1)) (by simp [matId]) (fun i => by simp [matId, Fin.succ_ne_zero])]
    have heq : (fun r c : Fin n => matId (n + 1) r.succ c.succ) = matId n := by
      funext r c
      dsimp [matId]
      by_cases h : r = c
      · subst h; simp
      · have hs : r.succ ≠ c.succ := fun hs => h (Fin.succ_inj.mp hs)
        simp [h, hs]
    rw [heq, ih]

theorem det_matSmul {n : Nat} (c : Q) (M : Mat n) :
    det (matSmul c M) = qPow c n * det M := by
  induction n with
  | zero => simp [det_zero, qPow, Q.one_mul]
  | succ n ih =>
    rw [det_succ, det_succ]
    simp only [qPow]
    have hcongr : (fun i : Fin (n + 1) =>
        negOnePow i.val * matSmul c M i 0 * det (submatCol0 (matSmul c M) i)) =
        (fun i : Fin (n + 1) =>
        (c * qPow c n) * (negOnePow i.val * M i 0 * det (submatCol0 M i))) := by
      funext i
      have hsub : submatCol0 (matSmul c M) i = matSmul c (submatCol0 M i) := rfl
      rw [hsub, ih]
      dsimp [matSmul]
      rat_ring
    rw [hcongr, sumFin_mul_left]

/-! ### Row-reduction proof of `det_mul : det (matMul A B) = det A * det B` -/

private theorem matMul_swapRows {n : Nat} (r1 r2 : Fin n) (A B : Mat n) :
    matMul (swapRows r1 r2 A) B = swapRows r1 r2 (matMul A B) := by
  funext i j
  dsimp [matMul, swapRows]
  by_cases h1 : i = r1
  · subst h1; simp
  · by_cases h2 : i = r2
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem matMul_smulRow {n : Nat} (r : Fin n) (c : Q) (A B : Mat n) :
    matMul (smulRow r c A) B = smulRow r c (matMul A B) := by
  funext i j
  dsimp [matMul, smulRow, setRow]
  by_cases h : i = r
  · subst h
    simp only [↓reduceIte]
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun k => Q.mul_assoc c (A i k) (B k j))
  · simp [h]

private theorem matMul_addMulRow {n : Nat} (src dst : Fin n) (c : Q) (A B : Mat n) :
    matMul (addMulRow src dst c A) B = addMulRow src dst c (matMul A B) := by
  funext i j
  dsimp [matMul, addMulRow, setRow]
  by_cases h : i = dst
  · subst h
    simp only [↓reduceIte]
    calc sumFin n (fun k => (A i k + c * A src k) * B k j)
      _ = sumFin n (fun k => A i k * B k j + c * (A src k * B k j)) := by
        exact sumFin_congr (fun k => by rat_ring)
      _ = sumFin n (fun k => A i k * B k j) + c * sumFin n (fun k => A src k * B k j) := by
        rw [sumFin_add, sumFin_mul_left]
  · simp [h]

private def findPivotAux {n : Nat} (A : Mat n) (col : Fin n) :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    let idx : Fin n := ⟨n - (k + 1), by omega⟩
    if A idx col ≠ 0 then some idx else findPivotAux A col k (by omega)

private theorem findPivotAux_spec {n : Nat} (A : Mat n) (col : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      (∀ p, findPivotAux A col k hk = some p → n - k ≤ p.val ∧ A p col ≠ 0) ∧
      (findPivotAux A col k hk = none → ∀ i : Fin n, n - k ≤ i.val → A i col = 0) := by
  intro k
  induction k with
  | zero =>
    intro hk
    constructor
    · intro p hp; cases hp
    · intro _ i hi; exact False.elim (by omega)
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := by omega
    rcases ih hk' with ⟨hsome, hnone⟩
    dsimp [findPivotAux]
    split
    · rename_i hne
      constructor
      · intro p hp
        cases hp
        exact ⟨Nat.le_refl _, hne⟩
      · intro hno; cases hno
    · rename_i heq
      have h0 : A ⟨n - (k + 1), by omega⟩ col = 0 := by
        by_cases hz : A ⟨n - (k + 1), by omega⟩ col = 0
        · exact hz
        · exact (heq hz).elim
      constructor
      · intro p hp
        rcases hsome p hp with ⟨hge, hpne⟩
        exact ⟨by omega, hpne⟩
      · intro hno i hi
        by_cases hiEq : i.val = n - (k + 1)
        · have : i = ⟨n - (k + 1), by omega⟩ := Fin.ext hiEq
          rw [this]; exact h0
        · exact hnone hno i (by omega)

private def elimColLoop {n : Nat} (pivRow col : Fin n) :
    (k : Nat) → k ≤ n → Mat n → Mat n
  | 0, _, A => A
  | k + 1, hk, A =>
    let i : Fin n := ⟨k, by omega⟩
    let A' := if i = pivRow then A else addMulRow pivRow i (-(A i col)) A
    elimColLoop pivRow col k (by omega) A'

private theorem elimColLoop_det_mul {n : Nat} (pivRow col : Fin n) (B : Mat n) :
    ∀ (k : Nat) (hk : k ≤ n) (A : Mat n),
      det (elimColLoop pivRow col k hk A) = det A ∧
      det (matMul (elimColLoop pivRow col k hk A) B) = det (matMul A B) := by
  intro k
  induction k with
  | zero => intro _ A; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk A
    dsimp [elimColLoop]
    split
    · exact ih (by omega) A
    · rename_i hne
      rcases ih (by omega) (addMulRow pivRow ⟨k, by omega⟩ (-(A ⟨k, by omega⟩ col)) A) with ⟨h1, h2⟩
      rw [h1, h2, det_addMulRow (Ne.symm hne), matMul_addMulRow, det_addMulRow (Ne.symm hne)]
      exact ⟨rfl, rfl⟩

private theorem elimColLoop_entries {n : Nat} (pivRow col : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n) (A : Mat n),
      A pivRow col = 1 →
      (∀ j : Fin n, j.val < col.val → A pivRow j = 0) →
      (∀ i j : Fin n, j.val < col.val → elimColLoop pivRow col k hk A i j = A i j) ∧
      (elimColLoop pivRow col k hk A pivRow col = 1) ∧
      (∀ i : Fin n, i.val < k → i ≠ pivRow → elimColLoop pivRow col k hk A i col = 0) ∧
      (∀ i : Fin n, k ≤ i.val → elimColLoop pivRow col k hk A i col = A i col) := by
  intro k
  induction k with
  | zero =>
    intro hk A hp1 _
    exact ⟨fun _ _ _ => rfl, hp1, fun i hi _ => False.elim (by omega), fun _ _ => rfl⟩
  | succ k ih =>
    intro hk A hp1 hpzero
    dsimp [elimColLoop]
    let ik : Fin n := ⟨k, by omega⟩
    let A' := if ik = pivRow then A else addMulRow pivRow ik (-(A ik col)) A
    have hA'prev : ∀ i j : Fin n, j.val < col.val → A' i j = A i j := by
      intro i j hj
      dsimp [A']
      split
      · rfl
      · dsimp [addMulRow, setRow]
        split
        · rename_i hiEq
          subst hiEq
          rw [hpzero j hj, Q.mul_zero, Q.add_zero]
        · rfl
    have hA'p1 : A' pivRow col = 1 := by
      dsimp [A']
      split
      · exact hp1
      · rename_i hne
        dsimp [addMulRow, setRow]
        rw [if_neg (Ne.symm hne)]
        exact hp1
    have hA'pzero : ∀ j : Fin n, j.val < col.val → A' pivRow j = 0 := by
      intro j hj
      rw [hA'prev pivRow j hj]
      exact hpzero j hj
    rcases ih (by omega) A' hA'p1 hA'pzero with ⟨hprev, h1, hlt, hge⟩
    refine ⟨?_, h1, ?_, ?_⟩
    · intro i j hj
      rw [hprev i j hj, hA'prev i j hj]
    · intro i hi hine
      by_cases hik : i.val < k
      · exact hlt i hik hine
      · have hiEq : i = ik := Fin.ext (by dsimp [ik]; omega)
        subst hiEq
        rw [hge ik (by dsimp [ik]; omega)]
        dsimp [A']
        rw [if_neg hine]
        dsimp [addMulRow, setRow]
        rw [if_pos rfl, hp1]
        rat_ring
    · intro i hi
      rw [hge i (by omega)]
      dsimp [A']
      split
      · rfl
      · dsimp [addMulRow, setRow]
        have hne : i ≠ ik := by intro hEq; have := congrArg Fin.val hEq; dsimp [ik] at this; omega
        rw [if_neg hne]

private theorem det_mul_rref_step {n : Nat} (B : Mat n) :
    ∀ (rem : Nat) (_hrem : rem ≤ n) (r : Nat) (A : Mat n),
      r ≤ n - rem →
      (∀ i j : Fin n, r ≤ i.val → j.val < n - rem → A i j = 0) →
      (∀ i j : Fin n, r = n - rem → j.val < n - rem → A i j = if i = j then 1 else 0) →
      det (matMul A B) = det A * det B := by
  intro rem
  induction rem with
  | zero =>
    intro _ r A hrc hzero hdiag
    have hc : n - 0 = n := Nat.sub_zero n
    rw [hc] at hrc hzero hdiag
    by_cases hfull : r = n
    · have hId : A = matId n := by
        funext i j
        exact hdiag i j hfull j.isLt
      rw [hId, matMul_id_left, det_matId, Q.one_mul]
    · have hrlt : r < n := by omega
      let rFin : Fin n := ⟨r, hrlt⟩
      have hrowA : ∀ j : Fin n, A rFin j = 0 := fun j => hzero rFin j (Nat.le_refl r) j.isLt
      have hrowAB : ∀ j : Fin n, matMul A B rFin j = 0 := by
        intro j
        dsimp [matMul]
        rw [sumFin_congr (fun k => by rw [hrowA k, Q.zero_mul])]
        exact sumFin_zero_fn n
      rw [det_row_zero A rFin hrowA, det_row_zero (matMul A B) rFin hrowAB, Q.zero_mul]
  | succ rem ih =>
    intro hrem r A hrc hzero hdiag
    let c := n - (rem + 1)
    have hclt : c < n := by omega
    let col : Fin n := ⟨c, hclt⟩
    have hnr : n - r ≤ n := Nat.sub_le n r
    rcases findPivotAux_spec A col (n - r) hnr with ⟨hsome, hnone⟩
    match hp : findPivotAux A col (n - r) hnr with
    | none =>
      have hcolZero : ∀ i : Fin n, r ≤ i.val → A i col = 0 := by
        intro i hi
        exact hnone hp i (by omega)
      apply ih (by omega) r A (by omega)
      · intro i j hi hj
        by_cases hjlt : j.val < c
        · exact hzero i j hi hjlt
        · have hjEq : j = col := Fin.ext (by dsimp [col]; omega)
          rw [hjEq]
          exact hcolZero i hi
      · intro _ _ heq _; exact False.elim (by omega)
    | some p =>
      rcases hsome p hp with ⟨hpge, hpne⟩
      have hpge' : r ≤ p.val := by omega
      have hrlt : r < n := by omega
      let rFin : Fin n := ⟨r, hrlt⟩
      let A1 := swapRows rFin p A
      have hA1_piv : A1 rFin col = A p col := by
        dsimp [A1, swapRows]; rw [if_pos rfl]
      have hA1_piv_ne : A1 rFin col ≠ 0 := by rw [hA1_piv]; exact hpne
      have hA1_prev : ∀ j : Fin n, j.val < c → A1 rFin j = 0 := by
        intro j hj
        dsimp [A1, swapRows]
        rw [if_pos rfl]
        exact hzero p j hpge' hj
      let invPiv := (A1 rFin col)⁻¹
      let A2 := smulRow rFin invPiv A1
      have hA2_piv : A2 rFin col = 1 := by
        dsimp [A2, smulRow, setRow, invPiv]
        rw [if_pos rfl, Q.inv_mul_cancel _ hA1_piv_ne]
      have hA2_prev : ∀ j : Fin n, j.val < c → A2 rFin j = 0 := by
        intro j hj
        dsimp [A2, smulRow, setRow]
        rw [if_pos rfl, hA1_prev j hj, Q.mul_zero]
      rcases elimColLoop_det_mul rFin col B n (Nat.le_refl n) A2 with ⟨hdet3A, hdet3AB⟩
      rcases elimColLoop_entries rFin col n (Nat.le_refl n) A2 hA2_piv hA2_prev with
        ⟨hA3_prev, hA3_p1, hA3_col0, _⟩
      have hA3_inv1 : ∀ i j : Fin n, r + 1 ≤ i.val → j.val < n - rem →
          elimColLoop rFin col n (Nat.le_refl n) A2 i j = 0 := by
        intro i j hi hj
        by_cases hjlt : j.val < c
        · rw [hA3_prev i j hjlt]
          dsimp [A2, smulRow, setRow]
          have hne_ir : i ≠ rFin := by intro hEq; have := congrArg Fin.val hEq; dsimp [rFin] at this; omega
          rw [if_neg hne_ir]
          dsimp [A1, swapRows]
          rw [if_neg hne_ir]
          by_cases hip : i = p
          · subst hip
            rw [if_pos rfl]
            exact hzero rFin j (Nat.le_refl r) hjlt
          · rw [if_neg hip]
            exact hzero i j (by omega) hjlt
        · have hjEq : j = col := Fin.ext (by dsimp [col]; omega)
          rw [hjEq]
          have hne_ir : i ≠ rFin := by intro hEq; have := congrArg Fin.val hEq; dsimp [rFin] at this; omega
          exact hA3_col0 i i.isLt hne_ir
      have hA3_inv2 : ∀ i j : Fin n, r + 1 = n - rem → j.val < n - rem →
          elimColLoop rFin col n (Nat.le_refl n) A2 i j = if i = j then 1 else 0 := by
        intro i j heq hj
        have hrcEq : r = c := by omega
        by_cases hjlt : j.val < c
        · rw [hA3_prev i j hjlt]
          dsimp [A2, smulRow, setRow]
          by_cases hir : i = rFin
          · subst hir
            rw [if_pos rfl, hA1_prev j hjlt, Q.mul_zero]
            have hne : rFin ≠ j := by intro hEq; have := congrArg Fin.val hEq; dsimp [rFin] at this; omega
            rw [if_neg hne]
          · rw [if_neg hir]
            dsimp [A1, swapRows]
            rw [if_neg hir]
            by_cases hip : i = p
            · subst hip
              have h1 : A rFin j = 0 := hzero rFin j (Nat.le_refl r) hjlt
              have h2 : i ≠ j := by intro hEq; have := congrArg Fin.val hEq; omega
              rw [if_pos rfl, h1, if_neg h2]
            · rw [if_neg hip]
              exact hdiag i j hrcEq hjlt
        · have hjEq : j = col := Fin.ext (by dsimp [col]; omega)
          rw [hjEq]
          have hcolEq : col = rFin := Fin.ext (by dsimp [col, rFin]; omega)
          by_cases hir : i = rFin
          · subst hir
            rw [hA3_p1, hcolEq, if_pos rfl]
          · rw [hA3_col0 i i.isLt hir, hcolEq, if_neg hir]
      have hrec : det (matMul (elimColLoop rFin col n (Nat.le_refl n) A2) B) =
          det (elimColLoop rFin col n (Nat.le_refl n) A2) * det B :=
        ih (by omega) (r + 1) (elimColLoop rFin col n (Nat.le_refl n) A2) (by omega) hA3_inv1 hA3_inv2
      rw [hdet3AB, hdet3A] at hrec
      have hstep2 : det (matMul A1 B) = det A1 * det B := by
        have hinv_ne : invPiv ≠ 0 := q_inv_ne_zero hA1_piv_ne
        have h2 : invPiv * det (matMul A1 B) = invPiv * (det A1 * det B) := by
          calc invPiv * det (matMul A1 B)
            _ = det (smulRow rFin invPiv (matMul A1 B)) := (det_smulRow rFin invPiv _).symm
            _ = det (matMul A2 B) := by rw [← matMul_smulRow]
            _ = det A2 * det B := hrec
            _ = (invPiv * det A1) * det B := by rw [det_smulRow]
            _ = invPiv * (det A1 * det B) := Q.mul_assoc _ _ _
        exact q_mul_left_cancel hinv_ne h2
      by_cases hrp : rFin = p
      · have hA1eq : A1 = A := by dsimp [A1]; rw [hrp, swapRows_self]
        rw [hA1eq] at hstep2
        exact hstep2
      · have h1 : -det (matMul A B) = -(det A * det B) := by
          calc -det (matMul A B)
            _ = det (swapRows rFin p (matMul A B)) := (det_swap_rows _ hrp).symm
            _ = det (matMul A1 B) := by rw [← matMul_swapRows]
            _ = det A1 * det B := hstep2
            _ = (-det A) * det B := by rw [det_swap_rows A hrp]
            _ = -(det A * det B) := Q.neg_mul _ _
        have h2 := congrArg Neg.neg h1
        rw [Q.neg_neg, Q.neg_neg] at h2
        exact h2

theorem det_mul {n : Nat} (A B : Mat n) : det (matMul A B) = det A * det B :=
  det_mul_rref_step B n (Nat.le_refl n) 0 A (Nat.zero_le _)
    (fun _ _ _ hj => False.elim (by omega)) (fun _ _ _ hj => False.elim (by omega))

/-! ## 4. Squared-Link Tables, Gram Matrix, and Cayley-Menger Identity (`DER-15010`) -/

/-- Symmetric zero-diagonal rational squared-link table on `d + 1` vertices. -/
structure SqTable (d : Nat) where
  s : Fin (d + 1) → Fin (d + 1) → Q
  symm : ∀ i j, s i j = s j i
  diag : ∀ i, s i i = 0

/-- Vertex-0 Gram matrix `G_{ij} = (s_{0i} + s_{0j} - s_{ij}) / 2` (`1 <= i, j <= d`). -/
def gramMat {d : Nat} (T : SqTable d) : Mat d :=
  fun i j => (T.s 0 i.succ + T.s 0 j.succ - T.s i.succ j.succ) / 2

theorem gramMat_symm {d : Nat} (T : SqTable d) (i j : Fin d) :
    gramMat T i j = gramMat T j i := by
  dsimp [gramMat]
  rw [T.symm i.succ j.succ]
  rat_ring

/-- Bordered `(d + 2) x (d + 2)` Cayley-Menger matrix of `T`. -/
def cmMat {d : Nat} (T : SqTable d) : Mat (d + 2) :=
  fun i j =>
    Fin.cases
      (Fin.cases 0 (fun _ => 1) j)
      (fun a => Fin.cases 1 (fun b => T.s a b) j)
      i

private def subRow1Loop {d : Nat} : (k : Nat) → k ≤ d → Mat (d + 2) → Mat (d + 2)
  | 0, _, M => M
  | k + 1, hk, M =>
    let dst : Fin (d + 2) := ⟨k + 2, by omega⟩
    subRow1Loop k (by omega) (addMulRow (1 : Fin (d + 2)) dst (-1) M)

private theorem subRow1Loop_det {d : Nat} :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat (d + 2)),
      det (subRow1Loop k hk M) = det M := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk M
    dsimp [subRow1Loop]
    rw [ih (by omega)]
    apply det_addMulRow
    intro hEq
    have := congrArg Fin.val hEq
    change 1 = k + 2 at this
    omega

private theorem subRow1Loop_entries {d : Nat} :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat (d + 2)) (i j : Fin (d + 2)),
      subRow1Loop k hk M i j =
        if 2 ≤ i.val ∧ i.val < k + 2 then M i j - M 1 j else M i j := by
  intro k
  induction k with
  | zero =>
    intro hk M i j
    dsimp [subRow1Loop]
    rw [if_neg (fun h => Nat.not_lt.mpr h.1 h.2)]
  | succ k ih =>
    intro hk M i j
    dsimp [subRow1Loop]
    rw [ih (by omega)]
    let dst : Fin (d + 2) := ⟨k + 2, by omega⟩
    have h1ne : (1 : Fin (d + 2)) ≠ dst := by
      intro hEq; have := congrArg Fin.val hEq; change 1 = k + 2 at this; omega
    by_cases hi1 : 2 ≤ i.val ∧ i.val < k + 2
    · rw [if_pos hi1, if_pos ⟨hi1.1, by omega⟩]
      have hine : i ≠ dst := by intro hEq; have := congrArg Fin.val hEq; dsimp [dst] at this; omega
      dsimp [addMulRow, setRow]
      rw [if_neg hine, if_neg h1ne]
    · rw [if_neg hi1]
      by_cases hi2 : i.val = k + 2
      · have hiEq : i = dst := Fin.ext hi2
        rw [if_pos ⟨by omega, by omega⟩, hiEq]
        dsimp [addMulRow, setRow, dst]
        rw [if_pos rfl]
        rat_ring
      · rw [if_neg (fun h => hi1 ⟨h.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h.2) hi2⟩)]
        have hine : i ≠ dst := by intro hEq; have := congrArg Fin.val hEq; dsimp [dst] at this; omega
        dsimp [addMulRow, setRow]
        rw [if_neg hine]

private def subRow0ScaledLoop {d : Nat} (T : SqTable d) :
    (k : Nat) → k ≤ d → Mat (d + 1) → Mat (d + 1)
  | 0, _, M => M
  | k + 1, hk, M =>
    let dst : Fin (d + 1) := ⟨k + 1, by omega⟩
    let c := -(T.s 0 ⟨k + 1, by omega⟩)
    subRow0ScaledLoop T k (by omega) (addMulRow (0 : Fin (d + 1)) dst c M)

private theorem subRow0ScaledLoop_det {d : Nat} (T : SqTable d) :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat (d + 1)),
      det (subRow0ScaledLoop T k hk M) = det M := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk M
    dsimp [subRow0ScaledLoop]
    rw [ih (by omega)]
    apply det_addMulRow
    intro hEq
    have := congrArg Fin.val hEq
    change 0 = k + 1 at this
    omega

private theorem subRow0ScaledLoop_entries {d : Nat} (T : SqTable d) :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat (d + 1)) (i j : Fin (d + 1)),
      subRow0ScaledLoop T k hk M i j =
        if 1 ≤ i.val ∧ i.val < k + 1 then M i j - T.s 0 i * M 0 j else M i j := by
  intro k
  induction k with
  | zero =>
    intro hk M i j
    dsimp [subRow0ScaledLoop]
    rw [if_neg (fun h => Nat.not_lt.mpr h.1 h.2)]
  | succ k ih =>
    intro hk M i j
    dsimp [subRow0ScaledLoop]
    rw [ih (by omega)]
    let dst : Fin (d + 1) := ⟨k + 1, by omega⟩
    have h0ne : (0 : Fin (d + 1)) ≠ dst := by
      intro hEq; have := congrArg Fin.val hEq; change 0 = k + 1 at this; omega
    by_cases hi1 : 1 ≤ i.val ∧ i.val < k + 1
    · rw [if_pos hi1, if_pos ⟨hi1.1, by omega⟩]
      have hine : i ≠ dst := by intro hEq; have := congrArg Fin.val hEq; dsimp [dst] at this; omega
      dsimp [addMulRow, setRow]
      rw [if_neg hine]
    · rw [if_neg hi1]
      by_cases hi2 : i.val = k + 1
      · have hiEq : i = dst := Fin.ext hi2
        rw [if_pos ⟨by omega, by omega⟩, hiEq]
        dsimp [addMulRow, setRow, dst]
        rw [if_pos rfl]
        rat_ring
      · rw [if_neg (fun h => hi1 ⟨h.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h.2) hi2⟩)]
        have hine : i ≠ dst := by intro hEq; have := congrArg Fin.val hEq; dsimp [dst] at this; omega
        dsimp [addMulRow, setRow]
        rw [if_neg hine]

/-- General Cayley-Menger / Gram determinant identity for all dimensions `d : Nat`:
`det (cmMat T) = (-1)^{d + 1} * 2^d * det (gramMat T)`. -/
theorem det_cmMat_eq {d : Nat} (T : SqTable d) :
    det (cmMat T) = negOnePow (d + 1) * qPow 2 d * det (gramMat T) := by
  let M1 := subRow1Loop d (Nat.le_refl d) (cmMat T)
  have h1 : det (cmMat T) = det M1 := (subRow1Loop_det d (Nat.le_refl d) (cmMat T)).symm
  have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; change 0 = 1 at this; omega
  let M2 := swapRows (0 : Fin (d + 2)) (1 : Fin (d + 2)) M1
  have h2 : det M1 = -det M2 := by
    have hs := det_swap_rows M1 h01
    have := congrArg Neg.neg hs
    rw [Q.neg_neg] at this
    exact this.symm
  have hM2_00 : M2 0 0 = 1 := by
    change subRow1Loop d (Nat.le_refl d) (cmMat T) 1 0 = 1
    rw [subRow1Loop_entries]
    rw [if_neg (by change ¬ (2 ≤ 1 ∧ 1 < d + 2); omega)]
    rfl
  have hM2_rest : ∀ i : Fin (d + 1), M2 i.succ 0 = 0 := by
    intro i
    dsimp [M2, swapRows, M1]
    have hi0 : i.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero i
    rw [if_neg hi0]
    by_cases hi1 : i.succ = (1 : Fin (d + 2))
    · rw [if_pos hi1, subRow1Loop_entries]
      rw [if_neg (by change ¬ (2 ≤ 0 ∧ 0 < d + 2); omega)]
      rfl
    · rw [if_neg hi1, subRow1Loop_entries]
      have hge2 : 2 ≤ i.succ.val ∧ i.succ.val < d + 2 := by
        have hne1 : i.succ.val ≠ 1 := fun h => hi1 (Fin.ext h)
        have hlt := i.succ.isLt
        dsimp [Fin.succ] at hne1 hlt ⊢
        exact ⟨by omega, hlt⟩
      rw [if_pos hge2]
      change (1 : Q) - 1 = 0
      exact Q.sub_self 1
  let N : Mat (d + 1) := fun r c => M2 r.succ c.succ
  have h3 : det M2 = det N := det_col0_e0 M2 hM2_00 hM2_rest
  let N1 := subRow0ScaledLoop T d (Nat.le_refl d) N
  have h4 : det N = det N1 := (subRow0ScaledLoop_det T d (Nat.le_refl d) N).symm
  have hN_row0 : ∀ c : Fin (d + 1), N 0 c = 1 := by
    intro c
    change subRow1Loop d (Nat.le_refl d) (cmMat T) 0 c.succ = 1
    rw [subRow1Loop_entries]
    rw [if_neg (by change ¬ (2 ≤ 0 ∧ 0 < d + 2); omega)]
    rfl
  have hN_succ_col0 : ∀ r : Fin d, N r.succ 0 = T.s 0 r.succ := by
    intro r
    dsimp [N, M2, swapRows, M1]
    have hne0 : r.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
    have hne1 : r.succ.succ ≠ (1 : Fin (d + 2)) := by
      intro hEq; have := congrArg Fin.val hEq; dsimp [Fin.succ] at this; omega
    rw [if_neg hne0, if_neg hne1, subRow1Loop_entries]
    rw [if_pos ⟨by dsimp [Fin.succ]; omega, r.succ.succ.isLt⟩]
    change T.s r.succ 0 - T.s 0 0 = T.s 0 r.succ
    rw [T.symm r.succ 0, T.diag 0, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  have hN_succ_succ : ∀ r c : Fin d, N r.succ c.succ = T.s r.succ c.succ - T.s 0 c.succ := by
    intro r c
    dsimp [N, M2, swapRows, M1]
    have hne0 : r.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
    have hne1 : r.succ.succ ≠ (1 : Fin (d + 2)) := by
      intro hEq; have := congrArg Fin.val hEq; dsimp [Fin.succ] at this; omega
    rw [if_neg hne0, if_neg hne1, subRow1Loop_entries]
    rw [if_pos ⟨by dsimp [Fin.succ]; omega, r.succ.succ.isLt⟩]
    rfl
  have hN1_00 : N1 0 0 = 1 := by
    dsimp [N1]
    rw [subRow0ScaledLoop_entries]
    rw [if_neg (by change ¬ (1 ≤ 0 ∧ 0 < d + 1); omega)]
    exact hN_row0 0
  have hN1_rest : ∀ r : Fin d, N1 r.succ 0 = 0 := by
    intro r
    dsimp [N1]
    rw [subRow0ScaledLoop_entries]
    rw [if_pos ⟨by dsimp [Fin.succ]; omega, r.succ.isLt⟩]
    rw [hN_succ_col0 r, hN_row0 0, Q.mul_one, Q.sub_self]
  have h5 : det N1 = det (fun r c : Fin d => N1 r.succ c.succ) :=
    det_col0_e0 N1 hN1_00 hN1_rest
  have hblock : (fun r c : Fin d => N1 r.succ c.succ) = matSmul (-2) (gramMat T) := by
    funext r c
    dsimp [N1, matSmul, gramMat]
    rw [subRow0ScaledLoop_entries]
    rw [if_pos ⟨by dsimp [Fin.succ]; omega, r.succ.isLt⟩]
    rw [hN_succ_succ r c, hN_row0 c.succ, Q.mul_one]
    have htwo : (-2 : Q) * ((T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) / 2) =
        -(T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) := by
      calc (-2 : Q) * ((T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) / 2)
        _ = -(2 * ((T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) / 2)) := by rat_ring
        _ = -(T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) := by rw [q_two_mul_div_two]
    rw [htwo]
    rat_ring
  rw [h1, h2, h3, h4, h5, hblock, det_matSmul, qPow_neg_two, negOnePow_succ]
  rat_ring

theorem cayley_menger_d2 (T : SqTable 2) :
    det (cmMat T) = -(4 * det (gramMat T)) := by
  rw [det_cmMat_eq T]
  have h4 : negOnePow 3 * qPow 2 2 = -4 := by decide
  rw [h4]
  rat_ring

theorem cayley_menger_d3 (T : SqTable 3) :
    det (cmMat T) = 8 * det (gramMat T) := by
  rw [det_cmMat_eq T]
  have h8 : negOnePow 4 * qPow 2 3 = 8 := by decide
  rw [h8]

theorem cayley_menger_d4 (T : SqTable 4) :
    det (cmMat T) = -(16 * det (gramMat T)) := by
  rw [det_cmMat_eq T]
  have h16 : negOnePow 5 * qPow 2 4 = -16 := by decide
  rw [h16]
  rat_ring

/-- Heron `16 A^2` identity for any triangle squared-link table `T : SqTable 2`:
`4 * det(G) = 2ab + 2bc + 2ca - a^2 - b^2 - c^2 = -det(CM)`. -/
theorem heron_16_area_sq (T : SqTable 2) :
    let a := T.s 0 1
    let b := T.s 0 2
    let c := T.s 1 2
    4 * det (gramMat T) = 2 * a * b + 2 * b * c + 2 * c * a - a * a - b * b - c * c ∧
      -det (cmMat T) = 4 * det (gramMat T) := by
  dsimp only
  constructor
  · let a := T.s 0 1
    let b := T.s 0 2
    let c := T.s 1 2
    rw [det_mat2]
    dsimp [gramMat]
    rw [T.diag 1, T.diag 2, T.symm 2 1]
    have hA : (a + a - 0) / 2 = a := by
      have : a + a - 0 = 2 * a := by rat_ring
      rw [this, q_two_mul_div_two_eq]
    have hB : (b + b - 0) / 2 = b := by
      have : b + b - 0 = 2 * b := by rat_ring
      rw [this, q_two_mul_div_two_eq]
    change 4 * ((a + a - 0) / 2 * ((b + b - 0) / 2) - (b + a - c) / 2 * ((a + b - c) / 2)) = _
    rw [hA, hB]
    have hcomm : b + a - c = a + b - c := by rat_ring
    rw [hcomm]
    have h4eq : (4 : Q) = 2 * 2 := by decide
    have hsq : 4 * ((a + b - c) / 2 * ((a + b - c) / 2)) = (a + b - c) * (a + b - c) := by
      calc 4 * ((a + b - c) / 2 * ((a + b - c) / 2))
        _ = (2 * ((a + b - c) / 2)) * (2 * ((a + b - c) / 2)) := by rw [h4eq]; rat_ring
        _ = (a + b - c) * (a + b - c) := by rw [q_two_mul_div_two]
    have hmul : 4 * (a * b - (a + b - c) / 2 * ((a + b - c) / 2)) =
        4 * (a * b) - 4 * ((a + b - c) / 2 * ((a + b - c) / 2)) := Q.mul_sub _ _ _
    rw [hmul, hsq]
    have hsubSq : ∀ x y : Q, (x - y) * (x - y) = x * x - 2 * x * y + y * y := by
      intro x y; rat_ring
    have haddSq : ∀ x y : Q, (x + y) * (x + y) = x * x + 2 * x * y + y * y := by
      intro x y; rat_ring
    have hexp : (a + b - c) * (a + b - c) =
        ((a * a + b * b + c * c) + 2 * a * b) - (2 * b * c + 2 * c * a) := by
      rw [hsubSq (a + b) c, haddSq a b]
      have hmid : 2 * (a + b) * c = 2 * c * a + 2 * b * c := by rat_ring
      rw [hmid]
      have hre : ∀ p q r s t u : Q,
          (p + q + r) - (s + t) + u = ((p + r + u) + q) - (t + s) := by
        intro p q r s t u
        calc (p + q + r) - (s + t) + u
          _ = ((p + q + r) + u) - (s + t) := by rat_ring
          _ = ((p + r + u) + q) - (t + s) := by
            have h1 : (p + q + r) + u = (p + r + u) + q := by rat_ring
            have h2 : s + t = t + s := Q.add_comm s t
            rw [h1, h2]
      exact hre (a * a) (2 * a * b) (b * b) (2 * c * a) (2 * b * c) (c * c)
    have h42 : (4 : Q) * (a * b) = 2 * a * b + 2 * a * b := by
      have : (4 : Q) = 2 + 2 := by decide
      rw [this]; rat_ring
    rw [hexp, h42]
    have hfin : ∀ s ab bc ca aa bb cc : Q, s = aa + bb + cc →
        (ab + ab) - ((s + ab) - (bc + ca)) = ab + bc + ca - aa - bb - cc := by
      intro s ab bc ca aa bb cc hs
      have h1 : (ab + ab) - ((s + ab) - (bc + ca)) = ab + (bc + ca) - s := by rat_ring
      rw [h1, hs]
      have h2 : ∀ x y z w : Q, x - (y + z + w) = x - y - z - w := by
        intro x y z w; rat_ring
      rw [h2, ← Q.add_assoc]
    exact hfin (a * a + b * b + c * c) (2 * a * b) (2 * b * c) (2 * c * a) (a * a) (b * b) (c * c) rfl
  · rw [cayley_menger_d2 T, Q.neg_neg]

/-- Explicit `3 x 3` determinant formula. -/
theorem det_mat3 (M : Mat 3) :
    det M =
      M 0 0 * (M 1 1 * M 2 2 - M 2 1 * M 1 2) -
      M 1 0 * (M 0 1 * M 2 2 - M 2 1 * M 0 2) +
      M 2 0 * (M 0 1 * M 1 2 - M 1 1 * M 0 2) := by
  rw [det_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
  rw [det_mat2, det_mat2, det_mat2]
  have h00 : submatCol0 M 0 0 0 = M 1 1 := rfl
  have h01 : submatCol0 M 0 0 1 = M 1 2 := rfl
  have h02 : submatCol0 M 0 1 0 = M 2 1 := rfl
  have h03 : submatCol0 M 0 1 1 = M 2 2 := rfl
  have h10 : submatCol0 M 1 0 0 = M 0 1 := rfl
  have h11 : submatCol0 M 1 0 1 = M 0 2 := rfl
  have h12 : submatCol0 M 1 1 0 = M 2 1 := rfl
  have h13 : submatCol0 M 1 1 1 = M 2 2 := rfl
  have h20 : submatCol0 M 2 0 0 = M 0 1 := rfl
  have h21 : submatCol0 M 2 0 1 = M 0 2 := rfl
  have h22 : submatCol0 M 2 1 0 = M 1 1 := rfl
  have h23 : submatCol0 M 2 1 1 = M 1 2 := rfl
  change negOnePow 0 * M 0 0 * (submatCol0 M 0 0 0 * submatCol0 M 0 1 1 - submatCol0 M 0 1 0 * submatCol0 M 0 0 1) +
    (negOnePow 1 * M 1 0 * (submatCol0 M 1 0 0 * submatCol0 M 1 1 1 - submatCol0 M 1 1 0 * submatCol0 M 1 0 1) +
     negOnePow 2 * M 2 0 * (submatCol0 M 2 0 0 * submatCol0 M 2 1 1 - submatCol0 M 2 1 0 * submatCol0 M 2 0 1)) = _
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23]
  have hn0 : negOnePow 0 = 1 := rfl
  have hn1 : negOnePow 1 = -1 := rfl
  have hn2 : negOnePow 2 = 1 := rfl
  rw [hn0, hn1, hn2]
  have h3 : ∀ (m0 c0 m1 c1 m2 c2 : Q),
      1 * m0 * c0 + (-1 * m1 * c1 + 1 * m2 * c2) = m0 * c0 - m1 * c1 + m2 * c2 := by
    intro m0 c0 m1 c1 m2 c2
    rw [Q.one_mul, Q.one_mul, Q.neg_mul, Q.one_mul, Q.neg_mul]
    have hstep : ∀ x y z : Q, x + (-y + z) = x - y + z := by intro x y z; rat_ring
    exact hstep _ _ _
  exact h3 _ _ _ _ _ _

/-! ### Concrete `DER-15010` simplex fixtures and mixed-radical separation -/

/-- Corner tetrahedron `(0, e_1, e_2, e_3)`: squared links `1` from `0`, `2` between `1, 2, 3`. -/
def cornerTet : SqTable 3 where
  s i j := if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2
  symm i j := by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', Or.comm]
  diag i := by simp

/-- Opposite face `(e_1, e_2, e_3)` of `cornerTet` (all three squared links equal `2`). -/
def cornerOppositeFace : SqTable 2 where
  s i j := if i = j then 0 else 2
  symm i j := by by_cases h : i = j <;> simp [h, eq_comm]
  diag i := by simp

/-- Unit regular tetrahedron (all off-diagonal squared links equal `1`). -/
def regularUnitTet : SqTable 3 where
  s i j := if i = j then 0 else 1
  symm i j := by by_cases h : i = j <;> simp [h, eq_comm]
  diag i := by simp

/-- Unit equilateral triangle (face of `regularUnitTet`). -/
def unitEquilateralFace : SqTable 2 where
  s i j := if i = j then 0 else 1
  symm i j := by by_cases h : i = j <;> simp [h, eq_comm]
  diag i := by simp

/-- Unit regular 4-simplex (all off-diagonal squared links equal `1`). -/
def regularUnit4Simplex : SqTable 4 where
  s i j := if i = j then 0 else 1
  symm i j := by by_cases h : i = j <;> simp [h, eq_comm]
  diag i := by simp

theorem cornerTet_gram_cm_and_mixed_radicals :
    det (gramMat cornerTet) = 1 ∧
    det (cmMat cornerTet) = 8 ∧
    cornerTet.s 1 2 = 2 ∧
    4 * det (gramMat cornerOppositeFace) = 12 ∧
    (∀ D : Int, ¬ ((∃ x : QuadExt D, QuadExt.qmul x x = QuadExt.ofQ D (cornerTet.s 1 2)) ∧
      (∃ y : QuadExt D, QuadExt.qmul y y = QuadExt.ofQ D (det (gramMat cornerOppositeFace))))) := by
  have h1 : det (gramMat cornerTet) = 1 := by rw [det_mat3]; decide
  have h2 : det (cmMat cornerTet) = 8 := by rw [cayley_menger_d3, h1]; decide
  have h3 : cornerTet.s 1 2 = 2 := by decide
  have h5 : det (gramMat cornerOppositeFace) = 3 := by rw [det_mat2]; decide
  have h4 : 4 * det (gramMat cornerOppositeFace) = 12 := by rw [h5]; decide
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro D
  rw [h3, h5]
  exact QuadExt.no_single_quadExt_contains_sqrt2_and_sqrt3 D

theorem regularUnitTet_gram_cm_and_mixed_radicals :
    det (gramMat regularUnitTet) = 1 / 2 ∧
    det (cmMat regularUnitTet) = 4 ∧
    4 * det (gramMat unitEquilateralFace) = 3 ∧
    (∀ D : Int, ¬ ((∃ x : QuadExt D, QuadExt.qmul x x = QuadExt.ofQ D 2) ∧
      (∃ y : QuadExt D, QuadExt.qmul y y = QuadExt.ofQ D (4 * det (gramMat unitEquilateralFace))))) := by
  have h1 : det (gramMat regularUnitTet) = 1 / 2 := by rw [det_mat3]; decide
  have h2 : det (cmMat regularUnitTet) = 4 := by rw [cayley_menger_d3, h1]; decide
  have h3a : det (gramMat unitEquilateralFace) = 3 / 4 := by rw [det_mat2]; decide
  have h3 : 4 * det (gramMat unitEquilateralFace) = 3 := by rw [h3a]; decide
  refine ⟨h1, h2, h3, ?_⟩
  intro D
  rw [h3]
  exact QuadExt.no_single_quadExt_contains_sqrt2_and_sqrt3 D

theorem regularUnit4Simplex_gram_cm :
    det (gramMat regularUnit4Simplex) = 5 / 16 ∧
    det (cmMat regularUnit4Simplex) = -5 := by
  have h1 : det (gramMat regularUnit4Simplex) = 5 / 16 := by
    rw [det_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
    rw [det_mat3, det_mat3, det_mat3, det_mat3]
    decide
  have h2 : det (cmMat regularUnit4Simplex) = -5 := by rw [cayley_menger_d4, h1]; decide
  exact ⟨h1, h2⟩

/-! ## 5. Radical-Free Rational Schlafli Identity (`d = 3, 4`) & Jacobi Hinge Bridge (`DER-15011`) -/

/-- Symmetric zero-diagonal rational squared-link tangent jet `ds`. -/
structure SqJet (d : Nat) where
  ds : Fin (d + 1) → Fin (d + 1) → Q
  symm : ∀ i j, ds i j = ds j i
  diag : ∀ i, ds i i = 0

/-- First-order Gram tangent `dG_{ij} = (ds_{0i} + ds_{0j} - ds_{ij}) / 2`. -/
def dGramMat {d : Nat} (J : SqJet d) : Mat d :=
  fun i j => (J.ds 0 i.succ + J.ds 0 j.succ - J.ds i.succ j.succ) / 2

theorem dGramMat_symm {d : Nat} (J : SqJet d) (i j : Fin d) :
    dGramMat J i j = dGramMat J j i := by
  dsimp [dGramMat]
  rw [J.symm i.succ j.succ]
  rat_ring

/-- Extend any `d x d` matrix `A` to a `(d + 1) x (d + 1)` zero-row/col-sum barycentric-gradient
Gram matrix `B` whose positive-index block is `A`. -/
def baryGram {d : Nat} (A : Mat d) : Mat (d + 1) :=
  fun i j =>
    Fin.cases
      (Fin.cases (sumFin d (fun a => sumFin d (fun b => A a b)))
        (fun j' => -sumFin d (fun a => A a j')) j)
      (fun i' => Fin.cases (-sumFin d (fun b => A i' b))
        (fun j' => A i' j') j)
      i

theorem baryGram_symm {d : Nat} {A : Mat d} (hA : ∀ i j, A i j = A j i)
    (i j : Fin (d + 1)) : baryGram A i j = baryGram A j i := by
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · rfl
  · intro j'
    dsimp [baryGram]
    congr 1
    exact sumFin_congr (fun a => hA a j')
  · intro i'
    dsimp [baryGram]
    congr 1
    exact sumFin_congr (fun b => hA i' b)
  · intro i' j'
    dsimp [baryGram]
    exact hA j' i'

theorem baryGram_row_sum_zero {d : Nat} (A : Mat d) (i : Fin (d + 1)) :
    sumFin (d + 1) (fun j => baryGram A i j) = 0 := by
  refine Fin.cases ?_ ?_ i
  · rw [sumFin_succ]
    dsimp [baryGram]
    rw [sumFin_neg, sumFin_comm]
    exact Q.add_neg_cancel _
  · intro i'
    rw [sumFin_succ]
    dsimp [baryGram]
    exact Q.neg_add_cancel _

theorem baryGram_col_sum_zero {d : Nat} {A : Mat d} (hA : ∀ i j, A i j = A j i)
    (j : Fin (d + 1)) : sumFin (d + 1) (fun i => baryGram A i j) = 0 := by
  rw [sumFin_congr (fun i => baryGram_symm hA i j)]
  exact baryGram_row_sum_zero A j

/-- Differentiated inverse matrix `d(G^{-1}) = -G^{-1} (dG) G^{-1}`. -/
def dGinv {d : Nat} (Ginv dG : Mat d) : Mat d :=
  matNeg (matMul (matMul Ginv dG) Ginv)

theorem dGinv_symm {d : Nat} {Ginv dG : Mat d}
    (hGinv : ∀ i j, Ginv i j = Ginv j i) (hdG : ∀ i j, dG i j = dG j i)
    (i j : Fin d) : dGinv Ginv dG i j = dGinv Ginv dG j i := by
  dsimp [dGinv, matNeg, matMul]
  congr 1
  calc sumFin d (fun k => sumFin d (fun l => Ginv i l * dG l k) * Ginv k j)
    _ = sumFin d (fun k => sumFin d (fun l => Ginv i l * dG l k * Ginv k j)) :=
      sumFin_congr (fun k => (sumFin_mul_right _ _).symm)
    _ = sumFin d (fun l => sumFin d (fun k => Ginv i l * dG l k * Ginv k j)) :=
      sumFin_comm _
    _ = sumFin d (fun l => sumFin d (fun k => Ginv j k * dG k l * Ginv l i)) :=
      sumFin_congr (fun l => sumFin_congr (fun k => by
        rw [hGinv i l, hdG l k, hGinv k j]; rat_ring))
    _ = sumFin d (fun l => sumFin d (fun k => Ginv j k * dG k l) * Ginv l i) :=
      sumFin_congr (fun l => sumFin_mul_right _ _)

/-- Product rule `dG * G^{-1} + G * d(G^{-1}) = 0`. -/
theorem dGinv_product_rule {d : Nat} {G Ginv dG : Mat d}
    (hinv : matMul G Ginv = matId d) :
    matAdd (matMul dG Ginv) (matMul G (dGinv Ginv dG)) = zeroMat d := by
  funext i j
  have h1 : matMul G (matNeg (matMul (matMul Ginv dG) Ginv)) =
      matNeg (matMul G (matMul (matMul Ginv dG) Ginv)) := by
    funext a b; dsimp [matMul, matNeg]
    rw [← sumFin_neg]
    exact sumFin_congr (fun k => Q.mul_neg _ _)
  have h2 : matMul G (matMul (matMul Ginv dG) Ginv) = matMul dG Ginv := by
    rw [← matMul_assoc, ← matMul_assoc, hinv, matMul_id_left]
  dsimp [matAdd, dGinv, zeroMat]
  rw [h1, h2]
  dsimp [matNeg]
  exact Q.add_neg_cancel _

/-- Differentiated barycentric-gradient Gram matrix `dB`. -/
def dBaryGram {d : Nat} (Ginv dG : Mat d) : Mat (d + 1) :=
  baryGram (dGinv Ginv dG)

/-- Purely rational facet-pair discriminant `P_{ij} = b_{ii} b_{jj} - b_{ij}^2`. -/
def schlafliP {d : Nat} (B : Mat (d + 1)) (i j : Fin (d + 1)) : Q :=
  B i i * B j j - B i j * B i j

/-- Purely rational Schlafli summand `T_{ij} = db_{ij} - (b_{ij} / 2)(db_{ii}/b_{ii} + db_{jj}/b_{jj})`. -/
def schlafliT {d : Nat} (B dB : Mat (d + 1)) (i j : Fin (d + 1)) : Q :=
  dB i j - (B i j / 2) * (dB i i / B i i + dB j j / B j j)

theorem schlafliT_diag_zero {d : Nat} (B dB : Mat (d + 1)) (i : Fin (d + 1))
    (hii : B i i ≠ 0) : schlafliT B dB i i = 0 := by
  dsimp [schlafliT]
  have h1 : dB i i / B i i + dB i i / B i i = (2 * dB i i) / B i i := by
    rw [Q.add_div, ← Q.two_mul]
  rw [h1, Q.div_mul_div]
  have h2 : B i i * (2 * dB i i) / (2 * B i i) = dB i i := by
    have hden : 2 * B i i ≠ 0 := Q.mul_ne_zero q_two_ne_zero hii
    rw [Q.div_eq_iff hden]
    rat_ring
  rw [h2, Q.sub_self]

theorem schlafliT_symm {d : Nat} {B dB : Mat (d + 1)}
    (hB : ∀ i j, B i j = B j i) (hdB : ∀ i j, dB i j = dB j i)
    (i j : Fin (d + 1)) : schlafliT B dB j i = schlafliT B dB i j := by
  dsimp [schlafliT]
  rw [hB j i, hdB j i]
  rat_ring

/-- All-dimension radical-free rational Schlafli cancellation in pure `Q`:
for any symmetric zero-row-sum `(B, dB)` with nonzero diagonal `B i i ≠ 0`,
`sum_{0 <= i < j <= d} T_{ij} = 0`. -/
theorem schlafli_upper_sum_zero {d : Nat} (B dB : Mat (d + 1))
    (hBsym : ∀ i j, B i j = B j i) (hdBsym : ∀ i j, dB i j = dB j i)
    (hBrow : ∀ i, sumFin (d + 1) (fun j => B i j) = 0)
    (hdBrow : ∀ i, sumFin (d + 1) (fun j => dB i j) = 0)
    (hBdiag : ∀ i, B i i ≠ 0) :
    sumUpper (d + 1) (schlafliT B dB) = 0 := by
  have h2 : 2 * sumUpper (d + 1) (schlafliT B dB) = 0 := by
    rw [two_mul_sumUpper (schlafliT B dB)
      (fun i j => schlafliT_symm hBsym hdBsym i j)
      (fun i => schlafliT_diag_zero B dB i (hBdiag i))]
    have hsplit : ∀ i : Fin (d + 1),
        sumFin (d + 1) (fun j => schlafliT B dB i j) =
          sumFin (d + 1) (fun j => dB i j) -
          (dB i i / B i i / 2) * sumFin (d + 1) (fun j => B i j) -
          sumFin (d + 1) (fun j => B i j * (dB j j / B j j / 2)) := by
      intro i
      have hpoint : (fun j => schlafliT B dB i j) =
          (fun j => dB i j - (dB i i / B i i / 2) * B i j - B i j * (dB j j / B j j / 2)) := by
        funext j
        dsimp [schlafliT, Q.div_def]
        rat_ring
      rw [hpoint, sumFin_sub, sumFin_sub, sumFin_mul_left]
    rw [sumFin_congr hsplit, sumFin_sub, sumFin_sub]
    have hterm1 : sumFin (d + 1) (fun i => sumFin (d + 1) (fun j => dB i j)) = 0 := by
      rw [sumFin_congr hdBrow, sumFin_zero_fn]
    have hterm2 : sumFin (d + 1) (fun i => (dB i i / B i i / 2) *
        sumFin (d + 1) (fun j => B i j)) = 0 := by
      rw [sumFin_congr (fun i => by rw [hBrow i, Q.mul_zero]), sumFin_zero_fn]
    have hterm3 : sumFin (d + 1) (fun i => sumFin (d + 1)
        (fun j => B i j * (dB j j / B j j / 2))) = 0 := by
      rw [sumFin_comm]
      have hinner : ∀ j : Fin (d + 1),
          sumFin (d + 1) (fun i => B i j * (dB j j / B j j / 2)) = 0 := by
        intro j
        rw [sumFin_mul_right]
        have hcol : sumFin (d + 1) (fun i => B i j) = 0 := by
          rw [sumFin_congr (fun i => hBsym i j)]
          exact hBrow j
        rw [hcol, Q.zero_mul]
      rw [sumFin_congr hinner]
      exact sumFin_zero_fn (d + 1)
    rw [hterm1, hterm2, hterm3]
    rat_ring
  exact (Q.mul_eq_zero.mp h2).resolve_left q_two_ne_zero

/-- Explicit `d = 3` all-simplex rational Schlafli theorem (`6` hinges). -/
theorem schlafli_rational_d3 (_T : SqTable 3) (J : SqJet 3) (Ginv : Mat 3)
    (hGinvSym : ∀ i j, Ginv i j = Ginv j i)
    (hBdiag : ∀ i, baryGram Ginv i i ≠ 0) :
    let B := baryGram Ginv
    let dB := dBaryGram Ginv (dGramMat J)
    schlafliT B dB 0 1 + schlafliT B dB 0 2 + schlafliT B dB 0 3 +
      schlafliT B dB 1 2 + schlafliT B dB 1 3 + schlafliT B dB 2 3 = 0 := by
  dsimp only
  have h := schlafli_upper_sum_zero (baryGram Ginv) (dBaryGram Ginv (dGramMat J))
    (baryGram_symm hGinvSym)
    (baryGram_symm (dGinv_symm hGinvSym (dGramMat_symm J)))
    (baryGram_row_sum_zero Ginv)
    (baryGram_row_sum_zero (dGinv Ginv (dGramMat J)))
    hBdiag
  have heq :
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 0 1 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 0 2 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 0 3 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 1 2 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 1 3 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 2 3 =
      sumUpper 4 (schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J))) := by
    dsimp [sumUpper, sumFin]
    rat_ring
  rw [heq]
  exact h

/-- Explicit `d = 4` all-simplex rational Schlafli theorem (`10` hinges). -/
theorem schlafli_rational_d4 (_T : SqTable 4) (J : SqJet 4) (Ginv : Mat 4)
    (hGinvSym : ∀ i j, Ginv i j = Ginv j i)
    (hBdiag : ∀ i, baryGram Ginv i i ≠ 0) :
    let B := baryGram Ginv
    let dB := dBaryGram Ginv (dGramMat J)
    schlafliT B dB 0 1 + schlafliT B dB 0 2 + schlafliT B dB 0 3 + schlafliT B dB 0 4 +
      schlafliT B dB 1 2 + schlafliT B dB 1 3 + schlafliT B dB 1 4 +
      schlafliT B dB 2 3 + schlafliT B dB 2 4 + schlafliT B dB 3 4 = 0 := by
  dsimp only
  have h := schlafli_upper_sum_zero (baryGram Ginv) (dBaryGram Ginv (dGramMat J))
    (baryGram_symm hGinvSym)
    (baryGram_symm (dGinv_symm hGinvSym (dGramMat_symm J)))
    (baryGram_row_sum_zero Ginv)
    (baryGram_row_sum_zero (dGinv Ginv (dGramMat J)))
    hBdiag
  have heq :
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 0 1 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 0 2 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 0 3 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 0 4 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 1 2 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 1 3 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 1 4 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 2 3 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 2 4 +
      schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J)) 3 4 =
      sumUpper 5 (schlafliT (baryGram Ginv) (dBaryGram Ginv (dGramMat J))) := by
    dsimp [sumUpper, sumFin]
    rat_ring
  rw [heq]
  exact h

/-! ### Algebraic geometric bridge (`cos theta`, `d theta`, and Jacobi `((d - 2)!)^2 H_{ij}^2 = det(G) P_{ij}`) -/

def cosSq {d : Nat} (B : Mat (d + 1)) (i j : Fin (d + 1)) : Q :=
  (B i j * B i j) / (B i i * B j j)

def sinSq {d : Nat} (B : Mat (d + 1)) (i j : Fin (d + 1)) : Q :=
  schlafliP B i j / (B i i * B j j)

theorem schlafli_cosSq_add_sinSq {d : Nat} (B : Mat (d + 1)) (i j : Fin (d + 1))
    (hi : B i i ≠ 0) (hj : B j j ≠ 0) :
    cosSq B i j + sinSq B i j = 1 := by
  dsimp [cosSq, sinSq, schlafliP]
  rw [Q.add_div]
  have hnum : B i j * B i j + (B i i * B j j - B i j * B i j) = B i i * B j j := by rat_ring
  rw [hnum, Q.div_self (Q.mul_ne_zero hi hj)]

/-- First-order jet derivative of `cos^2 theta_{ij} = b_{ij}^2 / (b_{ii} b_{jj})` equals
`2 * (b_{ij} / (b_{ii} b_{jj})) * T_{ij}` in pure `Q`. -/
theorem schlafli_dCosSq {d : Nat} (B dB : Mat (d + 1)) (i j : Fin (d + 1))
    (hi : B i i ≠ 0) (hj : B j j ≠ 0) :
    (2 * B i j * dB i j * (B i i * B j j) -
      B i j * B i j * (dB i i * B j j + B i i * dB j j)) /
      ((B i i * B j j) * (B i i * B j j)) =
      2 * (B i j / (B i i * B j j)) * schlafliT B dB i j := by
  let bij := B i j
  let bii := B i i
  let bjj := B j j
  let dbij := dB i j
  let dbii := dB i i
  let dbjj := dB j j
  have hij : bii * bjj ≠ 0 := Q.mul_ne_zero hi hj
  have hden : (bii * bjj) * (bii * bjj) ≠ 0 := Q.mul_ne_zero hij hij
  change (2 * bij * dbij * (bii * bjj) - bij * bij * (dbii * bjj + bii * dbjj)) /
      ((bii * bjj) * (bii * bjj)) =
      2 * (bij / (bii * bjj)) * (dbij - (bij / 2) * (dbii / bii + dbjj / bjj))
  rw [Q.div_eq_iff hden]
  have hR1 : 2 * (bij / (bii * bjj)) * (dbij - (bij / 2) * (dbii / bii + dbjj / bjj)) *
      ((bii * bjj) * (bii * bjj)) =
      (2 * bij * (bii * bjj)) * (dbij - (bij / 2) * (dbii / bii + dbjj / bjj)) := by
    have haux : ∀ (u p x : Q), p ≠ 0 → 2 * (u / p) * x * (p * p) = (2 * u * p) * x := by
      intro u p x hp
      calc 2 * (u / p) * x * (p * p)
        _ = (2 * ((u / p) * p) * p) * x := by rat_ring
        _ = (2 * u * p) * x := by rw [Q.div_mul_cancel hp]
    exact haux bij (bii * bjj) (dbij - (bij / 2) * (dbii / bii + dbjj / bjj)) hij
  have hR2 : (2 * bij * (bii * bjj)) * ((bij / 2) * (dbii / bii + dbjj / bjj)) =
      bij * bij * (dbii * bjj + bii * dbjj) := by
    have hsum : (bii * bjj) * (dbii / bii + dbjj / bjj) = dbii * bjj + bii * dbjj := by
      calc (bii * bjj) * (dbii / bii + dbjj / bjj)
        _ = (dbii / bii * bii) * bjj + bii * (dbjj / bjj * bjj) := by rat_ring
        _ = dbii * bjj + bii * dbjj := by rw [Q.div_mul_cancel hi, Q.div_mul_cancel hj]
    have haux2 : ∀ (u p s : Q), (2 * u * p) * ((u / 2) * s) = u * (2 * (u / 2)) * (p * s) := by
      intro u p s; rat_ring
    rw [haux2, q_two_mul_div_two, hsum]
  rw [hR1, Q.mul_sub, hR2]
  have hlast : ∀ u du p r : Q, 2 * u * du * p - r = 2 * u * p * du - r := by
    intro u du p r; rat_ring
  exact hlast bij dbij (bii * bjj) (bij * bij * (dbii * bjj + bii * dbjj))

/-- Jacobi `2 x 2` complementary minor identity for ALL `n`:
given `G * A = I_{n+2}`, the trailing `n x n` principal minor of `G` equals
`det(G) * (A_{00} A_{11} - A_{01} A_{10})`. -/
theorem jacobi_complementary_minor_2x2 {n : Nat} (G A : Mat (n + 2))
    (hinv : matMul G A = matId (n + 2)) :
    det (fun r c : Fin n => G r.succ.succ c.succ.succ) =
      det G * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  let M : Mat (n + 2) := fun i j =>
    if j = 0 then A i 0
    else if j = 1 then A i 1
    else if i = j then 1 else 0
  have hGM : matMul G M = fun i j =>
      if j = 0 then (if i = 0 then 1 else 0)
      else if j = 1 then (if i = 1 then 1 else 0)
      else G i j := by
    funext i j
    dsimp [matMul, M]
    by_cases hj0 : j = 0
    · subst hj0
      have hcol := congrFun (congrFun hinv i) 0
      dsimp [matMul, matId] at hcol
      simp only [↓reduceIte]
      exact hcol
    · by_cases hj1 : j = 1
      · subst hj1
        have hcol := congrFun (congrFun hinv i) 1
        dsimp [matMul, matId] at hcol
        simp only [hj0, ↓reduceIte]
        exact hcol
      · simp only [hj0, hj1, ↓reduceIte]
        have hc : (fun k => G i k * (if k = j then (1 : Q) else 0)) =
            (fun k => if k = j then G i j else 0) := by
          funext k
          by_cases hk : k = j
          · subst hk; simp only [↓reduceIte, Q.mul_one]
          · simp only [hk, ↓reduceIte, Q.mul_zero]
        rw [hc]
        exact sumFin_single j (G i j)
  have hdetGM : det (matMul G M) = det (fun r c : Fin n => G r.succ.succ c.succ.succ) := by
    rw [hGM]
    rw [det_col0_e0 _ (by simp only [↓reduceIte]) (fun i => by simp only [Fin.succ_ne_zero, ↓reduceIte])]
    rw [det_col0_e0 _ (by dsimp) (fun i => by
      have hne : i.succ.succ ≠ (1 : Fin (n + 2)) := by
        intro hEq; have := congrArg Fin.val hEq; dsimp [Fin.succ] at this; omega
      dsimp; rw [if_neg hne])]
    apply det_congr
    intro r c
    have hc0 : c.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hc1 : c.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro hEq; have := congrArg Fin.val hEq; dsimp [Fin.succ] at this; omega
    simp only [hc0, hc1, ↓reduceIte]
  have hdetM : det M = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    have htrail : ∀ (k : Nat) (Qmat : Mat (k + 1)),
        (∀ i j : Fin (k + 1), j ≠ 0 → Qmat i j = if i = j then 1 else 0) →
        det Qmat = Qmat 0 0 := by
      intro k
      induction k with
      | zero =>
        intro Qmat _
        exact det_mat1 Qmat
      | succ k ih =>
        intro Qmat hQ
        rw [det_succ, sumFin_succ]
        have hsub0 : det (submatCol0 Qmat 0) = 1 := by
          have hId : submatCol0 Qmat 0 = matId (k + 1) := by
            funext r c
            dsimp [submatCol0, matId]
            rw [succAbove_zero_eq_succ, hQ r.succ c.succ (Fin.succ_ne_zero c)]
            by_cases hrc : r = c
            · subst hrc; simp only [↓reduceIte]
            · have hs : r.succ ≠ c.succ := fun hs => hrc (Fin.succ_inj.mp hs)
              simp only [hrc, hs, ↓reduceIte]
          rw [hId, det_matId]
        have hrest0 : sumFin (k + 1) (fun i =>
            negOnePow i.succ.val * Qmat i.succ 0 * det (submatCol0 Qmat i.succ)) = 0 := by
          rw [sumFin_congr (fun i => by
            have hz : det (submatCol0 Qmat i.succ) = 0 := by
              apply det_row_zero (submatCol0 Qmat i.succ) 0
              intro c
              dsimp [submatCol0]
              have ha0 : succAbove i.succ (0 : Fin (k + 1)) = (0 : Fin (k + 2)) := by
                apply Fin.ext; exact succAbove_val_of_lt (by dsimp [Fin.succ]; omega)
              rw [ha0, hQ 0 c.succ (Fin.succ_ne_zero c), if_neg (Fin.succ_ne_zero c).symm]
            rw [hz, Q.mul_zero])]
          exact sumFin_zero_fn (k + 1)
        rw [hsub0, hrest0, Q.add_zero]
        change negOnePow 0 * Qmat 0 0 * 1 = Qmat 0 0
        rw [negOnePow_zero, Q.one_mul, Q.mul_one]
    rw [det_succ, sumFin_succ, sumFin_succ]
    have h0 : det (submatCol0 M 0) = A 1 1 := by
      apply htrail n (submatCol0 M 0)
      intro r c hc
      dsimp [submatCol0, M]
      rw [succAbove_zero_eq_succ]
      have hc0 : c.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero c
      have hc1 : c.succ ≠ (1 : Fin (n + 2)) := by
        intro hEq; apply hc; exact Fin.succ_inj.mp hEq
      simp only [hc0, hc1, ↓reduceIte]
      by_cases hrc : r = c
      · subst hrc; simp only [↓reduceIte]
      · have hs : r.succ ≠ c.succ := fun hs => hrc (Fin.succ_inj.mp hs)
        simp only [hrc, hs, ↓reduceIte]
    have h1 : det (submatCol0 M 1) = A 0 1 := by
      apply htrail n (submatCol0 M 1)
      intro r c hc
      dsimp [submatCol0, M]
      have hc0 : c.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero c
      have hc1 : c.succ ≠ (1 : Fin (n + 2)) := by
        intro hEq; apply hc; exact Fin.succ_inj.mp hEq
      simp only [hc0, hc1, ↓reduceIte]
      refine Fin.cases ?_ ?_ r
      · rw [succAbove_one_zero]
        rw [if_neg hc0.symm, if_neg hc.symm]
      · intro r'
        rw [succAbove_one_succ]
        by_cases hrc : r'.succ = c
        · subst hrc; simp only [↓reduceIte]
        · have hs : r'.succ.succ ≠ c.succ := fun hs => hrc (Fin.succ_inj.mp hs)
          simp only [hrc, hs, ↓reduceIte]
    have hz_aux : ∀ (m : Nat) (N : Mat (m + 2)) (i : Fin m),
        (∀ r c : Fin (m + 2), c ≠ 0 → c ≠ 1 → N r c = if r = c then 1 else 0) →
        det (submatCol0 N i.succ.succ) = 0 := by
      intro m
      cases m with
      | zero => intro _ i _; exact Fin.elim0 i
      | succ m =>
        intro N i hN
        rw [det_succ]
        have hsubA : ∀ r : Fin (m + 2), det (submatCol0 (submatCol0 N i.succ.succ) r) = 0 := by
          intro r
          apply det_row_zero _ 0
          intro c
          dsimp [submatCol0]
          have hc0 : c.succ.succ ≠ (0 : Fin (m + 3)) := Fin.succ_ne_zero _
          have hc1 : c.succ.succ ≠ (1 : Fin (m + 3)) := by
            intro hEq; have := congrArg Fin.val hEq; dsimp [Fin.succ] at this; omega
          rw [hN _ _ hc0 hc1]
          have hlt2 : (succAbove i.succ.succ (succAbove r (0 : Fin (m + 1)))).val < 2 := by
            have hr0 : (succAbove r (0 : Fin (m + 1))).val ≤ 1 := by
              by_cases h0r : (0 : Fin (m + 1)).val < r.val
              · rw [succAbove_val_of_lt h0r]; change 0 ≤ 1; omega
              · rw [succAbove_val_of_ge h0r]; change 0 + 1 ≤ 1; omega
            have hi2 : (succAbove r (0 : Fin (m + 1))).val < i.succ.succ.val := by
              have hival : i.succ.succ.val = i.val + 2 := rfl
              omega
            rw [succAbove_val_of_lt hi2]
            omega
          have hne : succAbove i.succ.succ (succAbove r 0) ≠ c.succ.succ := by
            intro hEq
            have hv := congrArg Fin.val hEq
            have hc2 : c.succ.succ.val = c.val + 2 := rfl
            omega
          rw [if_neg hne]
        rw [sumFin_congr (fun r => by rw [hsubA r, Q.mul_zero])]
        exact sumFin_zero_fn (m + 2)
    have hrest : sumFin n (fun i =>
        negOnePow i.succ.succ.val * M i.succ.succ 0 * det (submatCol0 M i.succ.succ)) = 0 := by
      rw [sumFin_congr (fun i => by
        have hz : det (submatCol0 M i.succ.succ) = 0 :=
          hz_aux n M i (fun r c hc0 hc1 => by dsimp [M]; simp only [hc0, hc1, ↓reduceIte])
        rw [hz, Q.mul_zero])]
      exact sumFin_zero_fn n
    have h1s : Fin.succ (0 : Fin (n + 1)) = (1 : Fin (n + 2)) := rfl
    rw [h1s, h0, h1, hrest, Q.add_zero]
    have hM00 : M 0 0 = A 0 0 := rfl
    have hM10 : M 1 0 = A 1 0 := rfl
    change negOnePow 0 * M 0 0 * A 1 1 + negOnePow 1 * M 1 0 * A 0 1 =
      A 0 0 * A 1 1 - A 0 1 * A 1 0
    rw [hM00, hM10, negOnePow_succ, negOnePow_zero]
    rat_ring
  calc det (fun r c : Fin n => G r.succ.succ c.succ.succ)
    _ = det (matMul G M) := hdetGM.symm
    _ = det G * det M := det_mul G M
    _ = det G * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by rw [hdetM]

/-- Vertex permutation swapping vertex `0` with vertex `p`. -/
def swapVertex0 {d : Nat} (p : Fin (d + 1)) (T : SqTable d) : SqTable d where
  s i j :=
    let f : Fin (d + 1) → Fin (d + 1) := fun k => if k = 0 then p else if k = p then 0 else k
    T.s (f i) (f j)
  symm _ _ := T.symm _ _
  diag _ := T.diag _

/-- Unimodular change-of-base-vertex matrix `U_p` (`U_p * U_p = I_d`, `(det U_p)^2 = 1`). -/
def reindexMat {d : Nat} (p : Fin d) : Mat d :=
  fun i j =>
    if i = p then (if j = p then -1 else 0)
    else (if j = i then 1 else if j = p then -1 else 0)

theorem reindexMat_sq {d : Nat} (p : Fin d) :
    matMul (reindexMat p) (reindexMat p) = matId d := by
  funext i j
  dsimp [matMul, reindexMat, matId]
  by_cases hip : i = p
  · subst hip
    have hc : (fun k =>
        (if i = i then if k = i then (-1 : Q) else 0 else if k = i then 1 else if k = i then -1 else 0) *
        (if k = i then if j = i then -1 else 0 else if j = k then 1 else if j = i then -1 else 0)) =
        (fun k => if k = i then (if j = i then (1 : Q) else 0) else 0) := by
      funext k
      simp only [↓reduceIte]
      by_cases hk : k = i
      · subst hk; by_cases hj : j = k
        · subst hj; simp; decide
        · simp [hj, Q.mul_zero]
      · simp [hk, Q.zero_mul]
    rw [hc, sumFin_single]
    by_cases hj : i = j
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · have hc : (fun k =>
        (if i = p then if k = p then (-1 : Q) else 0 else if k = i then 1 else if k = p then -1 else 0) *
        (if k = p then if j = p then -1 else 0 else if j = k then 1 else if j = p then -1 else 0)) =
        (fun k =>
          (if k = i then (if j = i then (1 : Q) else if j = p then -1 else 0) else 0) +
          (if k = p then (if j = p then (1 : Q) else 0) else 0)) := by
      funext k
      simp only [hip, ↓reduceIte]
      by_cases hki : k = i
      · subst hki
        simp only [hip, ↓reduceIte]
        by_cases hji : j = k
        · subst hji; simp [Q.one_mul, Q.add_zero]
        · by_cases hjp : j = p <;> simp [hji, hjp, Q.one_mul, Q.add_zero]
      · by_cases hkp : k = p
        · subst hkp
          simp only [hki, ↓reduceIte]
          by_cases hjp : j = k
          · subst hjp; simp [Q.zero_add]; decide
          · simp [hjp, Q.mul_zero, Q.zero_add]
        · simp [hki, hkp, Q.zero_mul, Q.add_zero]
    rw [hc, sumFin_add, sumFin_single, sumFin_single]
    by_cases hij : i = j
    · subst hij; simp [hip, Q.add_zero]
    · by_cases hjp : j = p
      · subst hjp; simp [hij, Ne.symm hij]; rat_ring
      · simp [hij, Ne.symm hij, hjp, Q.add_zero]

theorem det_reindexMat_sq {d : Nat} (p : Fin d) :
    det (reindexMat p) * det (reindexMat p) = 1 := by
  rw [← det_mul, reindexMat_sq, det_matId]

theorem reindex_gramMat_eq {d : Nat} (T : SqTable d) (p : Fin d) :
    matMul (matMul (reindexMat p) (gramMat T)) (matTrans (reindexMat p)) =
      gramMat (swapVertex0 p.succ T) := by
  funext i j
  dsimp [matMul, matTrans, reindexMat, gramMat, swapVertex0]
  have hL : ∀ k : Fin d,
      sumFin d (fun l =>
        (if i = p then if l = p then (-1 : Q) else 0 else if l = i then 1 else if l = p then -1 else 0) *
        ((T.s 0 l.succ + T.s 0 k.succ - T.s l.succ k.succ) / 2)) =
      if i = p then -((T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2)
      else ((T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2) -
           ((T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2) := by
    intro k
    by_cases hip : i = p
    · subst hip
      simp only [↓reduceIte]
      have hc : (fun l => (if l = i then (-1 : Q) else 0) *
          ((T.s 0 l.succ + T.s 0 k.succ - T.s l.succ k.succ) / 2)) =
          (fun l => if l = i then -((T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2) else 0) := by
        funext l; by_cases hl : l = i
        · subst hl; simp; rat_ring
        · simp [hl, Q.zero_mul]
      rw [hc, sumFin_single]
    · simp only [hip, ↓reduceIte]
      have hc : (fun l => (if l = i then (1 : Q) else if l = p then -1 else 0) *
          ((T.s 0 l.succ + T.s 0 k.succ - T.s l.succ k.succ) / 2)) =
          (fun l => (if l = i then ((T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2) else 0) +
            (if l = p then -((T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2) else 0)) := by
        funext l
        by_cases hli : l = i
        · subst hli; simp [hip, Q.one_mul, Q.add_zero]
        · by_cases hlp : l = p
          · subst hlp; simp [hli, Q.zero_add]; rat_ring
          · simp [hli, hlp, Q.zero_mul, Q.add_zero]
      rw [hc, sumFin_add, sumFin_single, sumFin_single]
      rat_ring
  rw [sumFin_congr (fun k => by rw [hL k])]
  by_cases hjp : j = p
  · subst hjp
    simp only [↓reduceIte]
    have hc : (fun k =>
        (if i = j then -((T.s 0 j.succ + T.s 0 k.succ - T.s j.succ k.succ) / 2)
          else (T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2 -
               (T.s 0 j.succ + T.s 0 k.succ - T.s j.succ k.succ) / 2) *
        (if k = j then (-1 : Q) else 0)) =
        (fun k => if k = j then
          -(if i = j then -((T.s 0 j.succ + T.s 0 j.succ - T.s j.succ j.succ) / 2)
            else (T.s 0 i.succ + T.s 0 j.succ - T.s i.succ j.succ) / 2 -
                 (T.s 0 j.succ + T.s 0 j.succ - T.s j.succ j.succ) / 2) else 0) := by
      funext k; by_cases hk : k = j
      · subst hk; simp; rat_ring
      · simp [hk, Q.mul_zero]
    rw [hc, sumFin_single]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Fin.succ_ne_zero, T.diag, T.symm _ 0]
      simp only [Q.div_def]
      rat_ring
    · have his : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      simp only [hij, his, ↓reduceIte, Fin.succ_ne_zero, T.diag, T.symm j.succ 0, T.symm i.succ 0,
        T.symm i.succ j.succ]
      simp only [Q.div_def]
      rat_ring
  · simp only [hjp, ↓reduceIte]
    have hc : (fun k =>
        (if i = p then -((T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2)
          else (T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2 -
               (T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2) *
        (if k = j then (1 : Q) else if k = p then -1 else 0)) =
        (fun k =>
          (if k = j then
            (if i = p then -((T.s 0 p.succ + T.s 0 j.succ - T.s p.succ j.succ) / 2)
             else (T.s 0 i.succ + T.s 0 j.succ - T.s i.succ j.succ) / 2 -
                  (T.s 0 p.succ + T.s 0 j.succ - T.s p.succ j.succ) / 2) else 0) +
          (if k = p then
            -(if i = p then -((T.s 0 p.succ + T.s 0 p.succ - T.s p.succ p.succ) / 2)
              else (T.s 0 i.succ + T.s 0 p.succ - T.s i.succ p.succ) / 2 -
                   (T.s 0 p.succ + T.s 0 p.succ - T.s p.succ p.succ) / 2) else 0)) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [hjp, Q.mul_one, Q.add_zero]
      · by_cases hkp : k = p
        · subst hkp; simp [hkj, Q.zero_add]; rat_ring
        · simp [hkj, hkp, Q.mul_zero, Q.add_zero]
    rw [hc, sumFin_add, sumFin_single, sumFin_single]
    have hjs : j.succ ≠ p.succ := fun h => hjp (Fin.succ_inj.mp h)
    by_cases hip : i = p
    · subst hip
      simp only [↓reduceIte, hjs, Fin.succ_ne_zero, T.diag, T.symm i.succ 0]
      simp only [Q.div_def]
      rat_ring
    · have his : i.succ ≠ p.succ := fun h => hip (Fin.succ_inj.mp h)
      simp only [hip, his, hjs, ↓reduceIte, Fin.succ_ne_zero, T.diag, T.symm p.succ i.succ, T.symm p.succ j.succ]
      have halg : ∀ (a b c d e f : Q),
          ((a + b - c) / 2 - (d + b - e) / 2) + -((a + d - f) / 2 - (d + d - 0) / 2) =
            (f + e - c) / 2 := by
        intro a b c d e f
        rw [Q.sub_div, Q.sub_div, ← Q.sub_eq_add_neg, Q.sub_div]
        congr 1
        have h1 : (a + b - c) - (d + b - e) = a - d + e - c := by rat_ring
        have h2 : (a + d - f) - (d + d - 0) = a - d - f := by rat_ring
        rw [h1, h2]
        have h3 : ∀ x e c f : Q, (x + e - c) - (x - f) = f + e - c := by intro x e c f; rat_ring
        exact h3 (a - d) e c f
      exact halg (T.s 0 i.succ) (T.s 0 j.succ) (T.s i.succ j.succ) (T.s 0 p.succ) (T.s j.succ p.succ) (T.s i.succ p.succ)

/-- Concrete `3 x 3` adjugate and inverse over `Q` for `d = 3`. -/
def adj3 (M : Mat 3) : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => M 1 1 * M 2 2 - M 1 2 * M 2 1
    | 0, 1 => -(M 0 1 * M 2 2 - M 0 2 * M 2 1)
    | 0, 2 => M 0 1 * M 1 2 - M 0 2 * M 1 1
    | 1, 0 => -(M 1 0 * M 2 2 - M 1 2 * M 2 0)
    | 1, 1 => M 0 0 * M 2 2 - M 0 2 * M 2 0
    | 1, 2 => -(M 0 0 * M 1 2 - M 0 2 * M 1 0)
    | 2, 0 => M 1 0 * M 2 1 - M 1 1 * M 2 0
    | 2, 1 => -(M 0 0 * M 2 1 - M 0 1 * M 2 0)
    | 2, 2 => M 0 0 * M 1 1 - M 0 1 * M 1 0
    | _, _ => 0

def inv3 (M : Mat 3) : Mat 3 :=
  matSmul (det M)⁻¹ (adj3 M)

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

theorem matMul_inv3_right (M : Mat 3) (hdet : det M ≠ 0) :
    matMul M (inv3 M) = matId 3 := by
  have hd := det_mat3 M
  have hdiag : ∀ x : Q, x = det M → x * (det M)⁻¹ = 1 := by
    intro x hx; rw [hx, Q.mul_inv_cancel (det M) hdet]
  have hfac : ∀ (m0 m1 m2 a b c invD : Q),
      m0 * (invD * a) + (m1 * (invD * b) + m2 * (invD * c)) =
        (m0 * a + m1 * b + m2 * c) * invD := by
    intro m0 m1 m2 a b c invD
    rw [Q.add_mul, Q.add_mul]
    have t1 : m0 * (invD * a) = m0 * a * invD := by rat_ring
    have t2 : m1 * (invD * b) = m1 * b * invD := by rat_ring
    have t3 : m2 * (invD * c) = m2 * c * invD := by rat_ring
    rw [t1, t2, t3, Q.add_assoc]
  have hzero_a : ∀ (a b c d e f : Q),
      a * (b * f - c * e) + b * -(a * f - c * d) + c * (a * e - b * d) = 0 := by
    intro a b c d e f
    have t1 : a * (b * f - c * e) = a * b * f - a * c * e := by rat_ring
    have t2 : b * -(a * f - c * d) = b * c * d - a * b * f := by rat_ring
    have t3 : c * (a * e - b * d) = a * c * e - b * c * d := by rat_ring
    rw [t1, t2, t3]
    have hc : ∀ u v w : Q, (u - v) + (w - u) + (v - w) = 0 := by intro u v w; rat_ring
    exact hc (a * b * f) (a * c * e) (b * c * d)
  have hzero_b : ∀ (a b c d e f : Q),
      d * (b * f - c * e) + e * -(a * f - c * d) + f * (a * e - b * d) = 0 := by
    intro a b c d e f
    have t1 : d * (b * f - c * e) = b * d * f - c * d * e := by rat_ring
    have t2 : e * -(a * f - c * d) = c * d * e - a * e * f := by rat_ring
    have t3 : f * (a * e - b * d) = a * e * f - b * d * f := by rat_ring
    rw [t1, t2, t3]
    have hc : ∀ u v w : Q, (u - v) + (v - w) + (w - u) = 0 := by intro u v w; rat_ring
    exact hc (b * d * f) (c * d * e) (a * e * f)
  have hzero_neg_a : ∀ (a b c d e f : Q),
      a * -(b * f - c * e) + b * (a * f - c * d) + c * -(a * e - b * d) = 0 := by
    intro a b c d e f
    have h := hzero_a a b c d e f
    have hneg : a * -(b * f - c * e) + b * (a * f - c * d) + c * -(a * e - b * d) =
        -(a * (b * f - c * e) + b * -(a * f - c * d) + c * (a * e - b * d)) := by
      have s : ∀ x y z : Q, a * -x + b * y + c * -z = -(a * x + b * -y + c * z) := by
        intro x y z; rat_ring
      exact s _ _ _
    rw [hneg, h, Q.neg_zero]
  have hzero_neg_b : ∀ (a b c d e f : Q),
      d * -(b * f - c * e) + e * (a * f - c * d) + f * -(a * e - b * d) = 0 := by
    intro a b c d e f
    have h := hzero_b a b c d e f
    have hneg : d * -(b * f - c * e) + e * (a * f - c * d) + f * -(a * e - b * d) =
        -(d * (b * f - c * e) + e * -(a * f - c * d) + f * (a * e - b * d)) := by
      have s : ∀ x y z : Q, d * -x + e * y + f * -z = -(d * x + e * -y + f * z) := by
        intro x y z; rat_ring
      exact s _ _ _
    rw [hneg, h, Q.neg_zero]
  have hdiag0 : ∀ (a b c d e f g h k : Q),
      a * (e * k - f * h) + b * -(d * k - f * g) + c * (d * h - e * g) =
        a * (e * k - h * f) - d * (b * k - h * c) + g * (b * f - e * c) := by
    intro a b c d e f g h k
    have s1 : a * (e * k - f * h) = a * (e * k - h * f) := by congr 1; rat_ring
    have s2 : b * -(d * k - f * g) + c * (d * h - e * g) =
        -(d * (b * k - h * c)) + g * (b * f - e * c) := by
      have t1 : b * -(d * k - f * g) = b * f * g - b * d * k := by rat_ring
      have t2 : c * (d * h - e * g) = c * d * h - c * e * g := by rat_ring
      have t3 : -(d * (b * k - h * c)) = c * d * h - b * d * k := by rat_ring
      have t4 : g * (b * f - e * c) = b * f * g - c * e * g := by rat_ring
      rw [t1, t2, t3, t4]
      have hp : ∀ u v w z : Q, (u - v) + (w - z) = (w - v) + (u - z) := by intro u v w z; rat_ring
      exact hp _ _ _ _
    have hp : ∀ u v w : Q, u + (-v + w) = u - v + w := by intro u v w; rat_ring
    rw [Q.add_assoc, s1, s2]
    exact hp _ _ _
  have hdiag1 : ∀ (a b c d e f g h k : Q),
      d * -(b * k - c * h) + e * (a * k - c * g) + f * -(a * h - b * g) =
        a * (e * k - h * f) - d * (b * k - h * c) + g * (b * f - e * c) := by
    intro a b c d e f g h k
    have s1 : d * -(b * k - c * h) = -(d * (b * k - h * c)) := by rat_ring
    have s2 : e * (a * k - c * g) + f * -(a * h - b * g) =
        a * (e * k - h * f) + g * (b * f - e * c) := by
      have t1 : e * (a * k - c * g) = a * e * k - c * e * g := by rat_ring
      have t2 : f * -(a * h - b * g) = b * f * g - a * f * h := by rat_ring
      have t3 : a * (e * k - h * f) = a * e * k - a * f * h := by rat_ring
      have t4 : g * (b * f - e * c) = b * f * g - c * e * g := by rat_ring
      rw [t1, t2, t3, t4]
      have hp : ∀ u v w z : Q, (u - v) + (w - z) = (u - z) + (w - v) := by intro u v w z; rat_ring
      exact hp _ _ _ _
    rw [Q.add_assoc, s1, s2]
    have hp : ∀ u v w : Q, -u + (v + w) = v - u + w := by intro u v w; rat_ring
    exact hp _ _ _
  have hdiag2 : ∀ (a b c d e f g h k : Q),
      g * (b * f - c * e) + h * -(a * f - c * d) + k * (a * e - b * d) =
        a * (e * k - h * f) - d * (b * k - h * c) + g * (b * f - e * c) := by
    intro a b c d e f g h k
    have s1 : g * (b * f - c * e) = g * (b * f - e * c) := by congr 1; rat_ring
    have s2 : h * -(a * f - c * d) + k * (a * e - b * d) =
        a * (e * k - h * f) - d * (b * k - h * c) := by
      have t1 : h * -(a * f - c * d) = c * d * h - a * f * h := by rat_ring
      have t2 : k * (a * e - b * d) = a * e * k - b * d * k := by rat_ring
      have t3 : a * (e * k - h * f) = a * e * k - a * f * h := by rat_ring
      have t4 : d * (b * k - h * c) = b * d * k - c * d * h := by rat_ring
      rw [t1, t2, t3, t4]
      have hp : ∀ u v w z : Q, (u - v) + (w - z) = (w - v) - (z - u) := by intro u v w z; rat_ring
      exact hp _ _ _ _
    rw [Q.add_assoc, s1, s2, Q.add_comm]
  funext i j
  dsimp [matMul, inv3, matSmul, matId]
  rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
  change M i 0 * ((det M)⁻¹ * adj3 M 0 j) +
      (M i 1 * ((det M)⁻¹ * adj3 M 1 j) + M i 2 * ((det M)⁻¹ * adj3 M 2 j)) =
      if i = j then 1 else 0
  rw [hfac]
  revert j; refine fin3_cases ?_ ?_ ?_ <;> (revert i; refine fin3_cases ?_ ?_ ?_)
  · simp only [↓reduceIte]; apply hdiag; rw [hd]; dsimp [adj3]
    exact hdiag0 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
  · simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    rw [show M 1 0 * adj3 M 0 0 + M 1 1 * adj3 M 1 0 + M 1 2 * adj3 M 2 0 = 0 from
      hzero_a (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2), Q.zero_mul]
  · simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    rw [show M 2 0 * adj3 M 0 0 + M 2 1 * adj3 M 1 0 + M 2 2 * adj3 M 2 0 = 0 from
      hzero_b (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2), Q.zero_mul]
  · simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    rw [show M 0 0 * adj3 M 0 1 + M 0 1 * adj3 M 1 1 + M 0 2 * adj3 M 2 1 = 0 from
      hzero_neg_a (M 0 0) (M 0 1) (M 0 2) (M 2 0) (M 2 1) (M 2 2), Q.zero_mul]
  · simp only [↓reduceIte]; apply hdiag; rw [hd]; dsimp [adj3]
    exact hdiag1 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
  · simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    rw [show M 2 0 * adj3 M 0 1 + M 2 1 * adj3 M 1 1 + M 2 2 * adj3 M 2 1 = 0 from
      hzero_neg_b (M 0 0) (M 0 1) (M 0 2) (M 2 0) (M 2 1) (M 2 2), Q.zero_mul]
  · simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    rw [show M 0 0 * adj3 M 0 2 + M 0 1 * adj3 M 1 2 + M 0 2 * adj3 M 2 2 = 0 from
      hzero_a (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2), Q.zero_mul]
  · simp only [show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    rw [show M 1 0 * adj3 M 0 2 + M 1 1 * adj3 M 1 2 + M 1 2 * adj3 M 2 2 = 0 from
      hzero_b (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2), Q.zero_mul]
  · simp only [↓reduceIte]; apply hdiag; rw [hd]; dsimp [adj3]
    exact hdiag2 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)

theorem inv3_symm {M : Mat 3} (hM : ∀ i j, M i j = M j i) (i j : Fin 3) :
    inv3 M i j = inv3 M j i := by
  dsimp [inv3, matSmul]
  congr 1
  revert j; refine fin3_cases ?_ ?_ ?_ <;> (revert i; refine fin3_cases ?_ ?_ ?_)
  all_goals dsimp [adj3]; try rfl
  all_goals rw [hM 0 1, hM 0 2, hM 1 2]; rat_ring

/-- In `d = 3`, for hinge `(1, 2)` opposite link `(0, 3)`, `((3 - 2)!)^2 H_{12}^2 = s(0, 3) = det(G) P_{12}`
holds identically for EVERY nondegenerate rational tetrahedron `T : SqTable 3`! -/
theorem hinge_content_sq_d3_12 (T : SqTable 3) (hdet : det (gramMat T) ≠ 0) :
    T.s 0 3 = det (gramMat T) * schlafliP (baryGram (inv3 (gramMat T))) 1 2 := by
  have hjac := jacobi_complementary_minor_2x2 (gramMat T) (inv3 (gramMat T))
    (matMul_inv3_right (gramMat T) hdet)
  have h1x1 : det (fun r c : Fin 1 => gramMat T r.succ.succ c.succ.succ) = T.s 0 3 := by
    rw [det_mat1]
    dsimp [gramMat]
    rw [T.diag 3]
    have h2 : T.s 0 3 + T.s 0 3 - 0 = 2 * T.s 0 3 := by rat_ring
    rw [h2, q_two_mul_div_two_eq]
  have hsym : inv3 (gramMat T) 1 0 = inv3 (gramMat T) 0 1 :=
    inv3_symm (gramMat_symm T) 1 0
  have hP : schlafliP (baryGram (inv3 (gramMat T))) 1 2 =
      inv3 (gramMat T) 0 0 * inv3 (gramMat T) 1 1 -
        inv3 (gramMat T) 0 1 * inv3 (gramMat T) 1 0 := by
    change inv3 (gramMat T) 0 0 * inv3 (gramMat T) 1 1 -
        inv3 (gramMat T) 0 1 * inv3 (gramMat T) 0 1 = _
    rw [hsym]
  rw [← h1x1, hP]
  exact hjac

/-- In `d = 4`, for hinge `(1, 2)` opposite triangle `(0, 3, 4)`,
`((4 - 2)!)^2 H_{12}^2 = det(G_{triangle(0, 3, 4)}) = det(G) P_{12}` holds identically
for EVERY invertible rational 4-simplex `T : SqTable 4`! -/
theorem hinge_content_sq_d4_12 (T : SqTable 4) (Ginv : Mat 4)
    (hinv : matMul (gramMat T) Ginv = matId 4)
    (hGinvSym : ∀ i j, Ginv i j = Ginv j i) :
    let tri034 : SqTable 2 := {
      s := fun a b =>
        let idx : Fin 3 → Fin 5 := fun k => match k.val with | 0 => 0 | 1 => 3 | _ => 4
        T.s (idx a) (idx b)
      symm := fun _ _ => T.symm _ _
      diag := fun _ => T.diag _
    }
    det (gramMat tri034) = det (gramMat T) * schlafliP (baryGram Ginv) 1 2 := by
  dsimp only
  have hjac := jacobi_complementary_minor_2x2 (gramMat T) Ginv hinv
  have hsub : (fun r c : Fin 2 => gramMat T r.succ.succ c.succ.succ) =
      gramMat {
        s := fun a b =>
          let idx : Fin 3 → Fin 5 := fun k => match k.val with | 0 => 0 | 1 => 3 | _ => 4
          T.s (idx a) (idx b)
        symm := fun _ _ => T.symm _ _
        diag := fun _ => T.diag _
      } := by
    funext r c
    rcases r with ⟨rv, hrv⟩; rcases c with ⟨cv, hcv⟩
    match rv, cv with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
  have hP : schlafliP (baryGram Ginv) 1 2 =
      Ginv 0 0 * Ginv 1 1 - Ginv 0 1 * Ginv 1 0 := by
    change Ginv 0 0 * Ginv 1 1 - Ginv 0 1 * Ginv 0 1 = _
    rw [hGinvSym 1 0]
  rw [← hsub, hP]
  exact hjac

/-- Bundled algebraic angle-host bridge connecting the rational Schlafli cancellation
`sum_{0 <= i < j <= d} T_{ij} = 0` to `sum_{0 <= i < j <= d} H_{ij} * dTheta_{ij} = 0`
in radian units over any scalar host providing positive square roots and `d(cos theta) = -sin theta * d theta`. -/
structure SchlafliAngleBridge (d : Nat) (B dB : Mat (d + 1)) where
  volFactor : Q
  rtB : Fin (d + 1) → Q
  rtP : Fin (d + 1) → Fin (d + 1) → Q
  dCos : Fin (d + 1) → Fin (d + 1) → Q
  dTheta : Fin (d + 1) → Fin (d + 1) → Q
  hingeContent : Fin (d + 1) → Fin (d + 1) → Q
  rtB_ne : ∀ i, rtB i ≠ 0
  rtB_sq : ∀ i, rtB i * rtB i = B i i
  rtP_ne : ∀ i j, i ≠ j → rtP i j ≠ 0
  dCos_law : ∀ i j, i ≠ j →
    dCos i j = -(dB i j / (rtB i * rtB j)) +
      (B i j / (2 * (rtB i * rtB j))) * (dB i i / B i i + dB j j / B j j)
  chain_rule : ∀ i j, i ≠ j →
    -(rtP i j / (rtB i * rtB j)) * dTheta i j = dCos i j
  hinge_law : ∀ i j, i ≠ j →
    hingeContent i j = volFactor * rtP i j

theorem schlafli_bridge_dTheta {d : Nat} {B dB : Mat (d + 1)}
    (br : SchlafliAngleBridge d B dB) {i j : Fin (d + 1)} (hne : i ≠ j) :
    br.dTheta i j = schlafliT B dB i j / br.rtP i j ∧
    br.hingeContent i j * br.dTheta i j = br.volFactor * schlafliT B dB i j := by
  have hbi : br.rtB i ≠ 0 := br.rtB_ne i
  have hbj : br.rtB j ≠ 0 := br.rtB_ne j
  have hbij : br.rtB i * br.rtB j ≠ 0 := Q.mul_ne_zero hbi hbj
  have hp : br.rtP i j ≠ 0 := br.rtP_ne i j hne
  have hT_eq : br.dCos i j = -(schlafliT B dB i j / (br.rtB i * br.rtB j)) := by
    rw [br.dCos_law i j hne]
    dsimp [schlafliT]
    simp only [Q.div_def]
    rw [Q.inv_mul_rev (2 : Q) (br.rtB i * br.rtB j)]
    have haux : ∀ (u v w a : Q),
        -(u * a) + v * (a * (2 : Q)⁻¹) * w = -((u - v * (2 : Q)⁻¹ * w) * a) := by
      intro u v w a; rat_ring
    exact haux (dB i j) (B i j) (dB i i * (B i i)⁻¹ + dB j j * (B j j)⁻¹) (br.rtB i * br.rtB j)⁻¹
  have hch := br.chain_rule i j hne
  rw [hT_eq] at hch
  have hmul : br.rtP i j * br.dTheta i j = schlafliT B dB i j := by
    have h1 := congrArg (fun x => -(br.rtB i * br.rtB j) * x) hch
    have hL : -(br.rtB i * br.rtB j) * (-(br.rtP i j / (br.rtB i * br.rtB j)) * br.dTheta i j) =
        br.rtP i j * br.dTheta i j := by
      calc -(br.rtB i * br.rtB j) * (-(br.rtP i j / (br.rtB i * br.rtB j)) * br.dTheta i j)
        _ = ((br.rtB i * br.rtB j) * (br.rtP i j / (br.rtB i * br.rtB j))) * br.dTheta i j := by rat_ring
        _ = br.rtP i j * br.dTheta i j := by rw [Q.mul_div_cancel hbij]
    have hR : -(br.rtB i * br.rtB j) * -(schlafliT B dB i j / (br.rtB i * br.rtB j)) =
        schlafliT B dB i j := by
      calc -(br.rtB i * br.rtB j) * -(schlafliT B dB i j / (br.rtB i * br.rtB j))
        _ = (br.rtB i * br.rtB j) * (schlafliT B dB i j / (br.rtB i * br.rtB j)) := by rat_ring
        _ = schlafliT B dB i j := Q.mul_div_cancel hbij
    rw [hL, hR] at h1
    exact h1
  have hdth : br.dTheta i j = schlafliT B dB i j / br.rtP i j := by
    rw [Q.eq_div_iff hp, Q.mul_comm]
    exact hmul
  have hHth : br.hingeContent i j * br.dTheta i j = br.volFactor * schlafliT B dB i j := by
    rw [br.hinge_law i j hne, Q.mul_assoc, hmul]
  exact ⟨hdth, hHth⟩

/-- Geometric Schlafli identity in radian units: from `SchlafliAngleBridge` and the rational
cancellation `sum_{i < j} T_{ij} = 0`, `sum_{0 <= i < j <= d} H_{ij} dTheta_{ij} = 0`. -/
theorem schlafli_geometric_sum_zero {d : Nat} {B dB : Mat (d + 1)}
    (hBsym : ∀ i j, B i j = B j i) (hdBsym : ∀ i j, dB i j = dB j i)
    (hBrow : ∀ i, sumFin (d + 1) (fun j => B i j) = 0)
    (hdBrow : ∀ i, sumFin (d + 1) (fun j => dB i j) = 0)
    (br : SchlafliAngleBridge d B dB) :
    sumUpper (d + 1) (fun i j => br.hingeContent i j * br.dTheta i j) = 0 := by
  have hBdiag : ∀ i, B i i ≠ 0 := by
    intro i
    rw [← br.rtB_sq i]
    exact Q.mul_ne_zero (br.rtB_ne i) (br.rtB_ne i)
  have hupper_congr : ∀ {n : Nat} (f g : Fin n → Fin n → Q),
      (∀ i j, i ≠ j → f i j = g i j) → sumUpper n f = sumUpper n g := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro f g hfg
      dsimp [sumUpper]
      rw [sumFin_congr (fun j => hfg 0 j.succ (Fin.succ_ne_zero j).symm)]
      rw [ih (fun i j => f i.succ j.succ) (fun i j => g i.succ j.succ)
        (fun i j hne => hfg i.succ j.succ (fun hs => hne (Fin.succ_inj.mp hs)))]
  have hupper_mul : ∀ {n : Nat} (c : Q) (f : Fin n → Fin n → Q),
      sumUpper n (fun i j => c * f i j) = c * sumUpper n f := by
    intro n
    induction n with
    | zero => intro c _; dsimp [sumUpper]; rat_ring
    | succ n ih =>
      intro c f
      dsimp [sumUpper]
      rw [sumFin_mul_left, ih c (fun i j => f i.succ j.succ)]
      rat_ring
  rw [hupper_congr _ (fun i j => br.volFactor * schlafliT B dB i j)
    (fun i j hne => (schlafli_bridge_dTheta br hne).2)]
  rw [hupper_mul, schlafli_upper_sum_zero B dB hBsym hdBsym hBrow hdBrow hBdiag, Q.mul_zero]

/-! ## 6. Exact Stellar Regge Stiffness Fixture (`K = (1/4) 1 1^T`, `DER-15011`) -/

/-- Outer vertices of the regular tetrahedron `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`. -/
def outerVert (i : Fin 4) : Q × Q × Q :=
  match i.val with
  | 0 => (1, 1, 1)
  | 1 => (1, -1, -1)
  | 2 => (-1, 1, -1)
  | _ => (-1, -1, 1)

def dot3 (u v : Q × Q × Q) : Q :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def sqDist3 (u v : Q × Q × Q) : Q :=
  (u.1 - v.1) * (u.1 - v.1) + (u.2.1 - v.2.1) * (u.2.1 - v.2.1) +
    (u.2.2 - v.2.2) * (u.2.2 - v.2.2)

theorem stellar_outer_geometry :
    (∀ i : Fin 4, sqDist3 (0, 0, 0) (outerVert i) = 3) ∧
    (∀ i j : Fin 4, i ≠ j → sqDist3 (outerVert i) (outerVert j) = 8) := by
  constructor
  · exact fin4_cases (by decide) (by decide) (by decide) (by decide)
  · intro i; revert i
    refine fin4_cases ?_ ?_ ?_ ?_ <;> (intro j; revert j; refine fin4_cases ?_ ?_ ?_ ?_)
    all_goals intro hne
    all_goals first | exact (hne rfl).elim | decide

/-- Base sub-tetrahedron `sigma_a`: vertex `0` is the origin `(0, 0, 0)` with
internal squared links `3` and outer squared links `8`. -/
def stellarSubTet : SqTable 3 where
  s i j := if i = j then 0 else if i = 0 ∨ j = 0 then 3 else 8
  symm i j := by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', Or.comm]
  diag i := by simp

/-- Internal squared-link tangent on a sub-tetrahedron `(s_p, s_q, s_r)` with fixed outer links `8`. -/
def stellarSubJet (dp dq dr : Q) : SqJet 3 where
  ds i j :=
    if i = 0 then
      match j.val with | 0 => 0 | 1 => dp | 2 => dq | _ => dr
    else if j = 0 then
      match i.val with | 0 => 0 | 1 => dp | 2 => dq | _ => dr
    else 0
  symm i j := by
    revert j; refine fin4_cases ?_ ?_ ?_ ?_ <;> (revert i; refine fin4_cases ?_ ?_ ?_ ?_) <;> rfl
  diag i := by
    revert i; refine fin4_cases ?_ ?_ ?_ ?_ <;> rfl

theorem stellarSubTet_inv3 :
    det (gramMat stellarSubTet) = 16 ∧
    inv3 (gramMat stellarSubTet) = (fun i j : Fin 3 => if i = j then 1 / 2 else 1 / 4) := by
  have hdet : det (gramMat stellarSubTet) = 16 := by rw [det_mat3]; decide
  refine ⟨hdet, ?_⟩
  funext i j
  dsimp [inv3, matSmul]
  rw [hdet]
  revert j; refine fin3_cases ?_ ?_ ?_ <;> (revert i; refine fin3_cases ?_ ?_ ?_) <;> decide

theorem stellarSubTet_gram_inv_and_P :
    det (gramMat stellarSubTet) = 16 ∧
    schlafliP (baryGram (inv3 (gramMat stellarSubTet))) 2 3 = 3 / 16 ∧
    det (gramMat stellarSubTet) * schlafliP (baryGram (inv3 (gramMat stellarSubTet))) 2 3 = 3 := by
  rcases stellarSubTet_inv3 with ⟨hdet, hinv⟩
  rw [hdet, hinv]
  refine ⟨rfl, by decide, by decide⟩

/-- For any internal squared-link variation `(dp, dq, dr)` on a sub-tetrahedron `(0, p, q, r)`
with outer links fixed at `8`, the exact rational Schlafli summand `T_{23}` at internal link `(0, p)`
equals `-(2 * dp + 3 * dq + 3 * dr) / 16`. -/
theorem stellarSubTet_T23 (dp dq dr : Q) :
    let G := gramMat stellarSubTet
    let Ginv := inv3 G
    let B := baryGram Ginv
    let dB := dBaryGram Ginv (dGramMat (stellarSubJet dp dq dr))
    schlafliT B dB 2 3 = -(2 * dp + 3 * dq + 3 * dr) / 16 := by
  dsimp only
  rw [stellarSubTet_inv3.2]
  let A : Mat 3 := fun i j => if i = j then 1 / 2 else 1 / 4
  have hA00 : A 0 0 = 1 / 2 := rfl
  have hA11 : A 1 1 = 1 / 2 := rfl
  have hA22 : A 2 2 = 1 / 2 := rfl
  have hA01 : A 0 1 = 1 / 4 := by decide
  have hA02 : A 0 2 = 1 / 4 := by decide
  have hA10 : A 1 0 = 1 / 4 := by decide
  have hA12 : A 1 2 = 1 / 4 := by decide
  have hA20 : A 2 0 = 1 / 4 := by decide
  have hA21 : A 2 1 = 1 / 4 := by decide
  let dG : Mat 3 := dGramMat (stellarSubJet dp dq dr)
  have hdG : ∀ r c : Fin 3,
      dG r c = ((match r.val with | 0 => dp | 1 => dq | _ => dr) +
                (match c.val with | 0 => dp | 1 => dq | _ => dr)) / 2 := by
    intro r; revert r; refine fin3_cases ?_ ?_ ?_ <;> (intro c; revert c; refine fin3_cases ?_ ?_ ?_)
    all_goals dsimp [dG, dGramMat, stellarSubJet]; rat_ring
  have h8 : (8 : Q) ≠ 0 := by decide
  have h8_14 : (8 : Q) * ((1 / 2 : Q) * (2 : Q)⁻¹) = 2 := by decide
  have h8_18 : (8 : Q) * ((1 / 4 : Q) * (2 : Q)⁻¹) = 1 := by decide
  have hhl : ∀ (x y z : Q),
      ((1 / 2 : Q) * (x / 2) + ((1 / 4 : Q) * (y / 2) + (1 / 4 : Q) * (z / 2))) * 8 =
        2 * x + y + z := by
    intro x y z
    rw [Q.div_def x 2, Q.div_def y 2, Q.div_def z 2]
    have h1 : ∀ a b c u v w : Q,
        (a * (u * c) + (b * (v * c) + b * (w * c))) * 8 =
          (8 * (a * c)) * u + (8 * (b * c)) * (v + w) := by
      intro a b c u v w
      rw [Q.add_mul, Q.add_mul]
      have t1 : a * (u * c) * 8 = (8 * (a * c)) * u := by rat_ring
      have t2 : b * (v * c) * 8 = (8 * (b * c)) * v := by rat_ring
      have t3 : b * (w * c) * 8 = (8 * (b * c)) * w := by rat_ring
      rw [t1, t2, t3, ← Q.mul_add]
    rw [h1 (1 / 2) (1 / 4) (2 : Q)⁻¹ x y z, h8_14, h8_18, Q.one_mul, ← Q.add_assoc]
  have hhr : ∀ (x y z : Q),
      ((1 / 4 : Q) * (x / 2) + ((1 / 2 : Q) * (y / 2) + (1 / 4 : Q) * (z / 2))) * 8 =
        x + 2 * y + z := by
    intro x y z
    have hcomm : (1 / 4 : Q) * (x / 2) + ((1 / 2 : Q) * (y / 2) + (1 / 4 : Q) * (z / 2)) =
        (1 / 2 : Q) * (y / 2) + ((1 / 4 : Q) * (x / 2) + (1 / 4 : Q) * (z / 2)) := by
      have hsw : ∀ u v w : Q, u + (v + w) = v + (u + w) := by intro u v w; rat_ring
      exact hsw _ _ _
    rw [hcomm, hhl y x z]
    rat_ring
  have hhb : ∀ (x y z : Q),
      ((1 / 4 : Q) * (x / 2) + ((1 / 4 : Q) * (y / 2) + (1 / 2 : Q) * (z / 2))) * 8 =
        x + y + 2 * z := by
    intro x y z
    have hcomm : (1 / 4 : Q) * (x / 2) + ((1 / 4 : Q) * (y / 2) + (1 / 2 : Q) * (z / 2)) =
        (1 / 2 : Q) * (z / 2) + ((1 / 4 : Q) * (x / 2) + (1 / 4 : Q) * (y / 2)) := by
      have hsw : ∀ u v w : Q, u + (v + w) = w + (u + v) := by intro u v w; rat_ring
      exact hsw _ _ _
    rw [hcomm, hhl z x y]
    rat_ring
  have hv0 : (0 : Fin 3).val = 0 := rfl
  have hv1 : (1 : Fin 3).val = 1 := rfl
  have hv2 : (2 : Fin 3).val = 2 := rfl
  have h4eq : (4 : Q) = 2 + 2 := by decide
  have hAD : ∀ (r c : Fin 3),
      matMul A dG r c =
        ((match r.val with | 0 => dp | 1 => dq | _ => dr) +
          (dp + dq + dr) +
          4 * (match c.val with | 0 => dp | 1 => dq | _ => dr)) / 8 := by
    intro r; revert r; refine fin3_cases ?_ ?_ ?_ <;> (intro c; revert c; refine fin3_cases ?_ ?_ ?_)
    all_goals
      dsimp [matMul]
      rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
      change A _ 0 * dG 0 _ + (A _ 1 * dG 1 _ + A _ 2 * dG 2 _) = _
      rw [hdG, hdG, hdG]
      try rw [hA00]
      try rw [hA11]
      try rw [hA22]
      try rw [hA01]
      try rw [hA02]
      try rw [hA10]
      try rw [hA12]
      try rw [hA20]
      try rw [hA21]
      rw [Q.eq_div_iff h8]
      first | rw [hhl] | rw [hhr] | rw [hhb]
      simp only [hv0, hv1, hv2]
      rw [h4eq]
      rat_ring
  have h32_16 : (32 : Q) * ((8 : Q)⁻¹ * (1 / 2 : Q)) = 2 := by decide
  have h32_32 : (32 : Q) * ((8 : Q)⁻¹ * (1 / 4 : Q)) = 1 := by decide
  have hcomb1 : ∀ (x y z : Q),
      4 * ((x / 8 * (1 / 2 : Q) + (y / 8 * (1 / 4 : Q) + z / 8 * (1 / 4 : Q))) * 8) =
        2 * x + y + z := by
    intro x y z
    rw [Q.div_def x 8, Q.div_def y 8, Q.div_def z 8]
    have h48 : (4 : Q) * 8 = 32 := by decide
    have h1 : ∀ a b c u v w : Q,
        4 * ((u * c * a + (v * c * b + w * c * b)) * 8) =
          (32 * (c * a)) * u + (32 * (c * b)) * (v + w) := by
      intro a b c u v w
      rw [Q.add_mul, Q.add_mul, Q.mul_add, Q.mul_add]
      have t1 : 4 * (u * c * a * 8) = ((4 * 8) * (c * a)) * u := by rat_ring
      have t2 : 4 * (v * c * b * 8) = ((4 * 8) * (c * b)) * v := by rat_ring
      have t3 : 4 * (w * c * b * 8) = ((4 * 8) * (c * b)) * w := by rat_ring
      rw [t1, t2, t3, h48, ← Q.mul_add]
    rw [h1 (1 / 2) (1 / 4) (8 : Q)⁻¹ x y z, h32_16, h32_32, Q.one_mul, ← Q.add_assoc]
  have hcomb2 : ∀ (x y z : Q),
      4 * ((x / 8 * (1 / 4 : Q) + (y / 8 * (1 / 2 : Q) + z / 8 * (1 / 4 : Q))) * 8) =
        x + 2 * y + z := by
    intro x y z
    have hcomm : x / 8 * (1 / 4 : Q) + (y / 8 * (1 / 2 : Q) + z / 8 * (1 / 4 : Q)) =
        y / 8 * (1 / 2 : Q) + (x / 8 * (1 / 4 : Q) + z / 8 * (1 / 4 : Q)) := by
      have hsw : ∀ u v w : Q, u + (v + w) = v + (u + w) := by intro u v w; rat_ring
      exact hsw _ _ _
    rw [hcomm, hcomb1 y x z]
    rat_ring
  have hcomb3 : ∀ (x y z : Q),
      4 * ((x / 8 * (1 / 4 : Q) + (y / 8 * (1 / 4 : Q) + z / 8 * (1 / 2 : Q))) * 8) =
        x + y + 2 * z := by
    intro x y z
    have hcomm : x / 8 * (1 / 4 : Q) + (y / 8 * (1 / 4 : Q) + z / 8 * (1 / 2 : Q)) =
        z / 8 * (1 / 2 : Q) + (x / 8 * (1 / 4 : Q) + y / 8 * (1 / 4 : Q)) := by
      have hsw : ∀ u v w : Q, u + (v + w) = w + (u + v) := by intro u v w; rat_ring
      exact hsw _ _ _
    rw [hcomm, hcomb1 z x y]
    rat_ring
  have hADA : ∀ (r c : Fin 3),
      matMul (matMul A dG) A r c =
        ((match r.val with | 0 => dp | 1 => dq | _ => dr) +
         (match c.val with | 0 => dp | 1 => dq | _ => dr) +
         2 * (dp + dq + dr)) / 8 := by
    have hg : ∀ (u a b c : Q),
        2 * (u + (a + b + c) + 4 * a) + (u + (a + b + c) + 4 * b) + (u + (a + b + c) + 4 * c) =
          4 * (u + a + 2 * (a + b + c)) := by
      intro u a b c
      have hstep1 : 2 * (u + (a + b + c) + 4 * a) + (u + (a + b + c) + 4 * b) + (u + (a + b + c) + 4 * c) =
          4 * u + 4 * (a + b + c) + (8 * a + 4 * b + 4 * c) := by
        have h8e : (8 : Q) = 2 * 4 := by decide
        have h41 : (4 : Q) = 2 + 1 + 1 := by decide
        have hs : ∀ x y p q r : Q,
            2 * (x + y + 4 * p) + (x + y + 4 * q) + (x + y + 4 * r) =
              4 * x + 4 * y + (8 * p + 4 * q + 4 * r) := by
          intro x y p q r
          have h1 : ∀ t1 t2 : Q, 2 * (t1 + t2) = 2 * t1 + 2 * t2 := Q.mul_add 2
          rw [h1, h1]
          have h4x : 4 * x = 2 * x + x + x := by rw [h41]; rat_ring
          have h4y : 4 * y = 2 * y + y + y := by rw [h41]; rat_ring
          have h8p : 8 * p = 2 * (4 * p) := by rw [h8e, Q.mul_assoc]
          rw [h4x, h4y, h8p]
          have hre : ∀ x1 x2 y1 y2 z1 z2 z3 : Q,
              (x1 + y1 + z1) + (x2 + y2 + z2) + (x2 + y2 + z3) =
                (x1 + x2 + x2) + (y1 + y2 + y2) + (z1 + z2 + z3) := by
            intro x1 x2 y1 y2 z1 z2 z3
            have p1 : (x1 + y1 + z1) + (x2 + y2 + z2) = (x1 + x2) + (y1 + y2) + (z1 + z2) := by rat_ring
            rw [p1]
            have p2 : ∀ a1 a2 b1 b2 c1 c2 : Q, (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2) := by
              intro a1 a2 b1 b2 c1 c2; rat_ring
            exact p2 (x1 + x2) x2 (y1 + y2) y2 (z1 + z2) z3
          exact hre (2 * x) x (2 * y) y (2 * (4 * p)) (4 * q) (4 * r)
        exact hs u (a + b + c) a b c
      have hstep2 : 8 * a + 4 * b + 4 * c = 4 * a + 4 * (a + b + c) := by
        have h8e : (8 : Q) = 4 + 4 := by decide
        rw [h8e]; rat_ring
      have hstep3 : 4 * u + 4 * (a + b + c) + (4 * a + 4 * (a + b + c)) =
          4 * (u + a + 2 * (a + b + c)) := by
        have h2a : ∀ x y z : Q, 4 * x + 4 * z + (4 * y + 4 * z) = 4 * (x + y + 2 * z) := by
          intro x y z; rat_ring
        exact h2a u a (a + b + c)
      rw [hstep1, hstep2, hstep3]
    have hg2 : ∀ (u a b c : Q),
        (u + (a + b + c) + 4 * a) + 2 * (u + (a + b + c) + 4 * b) + (u + (a + b + c) + 4 * c) =
          4 * (u + b + 2 * (a + b + c)) := by
      intro u a b c
      have hcomm : a + b + c = b + a + c := by rat_ring
      rw [hcomm]
      have hsw : ∀ x y z : Q, x + 2 * y + z = 2 * y + x + z := by intro x y z; rat_ring
      rw [hsw]
      exact hg u b a c
    have hg3 : ∀ (u a b c : Q),
        (u + (a + b + c) + 4 * a) + (u + (a + b + c) + 4 * b) + 2 * (u + (a + b + c) + 4 * c) =
          4 * (u + c + 2 * (a + b + c)) := by
      intro u a b c
      have hcomm : a + b + c = c + a + b := by rat_ring
      rw [hcomm]
      have hsw : ∀ x y z : Q, x + y + 2 * z = 2 * z + x + y := by intro x y z; rat_ring
      rw [hsw]
      exact hg u c a b
    intro r; revert r; refine fin3_cases ?_ ?_ ?_ <;> (intro c; revert c; refine fin3_cases ?_ ?_ ?_)
    all_goals
      change sumFin 3 (fun k => matMul A dG _ k * A k _) = _
      rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
      change matMul A dG _ 0 * A 0 _ + (matMul A dG _ 1 * A 1 _ + matMul A dG _ 2 * A 2 _) = _
      rw [hAD, hAD, hAD]
      try rw [hA00]
      try rw [hA11]
      try rw [hA22]
      try rw [hA01]
      try rw [hA02]
      try rw [hA10]
      try rw [hA12]
      try rw [hA20]
      try rw [hA21]
      rw [Q.eq_div_iff h8]
      apply q_mul_left_cancel q_four_ne_zero
      first | rw [hcomb1] | rw [hcomb2] | rw [hcomb3]
      simp only [hv0, hv1, hv2]
      first | exact hg _ dp dq dr | exact hg2 _ dp dq dr | exact hg3 _ dp dq dr
  -- Now evaluate schlafliT B dB 2 3 = dB 2 3 - (B 2 3 / 2) * (dB 2 2 / B 2 2 + dB 3 3 / B 3 3)
  dsimp [schlafliT, baryGram, dBaryGram, dGinv, matNeg]
  change -(matMul (matMul A dG) A 1 2) -
      (A 1 2 / 2) * (-(matMul (matMul A dG) A 1 1) / A 1 1 + -(matMul (matMul A dG) A 2 2) / A 2 2) =
      -(2 * dp + 3 * dq + 3 * dr) / 16
  rw [hADA 1 2, hADA 1 1, hADA 2 2, hA12, hA11, hA22]
  have h16 : (16 : Q) ≠ 0 := by decide
  rw [Q.eq_div_iff h16]
  have hc1 : (1 / 4 : Q) / 2 = 1 / 8 := by decide
  have hc2 : ∀ x : Q, -(x / 8) / (1 / 2) = -(x / 4) := by
    intro x
    have h82 : (8 : Q)⁻¹ * (1 * (2 : Q)⁻¹)⁻¹ = (4 : Q)⁻¹ := by decide
    rw [Q.div_def (-(x / 8)) (1 / 2), Q.div_def x 8, Q.div_def 1 2, Q.neg_mul, Q.mul_assoc, h82, Q.div_def x 4]
  rw [hc1, hc2, hc2]
  have h168 : (16 : Q) * (8 : Q)⁻¹ = 2 := by decide
  have h1632 : (16 : Q) * ((8 : Q)⁻¹ * (4 : Q)⁻¹) = (2 : Q)⁻¹ := by decide
  have h2eq : ∀ a b c : Q,
      (-(a / 8) - (1 / 8) * (-(b / 4) + -(c / 4))) * 16 = -(2 * a) + (b + c) / 2 := by
    intro a b c
    simp only [Q.div_def]
    have h1 : ∀ u v w k1 k2 : Q,
        (-(u * k1) - 1 * k1 * (-(v * k2) + -(w * k2))) * 16 =
          -((16 * k1) * u) + (16 * (k1 * k2)) * (v + w) := by
      intro u v w k1 k2
      rw [Q.sub_mul, Q.one_mul]
      have t1 : -(u * k1) * 16 = -((16 * k1) * u) := by rat_ring
      have t2 : -(k1 * (-(v * k2) + -(w * k2)) * 16) = (16 * (k1 * k2)) * (v + w) := by
        rw [Q.mul_add, Q.mul_neg, Q.mul_neg, Q.add_mul, Q.neg_mul, Q.neg_mul, Q.neg_add, Q.neg_neg, Q.neg_neg]
        have s1 : k1 * (v * k2) * 16 = (16 * (k1 * k2)) * v := by rat_ring
        have s2 : k1 * (w * k2) * 16 = (16 * (k1 * k2)) * w := by rat_ring
        rw [s1, s2, ← Q.mul_add]
      rw [Q.sub_eq_add_neg, t1, t2]
    rw [h1 a b c (8 : Q)⁻¹ (4 : Q)⁻¹, h168, h1632, Q.mul_comm (2 : Q)⁻¹ (b + c)]
  rw [h2eq]
  apply q_mul_left_cancel q_two_ne_zero
  rw [Q.mul_add, q_two_mul_div_two]
  have hfin : ∀ (p q r s : Q), s = p + q + r →
      2 * -(2 * (q + r + 2 * s)) + ((q + q + 2 * s) + (r + r + 2 * s)) =
        2 * -(2 * p + 3 * q + 3 * r) := by
    intro p q r s hs
    have hL : 2 * -(2 * (q + r + 2 * s)) + ((q + q + 2 * s) + (r + r + 2 * s)) =
        -(2 * (q + r + 2 * s)) := by
      have hmid : (q + q + 2 * s) + (r + r + 2 * s) = 2 * (q + r + 2 * s) := by rat_ring
      rw [hmid]
      have h2x : ∀ x : Q, 2 * -x + x = -x := by intro x; rat_ring
      exact h2x (2 * (q + r + 2 * s))
    rw [hL, hs]
    have h3 : (3 : Q) = 1 + 2 := by decide
    have hR : 2 * (q + r + 2 * (p + q + r)) = 2 * (2 * p + 3 * q + 3 * r) := by
      congr 1
      rw [h3]
      rat_ring
    rw [Q.mul_neg, hR]
  exact hfin dp dq dr (dp + dq + dr) rfl

/-- Total internal Schlafli summand around internal link `i : Fin 4`, summed across the `3`
sub-tetrahedra sharing link `i`, under variation `ds : Fin 4 → Q`. -/
def stellarLinkTSum (i : Fin 4) (ds : Fin 4 → Q) : Q :=
  let G := gramMat stellarSubTet
  let Ginv := inv3 G
  let B := baryGram Ginv
  let Tof := fun a b c => schlafliT B (dBaryGram Ginv (dGramMat (stellarSubJet a b c))) 2 3
  match i.val with
  | 0 => Tof (ds 0) (ds 1) (ds 2) + Tof (ds 0) (ds 1) (ds 3) + Tof (ds 0) (ds 2) (ds 3)
  | 1 => Tof (ds 1) (ds 0) (ds 2) + Tof (ds 1) (ds 0) (ds 3) + Tof (ds 1) (ds 2) (ds 3)
  | 2 => Tof (ds 2) (ds 0) (ds 1) + Tof (ds 2) (ds 0) (ds 3) + Tof (ds 2) (ds 1) (ds 3)
  | _ => Tof (ds 3) (ds 0) (ds 1) + Tof (ds 3) (ds 0) (ds 2) + Tof (ds 3) (ds 1) (ds 2)

theorem stellarLinkTSum_eq (i : Fin 4) (ds : Fin 4 → Q) :
    stellarLinkTSum i ds = -(3 / 8) * (ds 0 + ds 1 + ds 2 + ds 3) := by
  have hsum : ∀ x0 x1 x2 x3 : Q,
      -(2 * x0 + 3 * x1 + 3 * x2) / 16 + -(2 * x0 + 3 * x1 + 3 * x3) / 16 +
        -(2 * x0 + 3 * x2 + 3 * x3) / 16 = -(3 / 8) * (x0 + x1 + x2 + x3) := by
    intro x0 x1 x2 x3
    rw [Q.add_div, Q.add_div]
    have h16 : (16 : Q) ≠ 0 := by decide
    rw [Q.div_eq_iff h16]
    have h168 : -(3 / 8 : Q) * 16 = -6 := by decide
    have h222 : (2 : Q) + 2 + 2 = 6 := by decide
    have h33 : (3 : Q) + 3 = 6 := by decide
    have hsum6 : (2 * x0 + 3 * x1 + 3 * x2) + (2 * x0 + 3 * x1 + 3 * x3) + (2 * x0 + 3 * x2 + 3 * x3) =
        6 * (x0 + x1 + x2 + x3) := by
      have hre : ∀ a0 a1 a2 a3 : Q,
          (a0 + a1 + a2) + (a0 + a1 + a3) + (a0 + a2 + a3) =
            (a0 + a0 + a0) + ((a1 + a1) + ((a2 + a2) + (a3 + a3))) := by
        intro a0 a1 a2 a3
        have s1 : (a0 + a1 + a2) + (a0 + a1 + a3) = (a0 + a0) + (a1 + a1) + (a2 + a3) := by rat_ring
        rw [s1]
        have s2 : ((a0 + a0) + (a1 + a1) + (a2 + a3)) + (a0 + a2 + a3) =
            (a0 + a0 + a0) + ((a1 + a1) + ((a2 + a2) + (a3 + a3))) := by
          have t1 : ∀ u v w a b c : Q, (u + v + (b + c)) + (a + b + c) = (u + a) + (v + ((b + b) + (c + c))) := by
            intro u v w a b c; rat_ring
          exact t1 (a0 + a0) (a1 + a1) 0 a0 a2 a3
        exact s2
      rw [hre (2 * x0) (3 * x1) (3 * x2) (3 * x3)]
      have t0 : 2 * x0 + 2 * x0 + 2 * x0 = 6 * x0 := by
        rw [← Q.add_mul, ← Q.add_mul, h222]
      have t1 : 3 * x1 + 3 * x1 = 6 * x1 := by rw [← Q.add_mul, h33]
      have t2 : 3 * x2 + 3 * x2 = 6 * x2 := by rw [← Q.add_mul, h33]
      have t3 : 3 * x3 + 3 * x3 = 6 * x3 := by rw [← Q.add_mul, h33]
      rw [t0, t1, t2, t3]
      have hfac : ∀ u v w z : Q, 6 * u + (6 * v + (6 * w + 6 * z)) = 6 * (u + v + w + z) := by
        intro u v w z
        rw [← Q.mul_add, ← Q.mul_add, ← Q.mul_add, Q.add_assoc, Q.add_assoc]
      exact hfac x0 x1 x2 x3
    calc -(2 * x0 + 3 * x1 + 3 * x2) + -(2 * x0 + 3 * x1 + 3 * x3) + -(2 * x0 + 3 * x2 + 3 * x3)
      _ = -((2 * x0 + 3 * x1 + 3 * x2) + (2 * x0 + 3 * x1 + 3 * x3) + (2 * x0 + 3 * x2 + 3 * x3)) := by
        rw [← Q.neg_add, ← Q.neg_add]
      _ = -(6 * (x0 + x1 + x2 + x3)) := by rw [hsum6]
      _ = (-(3 / 8) * 16) * (x0 + x1 + x2 + x3) := by rw [h168, Q.neg_mul]
      _ = -(3 / 8) * (x0 + x1 + x2 + x3) * 16 := by rat_ring
  revert i
  refine fin4_cases ?_ ?_ ?_ ?_
  · change schlafliT _ _ 2 3 + schlafliT _ _ 2 3 + schlafliT _ _ 2 3 = _
    rw [stellarSubTet_T23, stellarSubTet_T23, stellarSubTet_T23, hsum]
  · change schlafliT _ _ 2 3 + schlafliT _ _ 2 3 + schlafliT _ _ 2 3 = _
    rw [stellarSubTet_T23, stellarSubTet_T23, stellarSubTet_T23, hsum]
    congr 1; rat_ring
  · change schlafliT _ _ 2 3 + schlafliT _ _ 2 3 + schlafliT _ _ 2 3 = _
    rw [stellarSubTet_T23, stellarSubTet_T23, stellarSubTet_T23, hsum]
    congr 1; rat_ring
  · change schlafliT _ _ 2 3 + schlafliT _ _ 2 3 + schlafliT _ _ 2 3 = _
    rw [stellarSubTet_T23, stellarSubTet_T23, stellarSubTet_T23, hsum]
    congr 1; rat_ring

/-- Non-vacuous cancellation of `sqrt 3` in `QuadExt 3` between `1 / (2 * r)` and `4 / r`:
for every `r : QuadExt 3` with `r * r = 3` (non-vacuously inhabited by `QuadExt.qrad 3`,
see `stellar_radical_cancellation_qrad3`), `quadInv (2 * r)` and `quadInv r` both succeed
with `Except.ok u1`, `Except.ok u2`, and `-u1 * (4 * u2) = -(2 / 3)` in `QuadExt 3`. -/
theorem stellar_radical_cancellation (r : QuadExt 3) (hr : QuadExt.qmul r r = QuadExt.ofQ 3 3) :
    ∃ u1 u2 : QuadExt 3,
      QuadExt.quadInv (QuadExt.qmul (QuadExt.ofQ 3 2) r) = Except.ok u1 ∧
      QuadExt.quadInv r = Except.ok u2 ∧
      QuadExt.qneg (QuadExt.qmul u1 (QuadExt.qmul (QuadExt.ofQ 3 4) u2)) =
        QuadExt.ofQ 3 (-(2 / 3)) := by
  have hnr_sq : QuadExt.qnorm r * QuadExt.qnorm r = 9 := by
    rw [← QuadExt.qnorm_mul, hr]
    decide
  have hnr : QuadExt.qnorm r ≠ 0 := by
    intro h0
    rw [h0, Q.zero_mul] at hnr_sq
    exact (by decide : (0 : Q) ≠ 9) hnr_sq
  have hn2r : QuadExt.qnorm (QuadExt.qmul (QuadExt.ofQ 3 2) r) ≠ 0 := by
    rw [QuadExt.qnorm_mul]
    exact Q.mul_ne_zero (by decide : QuadExt.qnorm (QuadExt.ofQ 3 2) ≠ 0) hnr
  let r2 := QuadExt.qmul (QuadExt.ofQ 3 2) r
  let u1 : QuadExt 3 := ⟨r2.re / QuadExt.qnorm r2, -r2.im / QuadExt.qnorm r2⟩
  let u2 : QuadExt 3 := ⟨r.re / QuadExt.qnorm r, -r.im / QuadExt.qnorm r⟩
  have hu1 : QuadExt.quadInv r2 = Except.ok u1 := by
    unfold QuadExt.quadInv
    dsimp only
    rw [if_neg hn2r]
  have hu2 : QuadExt.quadInv r = Except.ok u2 := by
    unfold QuadExt.quadInv
    dsimp only
    rw [if_neg hnr]
  have hm1 : QuadExt.qmul r2 u1 = QuadExt.qone 3 := (QuadExt.quadInv_mul_cancel hu1).1
  have hm2 : QuadExt.qmul r u2 = QuadExt.qone 3 := (QuadExt.quadInv_mul_cancel hu2).1
  let prod := QuadExt.qmul u1 (QuadExt.qmul (QuadExt.ofQ 3 4) u2)
  have h6 : QuadExt.qmul (QuadExt.ofQ 3 6) prod = QuadExt.ofQ 3 4 := by
    have h6eq : QuadExt.ofQ 3 6 = QuadExt.qmul r2 r := by
      dsimp [r2]
      rw [QuadExt.qmul_assoc, hr]
      apply QuadExt.ext <;> decide
    have h1mul : ∀ x : QuadExt 3, QuadExt.qmul x (QuadExt.qone 3) = x := by
      intro x; apply QuadExt.ext <;> simp only [QuadExt.qmul, QuadExt.qone] <;> rat_ring
    have hswap : ∀ a b c d : QuadExt 3,
        QuadExt.qmul (QuadExt.qmul a b) (QuadExt.qmul c d) =
          QuadExt.qmul (QuadExt.qmul a c) (QuadExt.qmul b d) := by
      intro a b c d
      rw [QuadExt.qmul_assoc a b, ← QuadExt.qmul_assoc b c d, QuadExt.qmul_comm b c,
        QuadExt.qmul_assoc c b d, ← QuadExt.qmul_assoc a c]
    calc QuadExt.qmul (QuadExt.ofQ 3 6) prod
      _ = QuadExt.qmul (QuadExt.qmul r2 r) (QuadExt.qmul u1 (QuadExt.qmul (QuadExt.ofQ 3 4) u2)) := by
        rw [h6eq]
      _ = QuadExt.qmul (QuadExt.qmul r2 u1) (QuadExt.qmul r (QuadExt.qmul u2 (QuadExt.ofQ 3 4))) := by
        rw [QuadExt.qmul_comm (QuadExt.ofQ 3 4) u2]
        exact hswap r2 r u1 (QuadExt.qmul u2 (QuadExt.ofQ 3 4))
      _ = QuadExt.qmul (QuadExt.qmul (QuadExt.qmul r2 u1) (QuadExt.qmul r u2)) (QuadExt.ofQ 3 4) := by
        rw [← QuadExt.qmul_assoc r u2 (QuadExt.ofQ 3 4), ← QuadExt.qmul_assoc]
      _ = QuadExt.qmul (QuadExt.qmul (QuadExt.qone 3) (QuadExt.qone 3)) (QuadExt.ofQ 3 4) := by
        rw [hm1, hm2]
      _ = QuadExt.ofQ 3 4 := by
        rw [h1mul, QuadExt.qmul_comm, h1mul]
  have hre6 : 6 * prod.re = 4 := by
    have h := congrArg QuadExt.re h6
    simp only [QuadExt.qmul, QuadExt.ofQ, Q.mul_zero, Q.zero_mul, Q.add_zero] at h
    exact h
  have him6 : 6 * prod.im = 0 := by
    have h := congrArg QuadExt.im h6
    simp only [QuadExt.qmul, QuadExt.ofQ, Q.mul_zero, Q.zero_mul, Q.add_zero] at h
    exact h
  have h6ne : (6 : Q) ≠ 0 := by decide
  have hre : prod.re = 2 / 3 := by
    apply q_mul_left_cancel h6ne
    rw [hre6]; decide
  have him : prod.im = 0 := by
    apply q_mul_left_cancel h6ne
    rw [him6, Q.mul_zero]
  refine ⟨u1, u2, hu1, hu2, ?_⟩
  apply QuadExt.ext
  · change -prod.re = -(2 / 3)
    rw [hre]
  · change -prod.im = 0
    rw [him, Q.neg_zero]

/-- Explicit non-vacuity witness for `stellar_radical_cancellation` at `r = QuadExt.qrad 3`
(`r^2 = 3`, `qnorm (2 * r) = -12 != 0`, `qnorm r = -3 != 0`). -/
theorem stellar_radical_cancellation_qrad3 :
    QuadExt.qmul (QuadExt.qrad 3) (QuadExt.qrad 3) = QuadExt.ofQ 3 3 ∧
    QuadExt.quadInv (QuadExt.qmul (QuadExt.ofQ 3 2) (QuadExt.qrad 3)) = Except.ok ⟨0, 1 / 6⟩ ∧
    QuadExt.quadInv (QuadExt.qrad 3) = Except.ok ⟨0, 1 / 3⟩ ∧
    QuadExt.qneg (QuadExt.qmul (⟨0, 1 / 6⟩ : QuadExt 3)
      (QuadExt.qmul (QuadExt.ofQ 3 4) (⟨0, 1 / 3⟩ : QuadExt 3))) = QuadExt.ofQ 3 (-(2 / 3)) := by
  refine ⟨QuadExt.qrad_sq 3, ?_, ?_, ?_⟩
  · unfold QuadExt.quadInv; dsimp only; rw [if_neg (by decide)]; congr 1; apply QuadExt.ext <;> decide
  · unfold QuadExt.quadInv; dsimp only; rw [if_neg (by decide)]; congr 1; apply QuadExt.ext <;> decide
  · apply QuadExt.ext <;> decide

/-- Fixed-boundary internal squared-link Regge Hessian `K` (`4 x 4`, radian units) on the origin
stellar subdivision of `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)` with exterior boundary term:
`K_{ij} = -(2 / 3) * stellarLinkTSum i e_j`. -/
def stellarHessian : Mat 4 :=
  fun i j => -(2 / 3) * stellarLinkTSum i (fun k => if k = j then 1 else 0)

/-- All 16 entries of the stellar squared-link Regge Hessian equal `1 / 4` (`K = (1/4) 1 1^T`). -/
theorem stellarHessian_all_quarter (i j : Fin 4) :
    stellarHessian i j = 1 / 4 := by
  dsimp [stellarHessian]
  rw [stellarLinkTSum_eq]
  revert j; refine fin4_cases ?_ ?_ ?_ ?_ <;> decide

/-- Infinitesimal interior-vertex translation gauge mode `ds_i = -2 (v_i · w)` induced by
translating the origin `v_0 ↦ v_0 + eps * w`. -/
def translationGaugeMode (w : Q × Q × Q) : Fin 4 → Q :=
  fun i => -2 * dot3 (outerVert i) w

def gaugeModeX : Fin 4 → Q := translationGaugeMode (1, 0, 0)
def gaugeModeY : Fin 4 → Q := translationGaugeMode (0, 1, 0)
def gaugeModeZ : Fin 4 → Q := translationGaugeMode (0, 0, 1)

theorem stellar_kernel_iff_sum_zero (v : Fin 4 → Q) :
    (∀ i : Fin 4, matVec stellarHessian v i = 0) ↔ v 0 + v 1 + v 2 + v 3 = 0 := by
  have hrow : ∀ i : Fin 4, matVec stellarHessian v i = (1 / 4) * (v 0 + v 1 + v 2 + v 3) := by
    intro i
    dsimp [matVec]
    rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
    change stellarHessian i 0 * v 0 + (stellarHessian i 1 * v 1 +
      (stellarHessian i 2 * v 2 + stellarHessian i 3 * v 3)) = (1 / 4) * (v 0 + v 1 + v 2 + v 3)
    rw [stellarHessian_all_quarter i 0, stellarHessian_all_quarter i 1,
      stellarHessian_all_quarter i 2, stellarHessian_all_quarter i 3]
    rat_ring
  constructor
  · intro h
    have h0 := h 0
    rw [hrow 0] at h0
    exact (Q.mul_eq_zero.mp h0).resolve_left (by decide : (1 / 4 : Q) ≠ 0)
  · intro hsum i
    rw [hrow i, hsum, Q.mul_zero]

/-- The 3 interior-vertex translation gauge modes are linearly independent, lie in `ker K`,
and span the entire 3-dimensional hyperplane `v 0 + v 1 + v 2 + v 3 = 0`. -/
theorem stellar_translation_modes_span_kernel :
    (∀ w : Q × Q × Q, ∀ i : Fin 4, matVec stellarHessian (translationGaugeMode w) i = 0) ∧
    (∀ c1 c2 c3 : Q,
      (∀ i : Fin 4, c1 * gaugeModeX i + c2 * gaugeModeY i + c3 * gaugeModeZ i = 0) →
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0) ∧
    (∀ v : Fin 4 → Q, v 0 + v 1 + v 2 + v 3 = 0 →
      ∃ c1 c2 c3 : Q, ∀ i : Fin 4,
        v i = c1 * gaugeModeX i + c2 * gaugeModeY i + c3 * gaugeModeZ i) := by
  have hgx0 : gaugeModeX 0 = -2 := by decide
  have hgx1 : gaugeModeX 1 = -2 := by decide
  have hgx2 : gaugeModeX 2 = 2 := by decide
  have hgx3 : gaugeModeX 3 = 2 := by decide
  have hgy0 : gaugeModeY 0 = -2 := by decide
  have hgy1 : gaugeModeY 1 = 2 := by decide
  have hgy2 : gaugeModeY 2 = -2 := by decide
  have hgy3 : gaugeModeY 3 = 2 := by decide
  have hgz0 : gaugeModeZ 0 = -2 := by decide
  have hgz1 : gaugeModeZ 1 = 2 := by decide
  have hgz2 : gaugeModeZ 2 = 2 := by decide
  have hgz3 : gaugeModeZ 3 = -2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rw [stellar_kernel_iff_sum_zero]
    dsimp [translationGaugeMode, dot3, outerVert]
    rat_ring
  · intro c1 c2 c3 h
    have h0 := h 0; rw [hgx0, hgy0, hgz0] at h0
    have h1 := h 1; rw [hgx1, hgy1, hgz1] at h1
    have h2 := h 2; rw [hgx2, hgy2, hgz2] at h2
    have h3 := h 3; rw [hgx3, hgy3, hgz3] at h3
    have hm4 : (-4 : Q) ≠ 0 := by decide
    have h4eq : (-4 : Q) = (-2) + (-2) := by decide
    have hpair : ∀ x y z : Q,
        (x * -2 + y * -2 + z * -2) + (x * -2 + y * 2 + z * 2) = -4 * x := by
      intro x y z
      have hs : (x * -2 + y * -2 + z * -2) + (x * -2 + y * 2 + z * 2) =
          (x * -2 + x * -2) + ((y * -2 + y * 2) + (z * -2 + z * 2)) := by
        have hre : ∀ a b c d e f : Q, (a + b + c) + (d + e + f) = (a + d) + ((b + e) + (c + f)) := by
          intro a b c d e f; rat_ring
        exact hre _ _ _ _ _ _
      rw [hs]
      have hy : y * -2 + y * 2 = 0 := by rat_ring
      have hz : z * -2 + z * 2 = 0 := by rat_ring
      have hx : x * -2 + x * -2 = -4 * x := by
        rw [h4eq, Q.add_mul, Q.mul_comm (-2) x]
      rw [hy, hz, hx, Q.add_zero, Q.add_zero]
    have hc1 : -4 * c1 = 0 := by
      calc -4 * c1
        _ = (c1 * -2 + c2 * -2 + c3 * -2) + (c1 * -2 + c2 * 2 + c3 * 2) := (hpair c1 c2 c3).symm
        _ = 0 + 0 := by rw [h0, h1]
        _ = 0 := Q.add_zero 0
    have hc2 : -4 * c2 = 0 := by
      have h0' : c2 * -2 + c1 * -2 + c3 * -2 = 0 := by
        rw [Q.add_comm (c2 * -2) (c1 * -2)]; exact h0
      have h2' : c2 * -2 + c1 * 2 + c3 * 2 = 0 := by
        rw [Q.add_comm (c2 * -2) (c1 * 2)]; exact h2
      calc -4 * c2
        _ = (c2 * -2 + c1 * -2 + c3 * -2) + (c2 * -2 + c1 * 2 + c3 * 2) := (hpair c2 c1 c3).symm
        _ = 0 + 0 := by rw [h0', h2']
        _ = 0 := Q.add_zero 0
    have hc3 : -4 * c3 = 0 := by
      have h0' : c3 * -2 + c1 * -2 + c2 * -2 = 0 := by
        have : c3 * -2 + c1 * -2 + c2 * -2 = c1 * -2 + c2 * -2 + c3 * -2 := by rat_ring
        rw [this]; exact h0
      have h3' : c3 * -2 + c1 * 2 + c2 * 2 = 0 := by
        have : c3 * -2 + c1 * 2 + c2 * 2 = c1 * 2 + c2 * 2 + c3 * -2 := by rat_ring
        rw [this]; exact h3
      calc -4 * c3
        _ = (c3 * -2 + c1 * -2 + c2 * -2) + (c3 * -2 + c1 * 2 + c2 * 2) := (hpair c3 c1 c2).symm
        _ = 0 + 0 := by rw [h0', h3']
        _ = 0 := Q.add_zero 0
    exact ⟨(Q.mul_eq_zero.mp hc1).resolve_left hm4,
      (Q.mul_eq_zero.mp hc2).resolve_left hm4,
      (Q.mul_eq_zero.mp hc3).resolve_left hm4⟩
  · intro v hsum
    refine ⟨-(v 0 + v 1) / 4, -(v 0 + v 2) / 4, -(v 0 + v 3) / 4, ?_⟩
    have hv3 : v 3 = -(v 0 + v 1 + v 2) := by
      have h1 : v 3 - (-(v 0 + v 1 + v 2)) = v 0 + v 1 + v 2 + v 3 := by rat_ring
      exact Q.eq_of_sub_eq_zero (h1.trans hsum)
    have hq2 : ∀ x : Q, (-(x) / 4) * (-2) = x / 2 := by
      intro x; rw [Q.eq_div_iff q_two_ne_zero]
      have h44 : (4 : Q)⁻¹ * 4 = 1 := by decide
      have h22 : (2 : Q) * 2 = 4 := by decide
      simp only [Q.div_def]
      calc -(x) * (4 : Q)⁻¹ * -2 * 2 = x * ((4 : Q)⁻¹ * (2 * 2)) := by rat_ring
        _ = x := by rw [h22, h44, Q.mul_one]
    have hq2n : ∀ x : Q, (-(x) / 4) * 2 = -(x / 2) := by
      intro x
      have h := hq2 x
      calc -(x) / 4 * 2 = -(-(x) / 4 * -2) := by rat_ring
        _ = -(x / 2) := by rw [h]
    refine fin4_cases ?_ ?_ ?_ ?_
    · rw [hgx0, hgy0, hgz0, hq2, hq2, hq2, hv3]
      apply q_mul_left_cancel q_two_ne_zero
      rw [Q.mul_add, Q.mul_add, q_two_mul_div_two, q_two_mul_div_two, q_two_mul_div_two]
      rat_ring
    · rw [hgx1, hgy1, hgz1, hq2, hq2n, hq2n, hv3]
      apply q_mul_left_cancel q_two_ne_zero
      rw [Q.mul_add, Q.mul_add, Q.mul_neg, Q.mul_neg, q_two_mul_div_two, q_two_mul_div_two, q_two_mul_div_two]
      rat_ring
    · rw [hgx2, hgy2, hgz2, hq2n, hq2, hq2n, hv3]
      apply q_mul_left_cancel q_two_ne_zero
      rw [Q.mul_add, Q.mul_add, Q.mul_neg, Q.mul_neg, q_two_mul_div_two, q_two_mul_div_two, q_two_mul_div_two]
      rat_ring
    · rw [hgx3, hgy3, hgz3, hq2n, hq2n, hq2, hv3]
      apply q_mul_left_cancel q_two_ne_zero
      rw [Q.mul_add, Q.mul_add, Q.mul_neg, Q.mul_neg, Q.mul_neg, q_two_mul_div_two, q_two_mul_div_two, q_two_mul_div_two]
      rat_ring

/-- Quotient rank of the stellar squared-link Regge Hessian is `1`: the `1 x 1` principal minor
`K_{00} = 1 / 4` is nonzero while every `2 x 2` minor vanishes identically. -/
theorem stellar_quotient_rank_one :
    stellarHessian 0 0 = 1 / 4 ∧
    stellarHessian 0 0 ≠ 0 ∧
    (∀ i1 i2 j1 j2 : Fin 4,
      stellarHessian i1 j1 * stellarHessian i2 j2 -
        stellarHessian i1 j2 * stellarHessian i2 j1 = 0) ∧
    sumFin 4 (fun i => matVec stellarHessian (fun _ => 1) i) = 4 := by
  refine ⟨stellarHessian_all_quarter 0 0, ?_, ?_, ?_⟩
  · rw [stellarHessian_all_quarter 0 0]; decide
  · intro i1 i2 j1 j2
    rw [stellarHessian_all_quarter, stellarHessian_all_quarter,
      stellarHessian_all_quarter, stellarHessian_all_quarter]
    exact Q.sub_self _
  · have h1 : ∀ i : Fin 4, matVec stellarHessian (fun _ => 1) i = 1 := by
      intro i
      dsimp [matVec]
      rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
      rw [stellarHessian_all_quarter, stellarHessian_all_quarter,
        stellarHessian_all_quarter, stellarHessian_all_quarter]
      decide
    rw [sumFin_congr h1]
    decide

end WitnessedDifference.CayleyMengerSchlafli
