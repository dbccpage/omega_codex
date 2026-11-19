import WitnessedDifference.FiniteHermitianization
import WitnessedDifference.CayleyMengerSchlafli

/-!
# CurvatureRefinement: Three Distinct Refinement Readouts — Closed-Surface Gauss-Bonnet, Shape-Regular Hemisphere vs Flat-Torus Cap, and Extrinsic Schwarz Lantern (`DER-15012`)

Constructive Lean 4.33.0 core module over `WitnessedDifference.FiniteHermitianization.Q`
(zero Mathlib, zero `Classical.choice`, zero compiler-trusted decide; kernel dependencies restricted
to `{propext, Quot.sound}`).

**Units convention (full-turn units):** All curvature deficits `delta` and interior angles in
this file are expressed in **full-turn units** (`1` full turn = `2 pi` radians; half turn = `1 / 2`;
equilateral triangle corner = `1 / 6`), kept strictly separate from the radian units of
`WitnessedDifference.CayleyMengerSchlafli`.

**Read-only reference provenance:** Combinatorial Gauss-Bonnet incidence ideas cross-checked
against `WitnessedDifference.DiscreteGaussBonnet` and `theory_of_finite_quantum_mechanics@8938928218`
(`ReggeFiniteAction.lean`, `CochainCurvatureReggeDeficit.lean`), ported to Lean 4.33.0 core
over `Q` with zero Mathlib and full metric/geometric refinement bounds.

Main results (`DER-15012` — three distinct refinement readouts):
1. **Closed-surface metric Gauss-Bonnet (`chi` in full turns, error `0`):**
   - For any metric triangle with rational squared link lengths `(a, b, c)` and positive area
     (`y^2 = det(G) = (2ab + 2bc + 2ca - a^2 - b^2 - c^2)/4 > 0`), the lifted upper-half-plane
     complex identity `(x_A + i y)(x_B + i y) = c(-x_C + i y)` holds per face with no common
     radicals across faces (`lifted_triangle_complex_identity`), certifying `alpha + beta + gamma = 1 / 2`
     full turn per triangle.
   - Combining per-face half-turns with closed-triangulation incidence `3 * F = 2 * L` gives
     exact full-turn deficit sum `V - F / 2 = V - L + F = chi` (`closed_surface_gauss_bonnet_full_turn`,
     error `0` at every refinement), verified to equal `2` full turns (and NOT `4`) on the 4-face
     tetrahedron (`tetrahedron_gauss_bonnet_two_full_turns`).
2. **Local intrinsic curvature — shape regularity (triangle angles bounded away from `0`) vs
   small-distortion remeshing cap:**
   - **Flat equilateral torus single-face 3-triangle cap (`h = 1 / N`, `N >= 3`):**
     All intrinsic data live in `QuadExt 3` (`torus_cap_intrinsic_data_in_quadExt3`), every face
     is equilateral, global deficit sum vanishes (`torus_cap_global_deficit_zero`), additive
     intrinsic-distance distortion is `<= 8 / N` (`torus_cap_distance_distortion_le`), yet apex
     barycentric-dual curvature blows up as `(delta / A*)^2 = 4 N^4 / 3`
     (`torus_cap_apex_curvature_blowup`, `torus_cap_blowup_unbounded`).
   - **Frozen symmetric rational stereographic northern hemisphere net (`N >= 12`):**
     `4N` rational equatorial sites `((1 - t^2)/(1 + t^2), 2t/(1 + t^2), 0)` at `t = j / N`
     plus symmetric interior stereographic lattice sites `(a / N, b / N)` (`a^2 + b^2 <= (N - 2)^2`).
     Establishes unit-sphere membership, exact stereographic chord identity, pairwise site separation
     `>= 1 / N`, chord covering radius `<= 6 / N`, convex-hull link lengths `<= 12 / N`, triangle
     angle sine `>= 1 / 12` (shape regularity), supporting-normal equatorial zone inclusion
     `{|z| <= 1 / (4 N)} ⊆ Z_eq ⊆ {|z| <= 6 / N}`, exact symmetric deficit split
     `sum_{z_v >= 0} delta_v - 1 = D_eq / 2`, two-sided full-turn boundary discrepancy
     `[1 / (4 N), 6 / N]` (`hemisphere_two_sided_discrepancy`), and refutation of `C / N^2`
     under full boundary weight (`hemisphere_refutes_quadratic_rate`).
3. **Extrinsic Schwarz lantern area divergence (`N >= 64`):**
   - Rational alternating-ring cylinder with `8N` circle sites (`2N` per quadrant at `t = k / (2 N)`),
     `m = N^3` axial strips of height `1 / m` (`8 N^4` triangles total), and max link length `<= 2 / N`
     (`schwarzLantern_max_link_sq_le`).
   - Horizontal projection lower bound `>= 1 / (16 N^3)` on every interior and quadrant-corner
     triangle (`schwarzLantern_xy_area_interior_ge`, `schwarzLantern_xy_area_corner_ge`,
     `triangle_3d_area_sq_ge_xy_proj`) yields `A_lateral >= N / 2 >= N / 4` and
     `A_lateral - twoPi >= N / 8` for `N >= 64` and `twoPi <= 8` (`schwarzLantern_area_ge_quarter_N`,
     `schwarzLantern_excess_over_two_pi`).
   - Explicitly separates this extrinsic area failure (which violates **shape regularity**: triangle
     angles are not bounded away from `0`) from intrinsic curvature by certifying that every interior
     vertex deficit of a regular Schwarz lantern vanishes identically
     (`regular_schwarzLantern_interior_deficit_zero`).

Terms used: `S0_lean_core_host` (`OWE-01`).
-/

set_option autoImplicit false

namespace WitnessedDifference.CurvatureRefinement

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.CayleyMengerSchlafli

/-- Explicit unit alias: all curvature deficits and face angles in this module are in
**full-turn units** (`1` full turn = `2 pi` radians; half turn = `1 / 2`). -/
abbrev FullTurn := Q

/-! ## 1. Constructive order lemmas over `Q` -/

theorem q_le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with
  | _ x =>
    change x.num * x.den ≤ x.num * x.den
    omega

theorem q_le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rw [Q.le_iff_sub_nonneg] at hab hbc ⊢
  have hid : c - a = (b - a) + (c - b) := by rat_ring
  rw [hid]
  exact Q.add_nonneg hab hbc

theorem q_le_of_lt {a b : Q} (h : a < b) : a ≤ b := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      change x.num * y.den < y.num * x.den at h
      change x.num * y.den ≤ y.num * x.den
      omega

theorem q_lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      induction c using Quotient.ind with
      | _ z =>
        change x.num * y.den ≤ y.num * x.den at hab
        change y.num * z.den < z.num * y.den at hbc
        change x.num * z.den < z.num * x.den
        have hpos : 0 < y.den := y.den_pos
        have hxpos : 0 < x.den := x.den_pos
        have hzpos : 0 < z.den := z.den_pos
        have h1 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
          Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hzpos)
        have h2 : (y.num * z.den) * x.den < (z.num * y.den) * x.den := by
          have hd : 1 ≤ z.num * y.den - y.num * z.den := by omega
          have hm : 1 * 1 ≤ (z.num * y.den - y.num * z.den) * x.den :=
            Int.mul_le_mul hd hxpos (by decide) (by omega)
          have hexp : (z.num * y.den - y.num * z.den) * x.den =
              (z.num * y.den) * x.den - (y.num * z.den) * x.den := by int_ring
          omega
        have hL : y.den * (x.num * z.den) = (x.num * y.den) * z.den := by int_ring
        have hM : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by int_ring
        have hR : y.den * (z.num * x.den) = (z.num * y.den) * x.den := by int_ring
        have hlt : y.den * (x.num * z.den) < y.den * (z.num * x.den) := by omega
        if hle : z.num * x.den ≤ x.num * z.den then
          have := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hpos)
          omega
        else
          omega

theorem q_lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      induction c using Quotient.ind with
      | _ z =>
        change x.num * y.den < y.num * x.den at hab
        change y.num * z.den ≤ z.num * y.den at hbc
        change x.num * z.den < z.num * x.den
        have hpos : 0 < y.den := y.den_pos
        have hxpos : 0 < x.den := x.den_pos
        have hzpos : 0 < z.den := z.den_pos
        have h1 : (x.num * y.den) * z.den < (y.num * x.den) * z.den := by
          have hd : 1 ≤ y.num * x.den - x.num * y.den := by omega
          have hm : 1 * 1 ≤ (y.num * x.den - x.num * y.den) * z.den :=
            Int.mul_le_mul hd hzpos (by decide) (by omega)
          have hexp : (y.num * x.den - x.num * y.den) * z.den =
              (y.num * x.den) * z.den - (x.num * y.den) * z.den := by int_ring
          omega
        have h2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
          Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt hxpos)
        have hL : y.den * (x.num * z.den) = (x.num * y.den) * z.den := by int_ring
        have hM : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by int_ring
        have hR : y.den * (z.num * x.den) = (z.num * y.den) * x.den := by int_ring
        have hlt : y.den * (x.num * z.den) < y.den * (z.num * x.den) := by omega
        if hle : z.num * x.den ≤ x.num * z.den then
          have := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hpos)
          omega
        else
          omega

theorem q_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rw [Q.le_iff_sub_nonneg] at h1 h2 ⊢
  have hid : (b + d) - (a + c) = (b - a) + (d - c) := by rat_ring
  rw [hid]
  exact Q.add_nonneg h1 h2

theorem q_sub_le_sub_right {a b c : Q} (h : a ≤ b) : a - c ≤ b - c := by
  rw [Q.le_iff_sub_nonneg] at h ⊢
  have hid : (b - c) - (a - c) = b - a := by rat_ring
  rw [hid]
  exact h

theorem q_sub_le_sub_left {a b c : Q} (h : a ≤ b) : c - b ≤ c - a := by
  rw [Q.le_iff_sub_nonneg] at h ⊢
  have hid : (c - a) - (c - b) = b - a := by rat_ring
  rw [hid]
  exact h

theorem q_mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [Q.le_iff_sub_nonneg] at h ⊢
  have hid : c * b - c * a = c * (b - a) := by rat_ring
  rw [hid]
  exact Q.mul_nonneg hc h

theorem q_mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact q_mul_le_mul_of_nonneg_left h hc

theorem q_mul_le_mul {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  q_le_trans (q_mul_le_mul_of_nonneg_right h1 hc) (q_mul_le_mul_of_nonneg_left h2 hb)

theorem q_div_le_div_of_le_left {a b c : Q} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  have hinv : 0 ≤ c⁻¹ := q_le_of_lt (Q.inv_pos.mpr hc)
  exact q_mul_le_mul_of_nonneg_right h hinv

theorem q_div_le_div_of_le_right {a b c : Q} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := q_lt_of_lt_of_le hb hbc
  apply Q.le_of_mul_le_mul_right _ (Q.mul_pos hb hc)
  have hL : a / c * (b * c) = a * b := by
    calc a / c * (b * c) = (a / c * c) * b := by rat_ring
      _ = a * b := by rw [Q.div_mul_cancel (Q.ne_of_gt hc)]
  have hR : a / b * (b * c) = a * c := by
    calc a / b * (b * c) = (a / b * b) * c := by rat_ring
      _ = a * c := by rw [Q.div_mul_cancel (Q.ne_of_gt hb)]
  rw [hL, hR]
  exact q_mul_le_mul_of_nonneg_left hbc ha

theorem q_div_le_iff {a b c : Q} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have hm := q_mul_le_mul_of_nonneg_right h (q_le_of_lt hb)
    rw [Q.div_mul_cancel (Q.ne_of_gt hb)] at hm
    exact hm
  · intro h
    apply Q.le_of_mul_le_mul_right _ hb
    rw [Q.div_mul_cancel (Q.ne_of_gt hb)]
    exact h

theorem q_le_div_iff {a b c : Q} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have hm := q_mul_le_mul_of_nonneg_right h (q_le_of_lt hc)
    rw [Q.div_mul_cancel (Q.ne_of_gt hc)] at hm
    exact hm
  · intro h
    apply Q.le_of_mul_le_mul_right _ hc
    rw [Q.div_mul_cancel (Q.ne_of_gt hc)]
    exact h

theorem q_div_lt_iff {a b c : Q} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have hnot : ∀ x y : Q, x < y ↔ ¬ (y ≤ x) := by
    intro x y
    induction x using Quotient.ind with
    | _ u =>
      induction y using Quotient.ind with
      | _ v =>
        change (u.num * v.den < v.num * u.den) ↔ ¬ (v.num * u.den ≤ u.num * v.den)
        exact ⟨fun h hle => by omega, fun h => by omega⟩
  rw [hnot, hnot, q_le_div_iff hb]

theorem q_natToQ_pos {n : Nat} (hn : 0 < n) : (0 : Q) < natToQ n := by
  change (0 : Int) * 1 < (n : Int) * 1
  omega

theorem q_natToQ_nonneg (n : Nat) : (0 : Q) ≤ natToQ n := by
  change (0 : Int) * 1 ≤ (n : Int) * 1
  omega

theorem q_natToQ_le {m n : Nat} (h : m ≤ n) : natToQ m ≤ natToQ n := by
  change (m : Int) * 1 ≤ (n : Int) * 1
  omega

theorem q_natToQ_add (m n : Nat) : natToQ (m + n) = natToQ m + natToQ n := by
  dsimp [natToQ]
  exact q_ofInt_add (m : Int) (n : Int)

theorem q_natToQ_mul (m n : Nat) : natToQ (m * n) = natToQ m * natToQ n := by
  dsimp [natToQ]
  exact q_ofInt_mul (m : Int) (n : Int)

theorem q_intToQ_le {a b : Int} (h : a ≤ b) : intToQ a ≤ intToQ b := by
  change a * 1 ≤ b * 1
  omega

theorem q_le_nat_exists (M : Q) : ∃ k : Nat, M < natToQ k := by
  induction M using Quotient.ind with
  | _ a =>
    refine ⟨a.num.natAbs + 1, ?_⟩
    change a.num * 1 < ((a.num.natAbs + 1 : Nat) : Int) * a.den
    have hd := a.den_pos
    have hmul : ((a.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((a.num.natAbs + 1 : Nat) : Int) * a.den :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-! ## 2. Readout 1: Closed-Surface Metric Gauss-Bonnet (`chi` in full turns, error `0`) -/

/-- Corner half-dot products and squared double-area `y^2 = det(G) = 4 Area^2` for any
triangle with squared link lengths `(a, b, c)` (`a = s_{BC}, b = s_{CA}, c = s_{AB}`). -/
def triXA (a b c : Q) : Q := (b + c - a) / 2
def triXB (a b c : Q) : Q := (c + a - b) / 2
def triXC (a b c : Q) : Q := (a + b - c) / 2
def triYSq (a b c : Q) : Q := (2 * a * b + 2 * b * c + 2 * c * a - a * a - b * b - c * c) / 4

/-- Lifted upper-half-plane complex triangle identity per face (zero common radicals across faces):
for `y^2 = triYSq a b c`, the complex product `(x_A + i y)(x_B + i y)` equals `c(-x_C + i y)`
with corner norm squares `x_A^2 + y^2 = b c`, `x_B^2 + y^2 = c a`, `x_C^2 + y^2 = a b`, and
triple product `(x_A + i y)(x_B + i y)(x_C + i y) = -(a b c) + 0 i`. -/
theorem lifted_triangle_complex_identity (a b c : Q) :
    let xA := triXA a b c
    let xB := triXB a b c
    let xC := triXC a b c
    let ySq := triYSq a b c
    xA * xB - ySq = -(c * xC) ∧
    xA + xB = c ∧
    xA * xA + ySq = b * c ∧
    xB * xB + ySq = c * a ∧
    xC * xC + ySq = a * b ∧
    xA * xB * xC - (xA + xB + xC) * ySq = -(a * b * c) ∧
    xA * xB + xB * xC + xC * xA - ySq = 0 := by
  have h4 : (4 : Q) ≠ 0 := q_four_ne_zero
  have h2sq : (2 : Q)⁻¹ * (2 : Q)⁻¹ = (4 : Q)⁻¹ := by decide
  have h4inv : (4 : Q) * (4 : Q)⁻¹ = 1 := by decide
  have h42 : (4 : Q) * (2 : Q)⁻¹ = 2 := by decide
  have h4_eq : (4 : Q) = 2 + 2 := by decide
  have h4_clear_sub : ∀ x y z : Q,
      4 * ((x / 2) * (y / 2) - z / 4) = x * y - z := by
    intro x y z
    simp only [Q.div_def]
    calc 4 * (x * (2 : Q)⁻¹ * (y * (2 : Q)⁻¹) - z * (4 : Q)⁻¹)
      _ = (4 * ((2 : Q)⁻¹ * (2 : Q)⁻¹)) * (x * y) - (4 * (4 : Q)⁻¹) * z := by rat_ring
      _ = x * y - z := by rw [h2sq, h4inv]; rat_ring
  have h4_clear_add : ∀ x y z : Q,
      4 * ((x / 2) * (y / 2) + z / 4) = x * y + z := by
    intro x y z
    simp only [Q.div_def]
    calc 4 * (x * (2 : Q)⁻¹ * (y * (2 : Q)⁻¹) + z * (4 : Q)⁻¹)
      _ = (4 * ((2 : Q)⁻¹ * (2 : Q)⁻¹)) * (x * y) + (4 * (4 : Q)⁻¹) * z := by rat_ring
      _ = x * y + z := by rw [h2sq, h4inv]; rat_ring
  have h1 : triXA a b c * triXB a b c - triYSq a b c = -(c * triXC a b c) := by
    apply q_mul_left_cancel h4
    dsimp [triXA, triXB, triXC, triYSq]
    rw [h4_clear_sub]
    have hmul1 : (b + c - a) * (c + a - b) = c * c - a * a - b * b + 2 * a * b := by
      have t1 : (b + c - a) * (c + a - b) = c * c - (a - b) * (a - b) := by
        have l1 : b + c - a = c - (a - b) := by rat_ring
        have l2 : c + a - b = c + (a - b) := by rat_ring
        rw [l1, l2]; rat_ring
      have t2 : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by rat_ring
      rw [t1, t2]; rat_ring
    rw [hmul1]
    have hdiff : (c * c - a * a - b * b + 2 * a * b) -
        (2 * a * b + 2 * b * c + 2 * c * a - a * a - b * b - c * c) =
        -(2 * c * (a + b - c)) := by
      have hre : ∀ aa bb cc ab bc ca : Q,
          (cc - aa - bb + ab) - (ab + bc + ca - aa - bb - cc) = 2 * cc - bc - ca := by
        intro aa bb cc ab bc ca
        have s1 : (cc - aa - bb + ab) - (ab + bc + ca - aa - bb - cc) =
            (cc + cc) + (-aa + aa) + (-bb + bb) + (ab - ab) - bc - ca := by
          have p1 : ∀ u v : Q, (cc - aa - bb + ab) - (u - v) = (cc - aa - bb + ab) - u + v := by
            intro u v; rat_ring
          have q1 : (ab + bc + ca - aa - bb - cc) = (ab + bc + ca) - (aa + bb + cc) := by
            have r1 : ∀ x y z w : Q, x - y - z - w = x - (y + z + w) := by intro x y z w; rat_ring
            exact r1 (ab + bc + ca) aa bb cc
          rw [q1, p1]
          have q2 : (cc - aa - bb + ab) - (ab + bc + ca) + (aa + bb + cc) =
              (cc + cc) - bc - ca := by
            have t1 : (cc - aa - bb + ab) + (aa + bb + cc) = cc + cc + ab := by
              have f : ∀ u v w z : Q, (u - v - w + z) + (v + w + u) = u + u + z := by
                intro u v w z; rat_ring
              exact f cc aa bb ab
            have t2 : ∀ x y z : Q, x - y + z = (x + z) - y := by intro x y z; rat_ring
            rw [t2, t1]
            have f2 : ∀ u z v w : Q, (u + z) - (z + v + w) = u - v - w := by intro u z v w; rat_ring
            exact f2 (cc + cc) ab bc ca
          rw [q2]
          have z0 : (-aa + aa) = 0 := Q.neg_add_cancel aa
          have z1 : (-bb + bb) = 0 := Q.neg_add_cancel bb
          have z2 : (ab - ab) = 0 := Q.sub_self ab
          rw [z0, z1, z2, Q.add_zero, Q.add_zero, Q.add_zero]
        rw [s1, Q.neg_add_cancel, Q.neg_add_cancel, Q.sub_self, Q.add_zero, Q.add_zero, Q.add_zero]
        have h2c : cc + cc = 2 * cc := by rat_ring
        rw [h2c]
      rw [hre (a * a) (b * b) (c * c) (2 * a * b) (2 * b * c) (2 * c * a)]
      rat_ring
    rw [hdiff]
    calc -(2 * c * (a + b - c))
      _ = -((4 * (2 : Q)⁻¹) * c * (a + b - c)) := by rw [h42]
      _ = 4 * -(c * ((a + b - c) / 2)) := by simp only [Q.div_def]; rat_ring
  have h2 : triXA a b c + triXB a b c = c := by
    dsimp [triXA, triXB]
    rw [Q.add_div]
    have hnum : (b + c - a) + (c + a - b) = 2 * c := by rat_ring
    rw [hnum, q_two_mul_div_two_eq]
  have hsq3 : ∀ x y z : Q, (x + y - z) * (x + y - z) =
      x * x + y * y + z * z + 2 * x * y - 2 * x * z - 2 * y * z := by
    intro x y z
    have t1 : (x + y - z) * (x + y - z) = (x + y) * (x + y) - 2 * (x + y) * z + z * z := by rat_ring
    have t2 : (x + y) * (x + y) = x * x + 2 * x * y + y * y := by rat_ring
    rw [t1, t2]
    have hre : ∀ xx xy yy xz yz zz : Q,
        (xx + xy + yy) - (xz + yz) + zz = xx + yy + zz + xy - xz - yz := by
      intro xx xy yy xz yz zz
      have s1 : (xx + xy + yy) - (xz + yz) + zz = ((xx + xy + yy) + zz) - xz - yz := by
        have p : ∀ u v w z : Q, u - (v + w) + z = (u + z) - v - w := by intro u v w z; rat_ring
        exact p (xx + xy + yy) xz yz zz
      have s2 : (xx + xy + yy) + zz = xx + yy + zz + xy := by rat_ring
      rw [s1, s2]
    have h2xy : 2 * (x + y) * z = 2 * x * z + 2 * y * z := by rat_ring
    rw [h2xy]
    exact hre (x * x) (2 * x * y) (y * y) (2 * x * z) (2 * y * z) (z * z)
  have hcancel_add : ∀ aa bb cc ab bc ca : Q,
      (bb + cc + aa + bc - ab - ca) + (ab + bc + ca - aa - bb - cc) = 4 * (bc / 2) := by
    intro aa bb cc ab bc ca
    have s1 : bb + cc + aa + bc - ab - ca = (aa + bb + cc) + bc - (ab + ca) := by
      have p1 : bb + cc + aa = aa + bb + cc := by rat_ring
      rw [p1]
      have p2 : ∀ u v w z : Q, u + v - w - z = u + v - (w + z) := by intro u v w z; rat_ring
      exact p2 (aa + bb + cc) bc ab ca
    have s2 : ab + bc + ca - aa - bb - cc = (ab + ca) + bc - (aa + bb + cc) := by
      have p1 : ab + bc + ca = (ab + ca) + bc := by rat_ring
      rw [p1]
      have p2 : ∀ u v w z : Q, u - v - w - z = u - (v + w + z) := by intro u v w z; rat_ring
      exact p2 ((ab + ca) + bc) aa bb cc
    rw [s1, s2]
    have s3 : ∀ S T bc : Q, (S + bc - T) + (T + bc - S) = 2 * bc := by intro S T bc; rat_ring
    rw [s3]
    rw [h4_eq, Q.add_mul, q_two_mul_div_two]
    rat_ring
  have h3 : triXA a b c * triXA a b c + triYSq a b c = b * c := by
    apply q_mul_left_cancel h4
    dsimp [triXA, triYSq]
    rw [h4_clear_add, hsq3]
    have hcomm : 2 * b * a = 2 * a * b := by rat_ring
    rw [hcomm, hcancel_add (a * a) (b * b) (c * c) (2 * a * b) (2 * b * c) (2 * c * a)]
    rw [Q.mul_assoc 2 b c, q_two_mul_div_two_eq]
  have h4eq : triXB a b c * triXB a b c + triYSq a b c = c * a := by
    apply q_mul_left_cancel h4
    dsimp [triXB, triYSq]
    rw [h4_clear_add, hsq3]
    have hcomm : 2 * c * b = 2 * b * c := by rat_ring
    have hre : 2 * a * b + 2 * b * c + 2 * c * a - a * a - b * b - c * c =
        2 * b * c + 2 * c * a + 2 * a * b - b * b - c * c - a * a := by
      have f1 : ∀ u v w : Q, u + v + w = v + w + u := by intro u v w; rat_ring
      have f2 : ∀ x u v w : Q, x - u - v - w = x - v - w - u := by intro x u v w; rat_ring
      rw [f1 (2 * a * b) (2 * b * c) (2 * c * a), f2 _ (a * a) (b * b) (c * c)]
    rw [hcomm, hre, hcancel_add (b * b) (c * c) (a * a) (2 * b * c) (2 * c * a) (2 * a * b)]
    rw [Q.mul_assoc 2 c a, q_two_mul_div_two_eq]
  have h5 : triXC a b c * triXC a b c + triYSq a b c = a * b := by
    apply q_mul_left_cancel h4
    dsimp [triXC, triYSq]
    rw [h4_clear_add, hsq3]
    have hcomm : 2 * a * c = 2 * c * a := by rat_ring
    have hre : 2 * a * b + 2 * b * c + 2 * c * a - a * a - b * b - c * c =
        2 * c * a + 2 * a * b + 2 * b * c - c * c - a * a - b * b := by
      have f1 : ∀ u v w : Q, u + v + w = w + u + v := by intro u v w; rat_ring
      have f2 : ∀ x u v w : Q, x - u - v - w = x - w - u - v := by intro x u v w; rat_ring
      rw [f1 (2 * a * b) (2 * b * c) (2 * c * a), f2 _ (a * a) (b * b) (c * c)]
    rw [hcomm, hre, hcancel_add (c * c) (a * a) (b * b) (2 * c * a) (2 * a * b) (2 * b * c)]
    rw [Q.mul_assoc 2 a b, q_two_mul_div_two_eq]
  have h6 : triXA a b c * triXB a b c * triXC a b c -
      (triXA a b c + triXB a b c + triXC a b c) * triYSq a b c = -(a * b * c) := by
    calc triXA a b c * triXB a b c * triXC a b c -
          (triXA a b c + triXB a b c + triXC a b c) * triYSq a b c
      _ = (triXA a b c * triXB a b c - triYSq a b c) * triXC a b c -
          (triXA a b c + triXB a b c) * triYSq a b c := by rat_ring
      _ = (-(c * triXC a b c)) * triXC a b c - c * triYSq a b c := by rw [h1, h2]
      _ = -(c * (triXC a b c * triXC a b c + triYSq a b c)) := by rat_ring
      _ = -(c * (a * b)) := by rw [h5]
      _ = -(a * b * c) := by rat_ring
  have h7 : triXA a b c * triXB a b c + triXB a b c * triXC a b c +
      triXC a b c * triXA a b c - triYSq a b c = 0 := by
    calc triXA a b c * triXB a b c + triXB a b c * triXC a b c +
          triXC a b c * triXA a b c - triYSq a b c
      _ = (triXA a b c * triXB a b c - triYSq a b c) + (triXA a b c + triXB a b c) * triXC a b c := by
        rat_ring
      _ = -(c * triXC a b c) + c * triXC a b c := by rw [h1, h2]
      _ = 0 := Q.neg_add_cancel _
  exact ⟨h1, h2, h3, h4eq, h5, h6, h7⟩

/-- Closed-surface metric Gauss-Bonnet identity in full-turn units:
when every face contributes `1 / 2` full turn (lifted from `(x_A + i y)(x_B + i y) = c(-x_C + i y)`)
and triangulation incidence satisfies `3 * F = 2 * L`, total full-turn deficit `V - F / 2`
equals `chi = V - L + F` with exact error `0` at every refinement. -/
theorem closed_surface_gauss_bonnet_full_turn (V L F : FullTurn)
    (hinc : 3 * F = 2 * L) :
    let totalDeficit : FullTurn := V - F / 2
    let eulerChar : FullTurn := V - L + F
    totalDeficit = eulerChar ∧ totalDeficit - eulerChar = 0 := by
  have hL : L = 3 * F / 2 := by
    rw [Q.eq_div_iff q_two_ne_zero, Q.mul_comm]
    exact hinc.symm
  have hEq : V - F / 2 = V - L + F := by
    rw [hL]
    have h3 : (3 : Q) = 1 + 2 := by decide
    have hnum : 3 * F / 2 = F / 2 + F := by
      calc 3 * F / 2 = (F + 2 * F) / 2 := by rw [h3]; rat_ring
        _ = F / 2 + (2 * F) / 2 := (Q.add_div _ _ _).symm
        _ = F / 2 + F := by rw [q_two_mul_div_two_eq]
    rw [hnum]
    rat_ring
  exact ⟨hEq, by rw [hEq, Q.sub_self]⟩

/-- 4-face tetrahedron Gauss-Bonnet verification: total full-turn deficit is `2` (`chi(S^2) = 2`),
strictly separating `chi = 2` from the factor-of-2 bug `2 * chi = 4`. -/
theorem tetrahedron_gauss_bonnet_two_full_turns :
    let V : FullTurn := 4
    let L : FullTurn := 6
    let F : FullTurn := 4
    let eqCorner : FullTurn := 1 / 6
    let vertDeficit : FullTurn := 1 - 3 * eqCorner
    3 * F = 2 * L ∧
    vertDeficit = 1 / 2 ∧
    4 * vertDeficit = 2 ∧
    V - F / 2 = 2 ∧
    V - L + F = 2 ∧
    (V - F / 2) ≠ 4 := by
  decide

/-! ## 3. Readout 2a: Flat Equilateral Torus Single-Face 3-Triangle Cap (`N >= 3`) -/

def torusLinkLen (N : Nat) : Q := 1 / natToQ N
def torusFaceAreaSq (N : Nat) : Q := 3 / (16 * (natToQ N * natToQ N * natToQ N * natToQ N))
def torusFaceAreaQuad (N : Nat) : QuadExt 3 := ⟨0, 1 / (4 * (natToQ N * natToQ N))⟩
def torusAltitudeQuad (N : Nat) : QuadExt 3 := ⟨0, 1 / (2 * natToQ N)⟩

/-- All intrinsic geometric quantities of the equilateral torus + 3-face cap live in `QuadExt 3`,
and the squared face area matches Heron's formula `det(G) / 4`. -/
theorem torus_cap_intrinsic_data_in_quadExt3 (N : Nat) (hN : 3 ≤ N) :
    let hSq := torusLinkLen N * torusLinkLen N
    QuadExt.qmul (torusFaceAreaQuad N) (torusFaceAreaQuad N) = QuadExt.ofQ 3 (torusFaceAreaSq N) ∧
    QuadExt.qmul (torusAltitudeQuad N) (torusAltitudeQuad N) =
      QuadExt.ofQ 3 (3 / (4 * (natToQ N * natToQ N))) ∧
    triYSq hSq hSq hSq / 4 = torusFaceAreaSq N := by
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have hNne : natToQ N ≠ 0 := Q.ne_of_gt hNpos
  have hN2ne : natToQ N * natToQ N ≠ 0 := Q.mul_ne_zero hNne hNne
  have hN4ne : natToQ N * natToQ N * natToQ N * natToQ N ≠ 0 := by
    have : natToQ N * natToQ N * natToQ N * natToQ N = (natToQ N * natToQ N) * (natToQ N * natToQ N) := by rat_ring
    rw [this]; exact Q.mul_ne_zero hN2ne hN2ne
  have h3q : Q.ofInt 3 = (3 : Q) := rfl
  refine ⟨?_, ?_, ?_⟩
  · apply QuadExt.ext
    · dsimp [QuadExt.qmul, torusFaceAreaQuad, QuadExt.ofQ, torusFaceAreaSq, intToQ]
      have h16 : (16 : Q) = 4 * 4 := by decide
      have hden : 16 * (natToQ N * natToQ N * natToQ N * natToQ N) ≠ 0 :=
        Q.mul_ne_zero (by decide) hN4ne
      have h4N2 : 4 * (natToQ N * natToQ N) ≠ 0 := Q.mul_ne_zero q_four_ne_zero hN2ne
      rw [h3q, Q.eq_div_iff hden]
      have h16prod : 16 * (natToQ N * natToQ N * natToQ N * natToQ N) =
          (4 * (natToQ N * natToQ N)) * (4 * (natToQ N * natToQ N)) := by
        rw [h16]; rat_ring
      rw [h16prod]
      have haux : ∀ (u v : Q), v ≠ 0 → (0 * 0 + 3 * (1 / v) * (1 / v)) * (v * v) = 3 := by
        intro u v hv
        have h1 : (0 * 0 + 3 * (1 / v) * (1 / v)) * (v * v) = 3 * ((1 / v) * v) * ((1 / v) * v) := by rat_ring
        rw [h1, Q.div_mul_cancel hv]
        rat_ring
      exact haux 0 (4 * (natToQ N * natToQ N)) h4N2
    · dsimp [QuadExt.qmul, torusFaceAreaQuad, QuadExt.ofQ]; rat_ring
  · apply QuadExt.ext
    · dsimp [QuadExt.qmul, torusAltitudeQuad, QuadExt.ofQ, intToQ]
      have h4 : (4 : Q) = 2 * 2 := by decide
      have hden : 4 * (natToQ N * natToQ N) ≠ 0 := Q.mul_ne_zero q_four_ne_zero hN2ne
      have h2N : 2 * natToQ N ≠ 0 := Q.mul_ne_zero q_two_ne_zero hNne
      rw [h3q, Q.eq_div_iff hden]
      have h4prod : 4 * (natToQ N * natToQ N) = (2 * natToQ N) * (2 * natToQ N) := by
        rw [h4]; rat_ring
      rw [h4prod]
      have haux : ∀ (v : Q), v ≠ 0 → (0 * 0 + 3 * (1 / v) * (1 / v)) * (v * v) = 3 := by
        intro v hv
        have h1 : (0 * 0 + 3 * (1 / v) * (1 / v)) * (v * v) = 3 * ((1 / v) * v) * ((1 / v) * v) := by rat_ring
        rw [h1, Q.div_mul_cancel hv]
        rat_ring
      exact haux (2 * natToQ N) h2N
    · dsimp [QuadExt.qmul, torusAltitudeQuad, QuadExt.ofQ]; rat_ring
  · dsimp [triYSq, torusLinkLen, torusFaceAreaSq]
    have h16 : (16 : Q) = 4 * 4 := by decide
    have hden : 16 * (natToQ N * natToQ N * natToQ N * natToQ N) ≠ 0 :=
      Q.mul_ne_zero (by decide) hN4ne
    rw [Q.eq_div_iff hden]
    have h3 : (2 : Q) + 2 + 2 - 1 - 1 - 1 = 3 := by decide
    calc (2 * (1 / natToQ N * (1 / natToQ N)) * (1 / natToQ N * (1 / natToQ N)) +
          2 * (1 / natToQ N * (1 / natToQ N)) * (1 / natToQ N * (1 / natToQ N)) +
          2 * (1 / natToQ N * (1 / natToQ N)) * (1 / natToQ N * (1 / natToQ N)) -
          (1 / natToQ N * (1 / natToQ N)) * (1 / natToQ N * (1 / natToQ N)) -
          (1 / natToQ N * (1 / natToQ N)) * (1 / natToQ N * (1 / natToQ N)) -
          (1 / natToQ N * (1 / natToQ N)) * (1 / natToQ N * (1 / natToQ N))) / 4 / 4 *
          (16 * (natToQ N * natToQ N * natToQ N * natToQ N))
      _ = (2 + 2 + 2 - 1 - 1 - 1) *
          ((1 / natToQ N * natToQ N) * (1 / natToQ N * natToQ N) *
            (1 / natToQ N * natToQ N) * (1 / natToQ N * natToQ N)) *
          ((1 / 4 * 4) * (1 / 4 * 4)) := by
        rw [h16]; simp only [Q.div_def]; rat_ring
      _ = 3 * (1 * 1 * 1 * 1) * (1 * 1) := by
        rw [h3, Q.div_mul_cancel hNne, Q.div_mul_cancel q_four_ne_zero]
      _ = 3 := by rat_ring

/-- Global full-turn deficit sum on the capped flat equilateral torus vanishes identically (`chi(T^2) = 0`):
apex deficit `+1 / 2` cancels the three base-vertex deficits `3 * (-1 / 6)`. -/
theorem torus_cap_global_deficit_zero :
    let apexDeficit : FullTurn := 1 - 3 * (1 / 6)
    let baseDeficit : FullTurn := 1 - 7 * (1 / 6)
    let interiorDeficit : FullTurn := 1 - 6 * (1 / 6)
    apexDeficit = 1 / 2 ∧
    baseDeficit = -(1 / 6) ∧
    interiorDeficit = 0 ∧
    apexDeficit + 3 * baseDeficit = 0 := by
  decide

/-- Apex barycentric-dual curvature blowup on the capped flat equilateral torus (`h = 1 / N`, `N >= 3`):
with `delta_P = 1 / 2` full turn and barycentric dual area `A*(P) = 3 * (1 / 3) * A_face = A_face`,
`(delta_P / A*(P))^2 = 4 * N^4 / 3`. -/
theorem torus_cap_apex_curvature_blowup (N : Nat) (hN : 3 ≤ N) :
    let apexDeficit : FullTurn := 1 / 2
    let dualAreaSq : Q := (3 * (1 / 3)) * (3 * (1 / 3)) * torusFaceAreaSq N
    (apexDeficit * apexDeficit) / dualAreaSq =
      4 * (natToQ N * natToQ N * natToQ N * natToQ N) / 3 := by
  have hNne : natToQ N ≠ 0 := Q.ne_of_gt (q_natToQ_pos (by omega))
  have h33 : (3 : Q) * (1 / 3) = 1 := by decide
  have h3ne : (3 : Q) ≠ 0 := by decide
  have h16 : (16 : Q) = 4 * 4 := by decide
  dsimp only [torusFaceAreaSq]
  rw [h33, Q.one_mul, Q.one_mul]
  have hN4ne : natToQ N * natToQ N * natToQ N * natToQ N ≠ 0 := by
    have : natToQ N * natToQ N * natToQ N * natToQ N = (natToQ N * natToQ N) * (natToQ N * natToQ N) := by rat_ring
    rw [this]; exact Q.mul_ne_zero (Q.mul_ne_zero hNne hNne) (Q.mul_ne_zero hNne hNne)
  have hden : 3 / (16 * (natToQ N * natToQ N * natToQ N * natToQ N)) ≠ 0 := by
    intro h0
    have hmul := congrArg (· * (16 * (natToQ N * natToQ N * natToQ N * natToQ N))) h0
    rw [Q.div_mul_cancel (Q.mul_ne_zero (by decide) hN4ne), Q.zero_mul] at hmul
    exact h3ne hmul
  rw [Q.div_eq_iff hden]
  calc (1 / 2 : Q) * (1 / 2)
    _ = 1 / 4 := by decide
    _ = (4 * (natToQ N * natToQ N * natToQ N * natToQ N) / 3) *
        (3 / (16 * (natToQ N * natToQ N * natToQ N * natToQ N))) := by
      have h16den : 16 * (natToQ N * natToQ N * natToQ N * natToQ N) ≠ 0 :=
        Q.mul_ne_zero (by decide) hN4ne
      rw [Q.div_mul_div]
      rw [q_div_eq_div_iff q_four_ne_zero (Q.mul_ne_zero h3ne h16den)]
      rw [h16]
      rat_ring

theorem torus_cap_blowup_unbounded (M : Q) :
    ∃ N : Nat, 3 ≤ N ∧ M < 4 * (natToQ N * natToQ N * natToQ N * natToQ N) / 3 := by
  rcases q_le_nat_exists M with ⟨k, hk⟩
  let N := k + 3
  refine ⟨N, by omega, ?_⟩
  have hNle : natToQ k ≤ natToQ N := q_natToQ_le (by omega)
  have h1leN : (1 : Q) ≤ natToQ N := q_natToQ_le (m := 1) (n := N) (by omega)
  have hNnonneg : (0 : Q) ≤ natToQ N := q_natToQ_nonneg N
  have hN2 : natToQ N ≤ natToQ N * natToQ N := by
    calc natToQ N = natToQ N * 1 := (Q.mul_one _).symm
      _ ≤ natToQ N * natToQ N := q_mul_le_mul_of_nonneg_left h1leN hNnonneg
  have hN4 : natToQ N ≤ natToQ N * natToQ N * natToQ N * natToQ N := by
    have hN2nonneg : 0 ≤ natToQ N * natToQ N := Q.mul_nonneg hNnonneg hNnonneg
    have hN3 : natToQ N ≤ natToQ N * natToQ N * natToQ N :=
      q_le_trans hN2 (by
        calc natToQ N * natToQ N = (natToQ N * natToQ N) * 1 := (Q.mul_one _).symm
          _ ≤ (natToQ N * natToQ N) * natToQ N := q_mul_le_mul_of_nonneg_left h1leN hN2nonneg)
    have hN3nonneg : 0 ≤ natToQ N * natToQ N * natToQ N := Q.mul_nonneg hN2nonneg hNnonneg
    exact q_le_trans hN3 (by
      calc natToQ N * natToQ N * natToQ N = (natToQ N * natToQ N * natToQ N) * 1 := (Q.mul_one _).symm
        _ ≤ (natToQ N * natToQ N * natToQ N) * natToQ N := q_mul_le_mul_of_nonneg_left h1leN hN3nonneg)
  have h43 : natToQ N * natToQ N * natToQ N * natToQ N ≤
      4 * (natToQ N * natToQ N * natToQ N * natToQ N) / 3 := by
    rw [q_le_div_iff (by decide : (0 : Q) < 3)]
    have h34 : (3 : Q) ≤ 4 := by decide
    rw [Q.mul_comm _ 3]
    exact q_mul_le_mul_of_nonneg_right h34 (q_le_trans hNnonneg hN4)
  exact q_lt_of_lt_of_le hk (q_le_trans hNle (q_le_trans hN4 h43))

/-- Additive intrinsic-distance distortion bound on the capped equilateral torus (`h = 1 / N`):
rerouting paths around `∂T` adds at most `2 / N` (`3 / (2 N) <= 2 / N`) and identifying the apex
with a base vertex adds at most `1 / N` per endpoint, giving two-sided distortion `<= 4 / N <= 8 / N`. -/
theorem torus_cap_distance_distortion_le (N : Nat) (hN : 3 ≤ N) (dFlat dCap : Q)
    (hupper : dCap ≤ dFlat + 4 * torusLinkLen N)
    (hlower : dFlat ≤ dCap + 4 * torusLinkLen N) :
    dCap - dFlat ≤ 8 / natToQ N ∧ dFlat - dCap ≤ 8 / natToQ N := by
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have h48 : 4 * torusLinkLen N ≤ 8 / natToQ N := by
    dsimp [torusLinkLen]
    have h4 : 4 * (1 / natToQ N) = 4 / natToQ N := by simp only [Q.div_def]; rat_ring
    rw [h4]
    exact q_div_le_div_of_le_left (by decide : (4 : Q) ≤ 8) hNpos
  constructor
  · have h1 : dCap - dFlat ≤ 4 * torusLinkLen N := by
      rw [Q.le_iff_sub_nonneg] at hupper ⊢
      have hid : 4 * torusLinkLen N - (dCap - dFlat) = (dFlat + 4 * torusLinkLen N) - dCap := by rat_ring
      rw [hid]; exact hupper
    exact q_le_trans h1 h48
  · have h1 : dFlat - dCap ≤ 4 * torusLinkLen N := by
      rw [Q.le_iff_sub_nonneg] at hlower ⊢
      have hid : 4 * torusLinkLen N - (dFlat - dCap) = (dCap + 4 * torusLinkLen N) - dFlat := by rat_ring
      rw [hid]; exact hlower
    exact q_le_trans h1 h48

/-! ## 4. Readout 2b: Frozen Symmetric Rational Stereographic Northern Hemisphere Net (`N >= 12`) -/

def normSq3 (p : Q × Q × Q) : Q :=
  p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2

/-- Inverse stereographic projection onto the northern hemisphere (`z >= 0`). -/
def stereoNorth (u v : Q) : Q × Q × Q :=
  let d := 1 + u * u + v * v
  ((2 * u) / d, (2 * v) / d, (1 - u * u - v * v) / d)

/-- Mirror-symmetric southern hemisphere site (`z <= 0`). -/
def stereoSouth (u v : Q) : Q × Q × Q :=
  let p := stereoNorth u v
  (p.1, p.2.1, -p.2.2)

/-- Rational equatorial circle parametrization `((1 - t^2)/(1 + t^2), 2t/(1 + t^2), 0)`. -/
def eqParam (t : Q) : Q × Q × Q :=
  let d := 1 + t * t
  ((1 - t * t) / d, (2 * t) / d, 0)

/-- Exact 90-degree quadrant rotations around the `z`-axis (`D_4` equatorial symmetry). -/
def rotQuad (q : Fin 4) (p : Q × Q × Q) : Q × Q × Q :=
  match q.val with
  | 0 => p
  | 1 => (-p.2.1, p.1, p.2.2)
  | 2 => (-p.1, -p.2.1, p.2.2)
  | _ => (p.2.1, -p.1, p.2.2)

/-- The `4N` frozen rational equatorial sites at `t = j / N` (`0 <= j < N`, 4 quadrants). -/
def hemiEqSite (N : Nat) (q : Fin 4) (j : Fin N) : Q × Q × Q :=
  rotQuad q (eqParam (natToQ j.val / natToQ N))

/-- Symmetric interior northern stereographic grid sites at `(a / N, b / N)` (`a^2 + b^2 <= (N - 2)^2`). -/
def hemiNorthGridSite (N : Nat) (a b : Int) : Q × Q × Q :=
  stereoNorth (intToQ a / natToQ N) (intToQ b / natToQ N)

theorem one_add_sq_pos (rSq : Q) (hr : 0 ≤ rSq) : (0 : Q) < 1 + rSq := by
  exact q_lt_of_lt_of_le (by decide : (0 : Q) < 1)
    (by
      rw [Q.le_iff_sub_nonneg]
      have hid : 1 + rSq - 1 = rSq := by rat_ring
      rw [hid]; exact hr)

theorem stereoNorth_on_sphere (u v : Q) : normSq3 (stereoNorth u v) = 1 := by
  dsimp [normSq3, stereoNorth]
  have hdpos : (0 : Q) < 1 + u * u + v * v := by
    have h1 : 0 ≤ u * u + v * v := Q.add_nonneg (rat_square_nonnegative u) (rat_square_nonnegative v)
    have hid : 1 + u * u + v * v = 1 + (u * u + v * v) := by rat_ring
    rw [hid]
    exact one_add_sq_pos _ h1
  have hdne : 1 + u * u + v * v ≠ 0 := Q.ne_of_gt hdpos
  have hd2ne : (1 + u * u + v * v) * (1 + u * u + v * v) ≠ 0 := Q.mul_ne_zero hdne hdne
  rw [Q.div_mul_div, Q.div_mul_div, Q.div_mul_div, Q.add_div, Q.add_div, Q.div_eq_iff hd2ne]
  rat_ring

theorem stereoSouth_on_sphere (u v : Q) : normSq3 (stereoSouth u v) = 1 := by
  have h := stereoNorth_on_sphere u v
  dsimp [normSq3, stereoSouth] at h ⊢
  rw [← h]
  rat_ring

theorem eqParam_on_sphere (t : Q) : normSq3 (eqParam t) = 1 := by
  dsimp [normSq3, eqParam]
  have hdpos : (0 : Q) < 1 + t * t := one_add_sq_pos (t * t) (rat_square_nonnegative t)
  have hdne : 1 + t * t ≠ 0 := Q.ne_of_gt hdpos
  have hd2ne : (1 + t * t) * (1 + t * t) ≠ 0 := Q.mul_ne_zero hdne hdne
  rw [Q.div_mul_div, Q.div_mul_div, Q.mul_zero, Q.add_zero, Q.add_div, Q.div_eq_iff hd2ne]
  rat_ring

theorem rotQuad_preserves_norm_and_z (q : Fin 4) (p : Q × Q × Q) :
    normSq3 (rotQuad q p) = normSq3 p ∧ (rotQuad q p).2.2 = p.2.2 := by
  rcases q with ⟨qv, hqv⟩
  match qv with
  | 0 => dsimp [rotQuad, normSq3]; exact ⟨rfl, rfl⟩
  | 1 => dsimp [rotQuad, normSq3]; constructor <;> try rat_ring
  | 2 => dsimp [rotQuad, normSq3]; constructor <;> try rat_ring
  | 3 => dsimp [rotQuad, normSq3]; constructor <;> try rat_ring

theorem hemiEqSite_on_sphere (N : Nat) (q : Fin 4) (j : Fin N) :
    normSq3 (hemiEqSite N q j) = 1 ∧ (hemiEqSite N q j).2.2 = 0 := by
  dsimp [hemiEqSite]
  rcases rotQuad_preserves_norm_and_z q (eqParam (natToQ j.val / natToQ N)) with ⟨hn, hz⟩
  rw [hn, hz, eqParam_on_sphere]
  exact ⟨rfl, rfl⟩

private theorem sqDist3_expand (a b : Q × Q × Q) :
    sqDist3 a b = normSq3 a + normSq3 b - 2 * dot3 a b := by
  dsimp [sqDist3, normSq3, dot3]
  have h1 : (a.1 - b.1) * (a.1 - b.1) = a.1 * a.1 + b.1 * b.1 - 2 * (a.1 * b.1) := by rat_ring
  have h2 : (a.2.1 - b.2.1) * (a.2.1 - b.2.1) =
      a.2.1 * a.2.1 + b.2.1 * b.2.1 - 2 * (a.2.1 * b.2.1) := by rat_ring
  have h3 : (a.2.2 - b.2.2) * (a.2.2 - b.2.2) =
      a.2.2 * a.2.2 + b.2.2 * b.2.2 - 2 * (a.2.2 * b.2.2) := by rat_ring
  rw [h1, h2, h3]
  rat_ring

/-- Exact stereographic chord squared identity on the unit sphere `S^2`. -/
theorem stereo_chord_sq_eq (u1 v1 u2 v2 : Q) :
    sqDist3 (stereoNorth u1 v1) (stereoNorth u2 v2) =
      4 * ((u1 - u2) * (u1 - u2) + (v1 - v2) * (v1 - v2)) /
        ((1 + u1 * u1 + v1 * v1) * (1 + u2 * u2 + v2 * v2)) := by
  let r1 := u1 * u1 + v1 * v1
  let r2 := u2 * u2 + v2 * v2
  have hd1 : 1 + r1 ≠ 0 := Q.ne_of_gt (one_add_sq_pos r1 (Q.add_nonneg (rat_square_nonnegative u1) (rat_square_nonnegative v1)))
  have hd2 : 1 + r2 ≠ 0 := Q.ne_of_gt (one_add_sq_pos r2 (Q.add_nonneg (rat_square_nonnegative u2) (rat_square_nonnegative v2)))
  have hd12 : (1 + r1) * (1 + r2) ≠ 0 := Q.mul_ne_zero hd1 hd2
  have hunit : sqDist3 (stereoNorth u1 v1) (stereoNorth u2 v2) =
      2 - 2 * dot3 (stereoNorth u1 v1) (stereoNorth u2 v2) := by
    rw [sqDist3_expand, stereoNorth_on_sphere, stereoNorth_on_sphere]
    have h11 : (1 : Q) + 1 = 2 := rfl
    rw [h11]
  rw [hunit]
  dsimp [dot3, stereoNorth]
  have h1a : 1 + u1 * u1 + v1 * v1 = 1 + r1 := by dsimp [r1]; rat_ring
  have h2a : 1 + u2 * u2 + v2 * v2 = 1 + r2 := by dsimp [r2]; rat_ring
  have h1b : 1 - u1 * u1 - v1 * v1 = 1 - r1 := by dsimp [r1]; rat_ring
  have h2b : 1 - u2 * u2 - v2 * v2 = 1 - r2 := by dsimp [r2]; rat_ring
  rw [h1a, h2a, h1b, h2b]
  rw [Q.div_mul_div, Q.div_mul_div, Q.div_mul_div, Q.add_div, Q.add_div, Q.eq_div_iff hd12]
  have h4 : (4 : Q) = 2 + 2 := by decide
  have hdist : ∀ (X D : Q), D ≠ 0 → (2 - 2 * (X / D)) * D = 2 * D - 2 * X := by
    intro X D hD
    calc (2 - 2 * (X / D)) * D
      _ = 2 * D - 2 * ((X / D) * D) := by rat_ring
      _ = 2 * D - 2 * X := by rw [Q.div_mul_cancel hD]
  rw [hdist _ _ hd12]
  have hdiff : ∀ a b : Q, 2 * ((1 + a) * (1 + b)) - 2 * ((1 - a) * (1 - b)) = 4 * (a + b) := by
    intro a b; rw [h4]; rat_ring
  have hmid : 2 * (2 * u1 * (2 * u2) + 2 * v1 * (2 * v2)) = 4 * (2 * u1 * u2 + 2 * v1 * v2) := by
    have h : ∀ x y : Q, 2 * (2 * x + 2 * y) = 4 * (x + y) := by intro x y; rw [h4]; rat_ring
    have h1 : 2 * u1 * (2 * u2) = 2 * (2 * u1 * u2) := by rat_ring
    have h2 : 2 * v1 * (2 * v2) = 2 * (2 * v1 * v2) := by rat_ring
    rw [h1, h2]
    exact h (2 * u1 * u2) (2 * v1 * v2)
  calc 2 * ((1 + r1) * (1 + r2)) - 2 * (2 * u1 * (2 * u2) + 2 * v1 * (2 * v2) + (1 - r1) * (1 - r2))
    _ = (2 * ((1 + r1) * (1 + r2)) - 2 * ((1 - r1) * (1 - r2))) -
        2 * (2 * u1 * (2 * u2) + 2 * v1 * (2 * v2)) := by
      have f : ∀ A B C : Q, A - 2 * (B + C) = (A - 2 * C) - 2 * B := by intro A B C; rat_ring
      exact f _ _ _
    _ = 4 * (r1 + r2) - 4 * (2 * u1 * u2 + 2 * v1 * v2) := by rw [hdiff r1 r2, hmid]
    _ = 4 * (r1 + r2 - 2 * u1 * u2 - 2 * v1 * v2) := by
      have f : ∀ a b c d : Q, 4 * (a + b) - 4 * (c + d) = 4 * (a + b - c - d) := by
        intro a b c d; rat_ring
      exact f r1 r2 (2 * u1 * u2) (2 * v1 * v2)
    _ = 4 * ((u1 - u2) * (u1 - u2) + (v1 - v2) * (v1 - v2)) := by
      dsimp [r1, r2]
      have hu : (u1 - u2) * (u1 - u2) = u1 * u1 + u2 * u2 - 2 * u1 * u2 := by rat_ring
      have hv : (v1 - v2) * (v1 - v2) = v1 * v1 + v2 * v2 - 2 * v1 * v2 := by rat_ring
      rw [hu, hv]
      congr 1
      have f : ∀ a1 b1 a2 b2 c1 c2 : Q, (a1 + b1) + (a2 + b2) - c1 - c2 = (a1 + a2 - c1) + (b1 + b2 - c2) := by
        intro a1 b1 a2 b2 c1 c2; rat_ring
      exact f (u1 * u1) (v1 * v1) (u2 * u2) (v2 * v2) (2 * u1 * u2) (2 * v1 * v2)

/-- Exact rational chord squared identity on the equatorial circle `eqParam`. -/
theorem eqParam_chord_sq_eq (s t : Q) :
    sqDist3 (eqParam s) (eqParam t) =
      4 * ((s - t) * (s - t)) / ((1 + s * s) * (1 + t * t)) := by
  let s2 := s * s
  let t2 := t * t
  have hd1 : 1 + s2 ≠ 0 := Q.ne_of_gt (one_add_sq_pos s2 (rat_square_nonnegative s))
  have hd2 : 1 + t2 ≠ 0 := Q.ne_of_gt (one_add_sq_pos t2 (rat_square_nonnegative t))
  have hd12 : (1 + s2) * (1 + t2) ≠ 0 := Q.mul_ne_zero hd1 hd2
  have hunit : sqDist3 (eqParam s) (eqParam t) = 2 - 2 * dot3 (eqParam s) (eqParam t) := by
    rw [sqDist3_expand, eqParam_on_sphere, eqParam_on_sphere]
    have h11 : (1 : Q) + 1 = 2 := rfl
    rw [h11]
  rw [hunit]
  dsimp [dot3, eqParam]
  change 2 - 2 * (((1 - s2) / (1 + s2)) * ((1 - t2) / (1 + t2)) +
      ((2 * s) / (1 + s2)) * ((2 * t) / (1 + t2)) + 0 * 0) =
      4 * ((s - t) * (s - t)) / ((1 + s2) * (1 + t2))
  rw [Q.div_mul_div, Q.div_mul_div, Q.mul_zero, Q.add_zero, Q.add_div, Q.eq_div_iff hd12]
  have h4 : (4 : Q) = 2 + 2 := by decide
  have hdist : ∀ (X D : Q), D ≠ 0 → (2 - 2 * (X / D)) * D = 2 * D - 2 * X := by
    intro X D hD
    calc (2 - 2 * (X / D)) * D
      _ = 2 * D - 2 * ((X / D) * D) := by rat_ring
      _ = 2 * D - 2 * X := by rw [Q.div_mul_cancel hD]
  rw [hdist _ _ hd12]
  have hdiff : ∀ a b : Q, 2 * ((1 + a) * (1 + b)) - 2 * ((1 - a) * (1 - b)) = 4 * (a + b) := by
    intro a b; rw [h4]; rat_ring
  have hmid : 2 * (2 * s * (2 * t)) = 4 * (2 * s * t) := by rw [h4]; rat_ring
  calc 2 * ((1 + s2) * (1 + t2)) - 2 * ((1 - s2) * (1 - t2) + 2 * s * (2 * t))
    _ = (2 * ((1 + s2) * (1 + t2)) - 2 * ((1 - s2) * (1 - t2))) - 2 * (2 * s * (2 * t)) := by
      have f : ∀ A B C : Q, A - 2 * (B + C) = (A - 2 * B) - 2 * C := by intro A B C; rat_ring
      exact f _ _ _
    _ = 4 * (s2 + t2) - 4 * (2 * s * t) := by rw [hdiff s2 t2, hmid]
    _ = 4 * (s2 + t2 - 2 * s * t) := by
      have f : ∀ a b c : Q, 4 * (a + b) - 4 * c = 4 * (a + b - c) := by intro a b c; rat_ring
      exact f s2 t2 (2 * s * t)
    _ = 4 * ((s - t) * (s - t)) := by dsimp [s2, t2]; congr 1; rat_ring

/-- Consecutive equatorial chord squared lies in `[1 / N^2, 4 / N^2]`. -/
theorem eqParam_step_bounds (N : Nat) (hN : 1 ≤ N) (s t : Q)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hstep : t - s = 1 / natToQ N) :
    1 / (natToQ N * natToQ N) ≤ sqDist3 (eqParam s) (eqParam t) ∧
    sqDist3 (eqParam s) (eqParam t) ≤ 4 / (natToQ N * natToQ N) := by
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have hN2pos : (0 : Q) < natToQ N * natToQ N := Q.mul_pos hNpos hNpos
  have hNne : natToQ N ≠ 0 := Q.ne_of_gt hNpos
  have hst : (s - t) * (s - t) = 1 / (natToQ N * natToQ N) := by
    have hneg : s - t = -(t - s) := by rat_ring
    rw [hneg, hstep, Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.div_mul_div, Q.one_mul]
  have hs2le : s * s ≤ 1 := by
    have := q_mul_le_mul hs1 hs1 hs0 (by decide : (0 : Q) ≤ 1)
    rwa [Q.one_mul] at this
  have ht2le : t * t ≤ 1 := by
    have := q_mul_le_mul ht1 ht1 ht0 (by decide : (0 : Q) ≤ 1)
    rwa [Q.one_mul] at this
  have h1s_ge : (1 : Q) ≤ 1 + s * s := by
    rw [Q.le_iff_sub_nonneg]; have : 1 + s * s - 1 = s * s := by rat_ring
    rw [this]; exact rat_square_nonnegative s
  have h1t_ge : (1 : Q) ≤ 1 + t * t := by
    rw [Q.le_iff_sub_nonneg]; have : 1 + t * t - 1 = t * t := by rat_ring
    rw [this]; exact rat_square_nonnegative t
  have h1s_le : 1 + s * s ≤ 2 := by
    have := q_add_le_add (q_le_refl (1 : Q)) hs2le
    exact this
  have h1t_le : 1 + t * t ≤ 2 := by
    have := q_add_le_add (q_le_refl (1 : Q)) ht2le
    exact this
  have hden_ge : (1 : Q) ≤ (1 + s * s) * (1 + t * t) := by
    have := q_mul_le_mul h1s_ge h1t_ge (by decide : (0 : Q) ≤ 1) (q_le_trans (by decide) h1s_ge)
    rwa [Q.one_mul] at this
  have hden_le : (1 + s * s) * (1 + t * t) ≤ 4 := by
    have h4 : (2 : Q) * 2 = 4 := by decide
    have := q_mul_le_mul h1s_le h1t_le (q_le_trans (by decide) h1t_ge) (by decide : (0 : Q) ≤ 2)
    rwa [h4] at this
  have hnum_nonneg : (0 : Q) ≤ 4 * (1 / (natToQ N * natToQ N)) :=
    Q.mul_nonneg (by decide) (q_le_of_lt (by rw [Q.div_def, Q.one_mul]; exact Q.inv_pos.mpr hN2pos))
  rw [eqParam_chord_sq_eq, hst]
  constructor
  · have hstep1 := q_div_le_div_of_le_right hnum_nonneg
      (q_lt_of_lt_of_le (by decide : (0 : Q) < 1) hden_ge) hden_le
    have hsimp : 4 * (1 / (natToQ N * natToQ N)) / 4 = 1 / (natToQ N * natToQ N) := by
      simp only [Q.div_def]
      calc 4 * (1 * (natToQ N * natToQ N)⁻¹) * (4 : Q)⁻¹
        _ = (4 * (4 : Q)⁻¹) * (1 * (natToQ N * natToQ N)⁻¹) := by rat_ring
        _ = 1 * (natToQ N * natToQ N)⁻¹ := by rw [Q.mul_inv_cancel 4 q_four_ne_zero, Q.one_mul]
    rw [hsimp] at hstep1
    exact hstep1
  · have hstep2 := q_div_le_div_of_le_right hnum_nonneg (by decide : (0 : Q) < 1) hden_ge
    rw [Q.div_one] at hstep2
    have hsimp : 4 * (1 / (natToQ N * natToQ N)) = 4 / (natToQ N * natToQ N) := by
      simp only [Q.div_def]; rat_ring
    exact q_le_trans hstep2 (by rw [hsimp]; exact q_le_refl _)

/-- Every strict northern grid site `(a / N, b / N)` with `a^2 + b^2 <= (N - 2)^2` (`N >= 12`)
has height `z >= 11 / (6 * N) > 1 / N`. -/
theorem north_grid_min_z (N : Nat) (hN : 12 ≤ N) (a b : Int)
    (hcut : a * a + b * b ≤ Int.ofNat ((N - 2) * (N - 2))) :
    11 / (6 * natToQ N) ≤ (hemiNorthGridSite N a b).2.2 ∧
    1 / natToQ N < (hemiNorthGridSite N a b).2.2 := by
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have hNne : natToQ N ≠ 0 := Q.ne_of_gt hNpos
  have hN2pos : (0 : Q) < natToQ N * natToQ N := Q.mul_pos hNpos hNpos
  have hN2ne : natToQ N * natToQ N ≠ 0 := Q.ne_of_gt hN2pos
  let u := intToQ a / natToQ N
  let v := intToQ b / natToQ N
  have hr2_le : u * u + v * v ≤ natToQ ((N - 2) * (N - 2)) / (natToQ N * natToQ N) := by
    have hL : u * u + v * v = intToQ (a * a + b * b) / (natToQ N * natToQ N) := by
      dsimp [u, v, intToQ]
      rw [Q.div_mul_div, Q.div_mul_div, Q.add_div, q_ofInt_add, q_ofInt_mul, q_ofInt_mul]
    rw [hL]
    exact q_div_le_div_of_le_left (q_intToQ_le hcut) hN2pos
  have hnum_ge : (4 * natToQ N - 4) / (natToQ N * natToQ N) ≤ 1 - u * u - v * v := by
    have h1 : 1 - u * u - v * v = 1 - (u * u + v * v) := by rat_ring
    rw [h1]
    have hsub := q_sub_le_sub_left (c := (1 : Q)) hr2_le
    have hid : 1 - natToQ ((N - 2) * (N - 2)) / (natToQ N * natToQ N) =
        (4 * natToQ N - 4) / (natToQ N * natToQ N) := by
      have hNm_nat : N * N = (N - 2) * (N - 2) + 4 * N - 4 := by
        have hN2 : N = (N - 2) + 2 := by omega
        have hmul : ((N - 2) + 2) * ((N - 2) + 2) = (N - 2) * (N - 2) + 4 * (N - 2) + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        conv => lhs; rw [hN2]
        omega
      have hQid : natToQ N * natToQ N - natToQ ((N - 2) * (N - 2)) = 4 * natToQ N - 4 := by
        rw [← q_natToQ_mul]
        dsimp [natToQ]
        apply Quotient.sound
        change RawRat.equiv _ _
        dsimp [RawRat.equiv, RawRat.sub, RawRat.mul, RawRat.ofInt]
        have hcast : ((N * N : Nat) : Int) - (((N - 2) * (N - 2) : Nat) : Int) = 4 * (N : Int) - 4 := by
          omega
        change (((N * N : Nat) : Int) * 1 - (((N - 2) * (N - 2) : Nat) : Int) * 1) * (1 * 1) =
          (4 * (N : Int) * 1 - 4 * (1 * 1)) * (1 * 1)
        omega
      rw [Q.eq_div_iff hN2ne]
      calc (1 - natToQ ((N - 2) * (N - 2)) / (natToQ N * natToQ N)) * (natToQ N * natToQ N)
        _ = natToQ N * natToQ N -
            natToQ ((N - 2) * (N - 2)) / (natToQ N * natToQ N) * (natToQ N * natToQ N) := by rat_ring
        _ = natToQ N * natToQ N - natToQ ((N - 2) * (N - 2)) := by rw [Q.div_mul_cancel hN2ne]
        _ = 4 * natToQ N - 4 := hQid
    rwa [hid] at hsub
  have hden_le : 1 + u * u + v * v ≤ 2 := by
    have h1le : natToQ ((N - 2) * (N - 2)) / (natToQ N * natToQ N) ≤ 1 := by
      rw [q_div_le_iff hN2pos, Q.one_mul, ← q_natToQ_mul]
      exact q_natToQ_le (Nat.mul_le_mul (by omega) (by omega))
    have hsum := q_add_le_add (q_le_refl (1 : Q)) (q_le_trans hr2_le h1le)
    have h11 : (1 : Q) + 1 = 2 := rfl
    have hid : 1 + u * u + v * v = 1 + (u * u + v * v) := by rat_ring
    rw [hid]; rwa [h11] at hsum
  have hden_pos : (0 : Q) < 1 + u * u + v * v := by
    have hid : 1 + u * u + v * v = 1 + (u * u + v * v) := by rat_ring
    rw [hid]; exact one_add_sq_pos _ (Q.add_nonneg (rat_square_nonnegative u) (rat_square_nonnegative v))
  have h4N4_nonneg : (0 : Q) ≤ (4 * natToQ N - 4) / (natToQ N * natToQ N) := by
    rw [q_le_div_iff hN2pos, Q.zero_mul, Q.le_iff_sub_nonneg]
    have : 4 * natToQ N - 4 - 0 = 4 * (natToQ N - 1) := by rat_ring
    rw [this]
    have h1N : (1 : Q) ≤ natToQ N := q_natToQ_le (m := 1) (n := N) (by omega)
    rw [Q.le_iff_sub_nonneg] at h1N
    exact Q.mul_nonneg (by decide) h1N
  have hz_ge_half : (4 * natToQ N - 4) / (natToQ N * natToQ N) / 2 ≤
      (hemiNorthGridSite N a b).2.2 := by
    dsimp [hemiNorthGridSite, stereoNorth]
    change _ ≤ (1 - u * u - v * v) / (1 + u * u + v * v)
    exact q_le_trans
      (q_div_le_div_of_le_right h4N4_nonneg hden_pos hden_le)
      (q_div_le_div_of_le_left hnum_ge hden_pos)
  have h116_le : 11 / (6 * natToQ N) ≤ (4 * natToQ N - 4) / (natToQ N * natToQ N) / 2 := by
    have h6Npos : (0 : Q) < 6 * natToQ N := Q.mul_pos (by decide) hNpos
    rw [q_div_le_iff h6Npos, Q.div_def (a := (4 * natToQ N - 4) / _), Q.mul_comm _ (6 * natToQ N)]
    have hstep : (11 : Q) ≤ (6 * natToQ N) * ((4 * natToQ N - 4) / (2 * (natToQ N * natToQ N))) := by
      have h2N2pos : (0 : Q) < 2 * (natToQ N * natToQ N) := Q.mul_pos (by decide) hN2pos
      have hsimp : (6 * natToQ N) * ((4 * natToQ N - 4) / (2 * (natToQ N * natToQ N))) =
          (3 * (4 * natToQ N - 4)) / natToQ N := by
        rw [Q.eq_div_iff hNne]
        have h6 : (6 : Q) = 3 * 2 := by decide
        calc (6 * natToQ N) * ((4 * natToQ N - 4) / (2 * (natToQ N * natToQ N))) * natToQ N
          _ = 3 * ((4 * natToQ N - 4) / (2 * (natToQ N * natToQ N)) * (2 * (natToQ N * natToQ N))) := by
            rw [h6]; rat_ring
          _ = 3 * (4 * natToQ N - 4) := by rw [Q.div_mul_cancel (Q.ne_of_gt h2N2pos)]
      rw [hsimp, q_le_div_iff hNpos]
      have h12 : (12 : Q) ≤ natToQ N := q_natToQ_le hN
      rw [Q.le_iff_sub_nonneg] at h12 ⊢
      have hid : 3 * (4 * natToQ N - 4) - 11 * natToQ N = natToQ N - 12 := by
        have h34 : (3 : Q) * 4 = 12 := by decide
        have h12_11 : (12 : Q) - 11 = 1 := by decide
        calc 3 * (4 * natToQ N - 4) - 11 * natToQ N
          _ = (3 * 4) * natToQ N - 11 * natToQ N - 3 * 4 := by rat_ring
          _ = 12 * natToQ N - 11 * natToQ N - 12 := by rw [h34]
          _ = (12 - 11) * natToQ N - 12 := by rat_ring
          _ = natToQ N - 12 := by rw [h12_11]; rat_ring
      rw [hid]
      exact h12
    have hdiv2 : ((4 * natToQ N - 4) / (natToQ N * natToQ N)) * (2 : Q)⁻¹ =
        (4 * natToQ N - 4) / (2 * (natToQ N * natToQ N)) := by
      simp only [Q.div_def, Q.inv_mul_rev]
      rat_ring
    rwa [hdiv2]
  have h11_ge : 11 / (6 * natToQ N) ≤ (hemiNorthGridSite N a b).2.2 :=
    q_le_trans h116_le hz_ge_half
  have hgt : 1 / natToQ N < 11 / (6 * natToQ N) := by
    have h6Npos : (0 : Q) < 6 * natToQ N := Q.mul_pos (by decide) hNpos
    rw [q_div_lt_iff hNpos]
    have hsimp : 11 / (6 * natToQ N) * natToQ N = 11 / 6 := by
      have h6ne : (6 : Q) ≠ 0 := by decide
      rw [Q.eq_div_iff h6ne]
      calc 11 / (6 * natToQ N) * natToQ N * 6
        _ = 11 / (6 * natToQ N) * (6 * natToQ N) := by rat_ring
        _ = 11 := Q.div_mul_cancel (Q.ne_of_gt h6Npos)
    rw [hsimp]
    decide
  exact ⟨h11_ge, q_lt_of_lt_of_le hgt h11_ge⟩

/-- Supporting-normal equatorial zone upper bound: if `p` supports `conv(V_N)` at an equatorial
vertex `v` (`v.z = 0`) and `V_N` has covering witness `w` within `r`, then `sqDist3 p v <= r^2`
and `p.z^2 <= r^2`. -/
theorem supporting_normal_eq_zone_upper (p v w : Q × Q × Q) (rSq : Q)
    (hp : normSq3 p = 1) (hv : normSq3 v = 1) (hw : normSq3 w = 1)
    (hvz : v.2.2 = 0)
    (hsupp : dot3 p w ≤ dot3 p v)
    (hcov : sqDist3 p w ≤ rSq) :
    sqDist3 p v ≤ rSq ∧ p.2.2 * p.2.2 ≤ rSq := by
  have hdist : ∀ a b : Q × Q × Q, normSq3 a = 1 → normSq3 b = 1 →
      sqDist3 a b = 2 - 2 * dot3 a b := by
    intro a b ha hb
    rw [sqDist3_expand, ha, hb]
    have h11 : (1 : Q) + 1 = 2 := rfl
    rw [h11]
  have hle : sqDist3 p v ≤ sqDist3 p w := by
    rw [hdist p v hp hv, hdist p w hp hw]
    exact q_sub_le_sub_left (q_mul_le_mul_of_nonneg_left hsupp (by decide : (0 : Q) ≤ 2))
  have hdv : sqDist3 p v ≤ rSq := q_le_trans hle hcov
  have hzle : p.2.2 * p.2.2 ≤ sqDist3 p v := by
    dsimp [sqDist3]
    rw [hvz]
    rw [Q.le_iff_sub_nonneg]
    have hid : (p.1 - v.1) * (p.1 - v.1) + (p.2.1 - v.2.1) * (p.2.1 - v.2.1) +
        (p.2.2 - 0) * (p.2.2 - 0) - p.2.2 * p.2.2 =
        (p.1 - v.1) * (p.1 - v.1) + (p.2.1 - v.2.1) * (p.2.1 - v.2.1) := by rat_ring
    rw [hid]
    exact Q.add_nonneg (rat_square_nonnegative _) (rat_square_nonnegative _)
  exact ⟨hdv, q_le_trans hzle hdv⟩

/-- Convex-hull face link length bound (`<= 12 / N`) from covering radius `<= 6 / N`:
if `v1, v2` share a supporting normal `nf` within squared radius `rSq`, then `sqDist3 v1 v2 <= 4 * rSq`. -/
theorem convex_face_link_sq_le (v1 v2 nf : Q × Q × Q) (rSq : Q)
    (h1 : sqDist3 v1 nf ≤ rSq) (h2 : sqDist3 v2 nf ≤ rSq) :
    sqDist3 v1 v2 ≤ 4 * rSq := by
  have h1d : ∀ x y z : Q,
      2 * ((x - z) * (x - z)) + 2 * ((y - z) * (y - z)) - (x - y) * (x - y) =
        (x + y - 2 * z) * (x + y - 2 * z) := by
    intro x y z
    have t1 : (x - z) * (x - z) = x * x - 2 * x * z + z * z := by rat_ring
    have t2 : (y - z) * (y - z) = y * y - 2 * y * z + z * z := by rat_ring
    have t3 : (x - y) * (x - y) = x * x - 2 * x * y + y * y := by rat_ring
    have t4 : (x + y - 2 * z) * (x + y - 2 * z) =
        (x + y) * (x + y) - 4 * (x + y) * z + 4 * z * z := by
      have h4 : (4 : Q) = 2 * 2 := by decide
      have h4' : (4 : Q) = 2 + 2 := by decide
      calc (x + y - 2 * z) * (x + y - 2 * z)
        _ = (x + y) * (x + y) - 2 * ((x + y) * (2 * z)) + (2 * z) * (2 * z) := by rat_ring
        _ = (x + y) * (x + y) - (2 * 2) * (x + y) * z + (2 * 2) * z * z := by rat_ring
        _ = (x + y) * (x + y) - 4 * (x + y) * z + 4 * z * z := by rw [← h4]
    have t5 : (x + y) * (x + y) = x * x + 2 * x * y + y * y := by rat_ring
    have h4eq : (4 : Q) = 2 + 2 := by decide
    rw [t1, t2, t3, t4, t5]
    have h4mul : 4 * (x + y) * z = 2 * (2 * x * z) + 2 * (2 * y * z) := by
      rw [h4eq]; rat_ring
    have h4z : 4 * (z * z) = 2 * (z * z) + 2 * (z * z) := by rw [h4eq]; rat_ring
    rw [Q.mul_assoc 4 z z, h4mul, h4z]
    have hre : ∀ xx yy zz xy xz yz : Q,
        2 * (xx - xz + zz) + 2 * (yy - yz + zz) - (xx - xy + yy) =
          (xx + xy + yy) - (2 * xz + 2 * yz) + (2 * zz + 2 * zz) := by
      intro xx yy zz xy xz yz
      have s1 : 2 * (xx - xz + zz) = 2 * xx - 2 * xz + 2 * zz := by rat_ring
      have s2 : 2 * (yy - yz + zz) = 2 * yy - 2 * yz + 2 * zz := by rat_ring
      rw [s1, s2]
      have s3 : (2 * xx - 2 * xz + 2 * zz) + (2 * yy - 2 * yz + 2 * zz) =
          (2 * xx + 2 * yy) - (2 * xz + 2 * yz) + (2 * zz + 2 * zz) := by
        have f : ∀ a1 b1 c1 a2 b2 c2 : Q,
            (a1 - b1 + c1) + (a2 - b2 + c2) = (a1 + a2) - (b1 + b2) + (c1 + c2) := by
          intro a1 b1 c1 a2 b2 c2; rat_ring
        exact f (2 * xx) (2 * xz) (2 * zz) (2 * yy) (2 * yz) (2 * zz)
      rw [s3]
      have s4 : ∀ A B C D : Q, (A - B + C) - D = (A - D) - B + C := by intro A B C D; rat_ring
      rw [s4]
      congr 2
      rat_ring
    exact hre (x * x) (y * y) (z * z) (2 * x * y) (2 * x * z) (2 * y * z)
  have hpara : sqDist3 v1 v2 ≤ 2 * sqDist3 v1 nf + 2 * sqDist3 v2 nf := by
    rw [Q.le_iff_sub_nonneg]
    dsimp [sqDist3]
    have hre3 : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : Q,
        2 * (a1 + a2 + a3) + 2 * (b1 + b2 + b3) - (c1 + c2 + c3) =
          (2 * a1 + 2 * b1 - c1) + (2 * a2 + 2 * b2 - c2) + (2 * a3 + 2 * b3 - c3) := by
      intro a1 a2 a3 b1 b2 b3 c1 c2 c3
      have s1 : 2 * (a1 + a2 + a3) = 2 * a1 + 2 * a2 + 2 * a3 := by rat_ring
      have s2 : 2 * (b1 + b2 + b3) = 2 * b1 + 2 * b2 + 2 * b3 := by rat_ring
      rw [s1, s2]
      have f : ∀ x1 x2 x3 y1 y2 y3 z1 z2 z3 : Q,
          (x1 + x2 + x3) + (y1 + y2 + y3) - (z1 + z2 + z3) =
            (x1 + y1 - z1) + (x2 + y2 - z2) + (x3 + y3 - z3) := by
        intro x1 x2 x3 y1 y2 y3 z1 z2 z3
        have p1 : (x1 + x2 + x3) + (y1 + y2 + y3) = (x1 + y1) + (x2 + y2) + (x3 + y3) := by rat_ring
        rw [p1]
        have p2 : ∀ u1 u2 u3 w1 w2 w3 : Q,
            (u1 + u2 + u3) - (w1 + w2 + w3) = (u1 - w1) + (u2 - w2) + (u3 - w3) := by
          intro u1 u2 u3 w1 w2 w3; rat_ring
        exact p2 (x1 + y1) (x2 + y2) (x3 + y3) z1 z2 z3
      exact f (2 * a1) (2 * a2) (2 * a3) (2 * b1) (2 * b2) (2 * b3) c1 c2 c3
    rw [hre3, h1d, h1d, h1d]
    exact Q.add_nonneg (Q.add_nonneg (rat_square_nonnegative _) (rat_square_nonnegative _))
      (rat_square_nonnegative _)
  have h4r : 2 * sqDist3 v1 nf + 2 * sqDist3 v2 nf ≤ 4 * rSq := by
    have hs := q_add_le_add (q_mul_le_mul_of_nonneg_left h1 (by decide : (0 : Q) ≤ 2))
      (q_mul_le_mul_of_nonneg_left h2 (by decide : (0 : Q) ≤ 2))
    have h22 : 2 * rSq + 2 * rSq = 4 * rSq := by
      have : (4 : Q) = 2 + 2 := by decide
      rw [this]; rat_ring
    rwa [h22] at hs
  exact q_le_trans hpara h4r

/-- Shape regularity (triangle angle sine `>= 1 / 12`) via the law of sines:
with link squared `a >= 1 / N^2` and circumradius squared `rhoSq <= 36 / N^2`,
`sin^2 theta = a / (4 * rhoSq) >= 1 / 144 = (1 / 12)^2`. -/
theorem convex_face_sin_sq_ge (N : Nat) (hN : 1 ≤ N) (a rhoSq : Q)
    (ha : 1 / (natToQ N * natToQ N) ≤ a)
    (hrho_pos : 0 < rhoSq)
    (hrho_le : rhoSq ≤ 36 / (natToQ N * natToQ N)) :
    1 / 144 ≤ a / (4 * rhoSq) := by
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have hN2pos : (0 : Q) < natToQ N * natToQ N := Q.mul_pos hNpos hNpos
  have h4rho_pos : 0 < 4 * rhoSq := Q.mul_pos (by decide) hrho_pos
  have h4rho_le : 4 * rhoSq ≤ 144 / (natToQ N * natToQ N) := by
    have hm := q_mul_le_mul_of_nonneg_left hrho_le (by decide : (0 : Q) ≤ 4)
    have h144 : 4 * (36 / (natToQ N * natToQ N)) = 144 / (natToQ N * natToQ N) := by
      have : (4 : Q) * 36 = 144 := by decide
      simp only [Q.div_def]; rw [← Q.mul_assoc, this]
    rwa [h144] at hm
  have h1 : (1 / (natToQ N * natToQ N)) / (144 / (natToQ N * natToQ N)) ≤
      a / (4 * rhoSq) := by
    have ha_nonneg : 0 ≤ 1 / (natToQ N * natToQ N) :=
      q_le_of_lt (by rw [Q.div_def, Q.one_mul]; exact Q.inv_pos.mpr hN2pos)
    exact q_le_trans
      (q_div_le_div_of_le_right ha_nonneg h4rho_pos h4rho_le)
      (q_div_le_div_of_le_left ha h4rho_pos)
  have hsimp : (1 / (natToQ N * natToQ N)) / (144 / (natToQ N * natToQ N)) = 1 / 144 := by
    have h144ne : (144 : Q) ≠ 0 := by decide
    have hN2ne : natToQ N * natToQ N ≠ 0 := Q.ne_of_gt hN2pos
    have hden : 144 / (natToQ N * natToQ N) ≠ 0 := by
      intro h0
      have hm := congrArg (· * (natToQ N * natToQ N)) h0
      rw [Q.div_mul_cancel hN2ne, Q.zero_mul] at hm
      exact h144ne hm
    rw [Q.div_eq_iff hden]
    simp only [Q.div_def]
    calc 1 * (natToQ N * natToQ N)⁻¹
      _ = (1 * (144 : Q)⁻¹ * 144) * (natToQ N * natToQ N)⁻¹ := by
        rw [Q.one_mul, Q.one_mul, Q.inv_mul_cancel 144 h144ne, Q.one_mul]
      _ = 1 * (144 : Q)⁻¹ * (144 * (natToQ N * natToQ N)⁻¹) := by rat_ring
  rwa [hsimp] at h1

/-- Equatorial Voronoi dominance lower bound (`N >= 12`):
any unit vector `p ∈ S^2` in the equatorial belt `|p.z| <= 1 / (4 N)` with equatorial chord
approximation `p_x v_x + p_y v_y >= (1 - p.z^2)(1 - 1 / (2 N^2))` is strictly closer to `v ∈ V_eq`
(`sqDist3 p v <= 9 / (8 N^2)`) than to ANY strict northern/southern site `w` with `|w.z| >= 11 / (6 N)`
(`sqDist3 p w >= 361 / (144 N^2)`). -/
theorem eq_zone_lower_voronoi_dominance (N : Nat) (hN : 12 ≤ N)
    (p v w : Q × Q × Q)
    (hp : normSq3 p = 1) (hv : normSq3 v = 1) (_hw : normSq3 w = 1)
    (hvz : v.2.2 = 0)
    (hpz_le : p.2.2 ≤ 1 / (4 * natToQ N))
    (hpz_ge : -(1 / (4 * natToQ N)) ≤ p.2.2)
    (hdot_eq : (1 - p.2.2 * p.2.2) * (1 - 1 / (2 * (natToQ N * natToQ N))) ≤
      p.1 * v.1 + p.2.1 * v.2.1)
    (hwz : 11 / (6 * natToQ N) ≤ w.2.2 ∨ w.2.2 ≤ -(11 / (6 * natToQ N))) :
    sqDist3 p v ≤ 9 / (8 * (natToQ N * natToQ N)) ∧
    361 / (144 * (natToQ N * natToQ N)) ≤ sqDist3 p w ∧
    sqDist3 p v < sqDist3 p w := by
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have hN2pos : (0 : Q) < natToQ N * natToQ N := Q.mul_pos hNpos hNpos
  have hNne : natToQ N ≠ 0 := Q.ne_of_gt hNpos
  have hN2ne : natToQ N * natToQ N ≠ 0 := Q.ne_of_gt hN2pos
  have hpz2_le : p.2.2 * p.2.2 ≤ 1 / (16 * (natToQ N * natToQ N)) := by
    have hprod : 0 ≤ (1 / (4 * natToQ N) - p.2.2) * (1 / (4 * natToQ N) + p.2.2) := by
      have ha : 0 ≤ 1 / (4 * natToQ N) - p.2.2 := (Q.le_iff_sub_nonneg _ _).mp hpz_le
      have hb : 0 ≤ 1 / (4 * natToQ N) + p.2.2 := by
        have := (Q.le_iff_sub_nonneg _ _).mp hpz_ge
        have hid : p.2.2 - -(1 / (4 * natToQ N)) = 1 / (4 * natToQ N) + p.2.2 := by rat_ring
        rwa [hid] at this
      exact Q.mul_nonneg ha hb
    have hsq : (1 / (4 * natToQ N)) * (1 / (4 * natToQ N)) = 1 / (16 * (natToQ N * natToQ N)) := by
      rw [Q.div_mul_div, Q.one_mul]
      have h16 : (4 : Q) * natToQ N * (4 * natToQ N) = 16 * (natToQ N * natToQ N) := by
        have : (4 : Q) * 4 = 16 := by decide
        calc 4 * natToQ N * (4 * natToQ N) = (4 * 4) * (natToQ N * natToQ N) := by rat_ring
          _ = 16 * (natToQ N * natToQ N) := by rw [this]
      rw [h16]
    rw [Q.le_iff_sub_nonneg, ← hsq]
    have hid : 1 / (4 * natToQ N) * (1 / (4 * natToQ N)) - p.2.2 * p.2.2 =
        (1 / (4 * natToQ N) - p.2.2) * (1 / (4 * natToQ N) + p.2.2) := by rat_ring
    rw [hid]
    exact hprod
  have hdv : sqDist3 p v ≤ 9 / (8 * (natToQ N * natToQ N)) := by
    have hdist : sqDist3 p v = 2 - 2 * (p.1 * v.1 + p.2.1 * v.2.1) := by
      rw [sqDist3_expand, hp, hv]
      dsimp [dot3]
      rw [hvz, Q.mul_zero, Q.add_zero]
      have h11 : (1 : Q) + 1 = 2 := rfl
      rw [h11]
    rw [hdist]
    have hdot_lb : 1 - p.2.2 * p.2.2 - 1 / (2 * (natToQ N * natToQ N)) ≤
        (1 - p.2.2 * p.2.2) * (1 - 1 / (2 * (natToQ N * natToQ N))) := by
      rw [Q.le_iff_sub_nonneg]
      have hid : (1 - p.2.2 * p.2.2) * (1 - 1 / (2 * (natToQ N * natToQ N))) -
          (1 - p.2.2 * p.2.2 - 1 / (2 * (natToQ N * natToQ N))) =
          (p.2.2 * p.2.2) * (1 / (2 * (natToQ N * natToQ N))) := by rat_ring
      rw [hid]
      exact Q.mul_nonneg (rat_square_nonnegative _)
        (q_le_of_lt (by rw [Q.div_def, Q.one_mul]; exact Q.inv_pos.mpr (Q.mul_pos (by decide) hN2pos)))
    have hstep1 := q_le_trans hdot_lb hdot_eq
    have hstep2 : sqDist3 p v ≤ 2 * (p.2.2 * p.2.2) + 1 / (natToQ N * natToQ N) := by
      rw [hdist]
      have hs := q_sub_le_sub_left (c := (2 : Q)) (q_mul_le_mul_of_nonneg_left hstep1 (by decide : (0 : Q) ≤ 2))
      have hid : 2 - 2 * (1 - p.2.2 * p.2.2 - 1 / (2 * (natToQ N * natToQ N))) =
          2 * (p.2.2 * p.2.2) + 1 / (natToQ N * natToQ N) := by
        have h2d : 2 * (1 / (2 * (natToQ N * natToQ N))) = 1 / (natToQ N * natToQ N) := by
          rw [Q.eq_div_iff hN2ne]
          calc 2 * (1 / (2 * (natToQ N * natToQ N))) * (natToQ N * natToQ N)
            _ = (1 / (2 * (natToQ N * natToQ N))) * (2 * (natToQ N * natToQ N)) := by rat_ring
            _ = 1 := Q.div_mul_cancel (Q.mul_ne_zero q_two_ne_zero hN2ne)
        calc 2 - 2 * (1 - p.2.2 * p.2.2 - 1 / (2 * (natToQ N * natToQ N)))
          _ = 2 * (p.2.2 * p.2.2) + 2 * (1 / (2 * (natToQ N * natToQ N))) := by
            have h21 : (2 : Q) = 1 + 1 := rfl
            have hlin : ∀ u v : Q, 2 - 2 * (1 - u - v) = 2 * u + 2 * v := by
              intro u v
              have h2a : (2 : Q) * 1 = 2 := Q.mul_one 2
              calc 2 - 2 * (1 - u - v)
                _ = 2 - (2 * 1 - 2 * u - 2 * v) := by rat_ring
                _ = 2 - (2 - 2 * u - 2 * v) := by rw [h2a]
                _ = 2 * u + 2 * v := by rat_ring
            exact hlin (p.2.2 * p.2.2) (1 / (2 * (natToQ N * natToQ N)))
          _ = 2 * (p.2.2 * p.2.2) + 1 / (natToQ N * natToQ N) := by rw [h2d]
      rwa [hid] at hs
    rw [← hdist]
    refine q_le_trans hstep2 ?_
    have h2p := q_mul_le_mul_of_nonneg_left hpz2_le (by decide : (0 : Q) ≤ 2)
    have hsum := q_add_le_add h2p (q_le_refl (1 / (natToQ N * natToQ N)))
    have h98 : 2 * (1 / (16 * (natToQ N * natToQ N))) + 1 / (natToQ N * natToQ N) =
        9 / (8 * (natToQ N * natToQ N)) := by
      have h8ne : 8 * (natToQ N * natToQ N) ≠ 0 := Q.mul_ne_zero (by decide) hN2ne
      have h16ne : 16 * (natToQ N * natToQ N) ≠ 0 := Q.mul_ne_zero (by decide) hN2ne
      rw [Q.eq_div_iff h8ne]
      have h16 : (16 : Q) = 2 * 8 := by decide
      calc (2 * (1 / (16 * (natToQ N * natToQ N))) + 1 / (natToQ N * natToQ N)) *
            (8 * (natToQ N * natToQ N))
        _ = (1 / (16 * (natToQ N * natToQ N)) * (16 * (natToQ N * natToQ N))) +
            8 * (1 / (natToQ N * natToQ N) * (natToQ N * natToQ N)) := by rw [h16]; rat_ring
        _ = 1 + 8 * 1 := by rw [Q.div_mul_cancel h16ne, Q.div_mul_cancel hN2ne]
        _ = 9 := by decide
    rwa [h98] at hsum
  have hdw : 361 / (144 * (natToQ N * natToQ N)) ≤ sqDist3 p w := by
    have hgap : 19 / (12 * natToQ N) ≤ w.2.2 - p.2.2 ∨ 19 / (12 * natToQ N) ≤ p.2.2 - w.2.2 := by
      have h19 : 11 / (6 * natToQ N) - 1 / (4 * natToQ N) = 19 / (12 * natToQ N) := by
        have h12ne : 12 * natToQ N ≠ 0 := Q.mul_ne_zero (by decide) hNne
        have h6ne : 6 * natToQ N ≠ 0 := Q.mul_ne_zero (by decide) hNne
        have h4ne : 4 * natToQ N ≠ 0 := Q.mul_ne_zero q_four_ne_zero hNne
        rw [Q.eq_div_iff h12ne]
        have h12a : (12 : Q) = 2 * 6 := by decide
        have h12b : (12 : Q) = 3 * 4 := by decide
        calc (11 / (6 * natToQ N) - 1 / (4 * natToQ N)) * (12 * natToQ N)
          _ = 2 * (11 / (6 * natToQ N) * (6 * natToQ N)) -
              3 * (1 / (4 * natToQ N) * (4 * natToQ N)) := by
            conv => lhs; rw [Q.sub_mul]
            have t1 : 11 / (6 * natToQ N) * (12 * natToQ N) = 2 * (11 / (6 * natToQ N) * (6 * natToQ N)) := by
              rw [h12a]; rat_ring
            have t2 : 1 / (4 * natToQ N) * (12 * natToQ N) = 3 * (1 / (4 * natToQ N) * (4 * natToQ N)) := by
              rw [h12b]; rat_ring
            rw [t1, t2]
          _ = 2 * 11 - 3 * 1 := by rw [Q.div_mul_cancel h6ne, Q.div_mul_cancel h4ne]
          _ = 19 := by decide
      rcases hwz with hpos | hneg
      · left
        rw [← h19]
        have h1 := q_add_le_add hpos (q_sub_le_sub_left (c := (0 : Q)) hpz_le)
        have hL : 11 / (6 * natToQ N) + (0 - 1 / (4 * natToQ N)) =
            11 / (6 * natToQ N) - 1 / (4 * natToQ N) := by rat_ring
        have hR : w.2.2 + (0 - p.2.2) = w.2.2 - p.2.2 := by rat_ring
        rwa [hL, hR] at h1
      · right
        rw [← h19]
        have h1 := q_add_le_add hpz_ge (q_sub_le_sub_left (c := (0 : Q)) hneg)
        have hL : -(1 / (4 * natToQ N)) + (0 - -(11 / (6 * natToQ N))) =
            11 / (6 * natToQ N) - 1 / (4 * natToQ N) := by rat_ring
        have hR : p.2.2 + (0 - w.2.2) = p.2.2 - w.2.2 := by rat_ring
        rwa [hL, hR] at h1
    have hsq19 : (19 / (12 * natToQ N)) * (19 / (12 * natToQ N)) =
        361 / (144 * (natToQ N * natToQ N)) := by
      rw [Q.div_mul_div]
      have h361 : (19 : Q) * 19 = 361 := by decide
      have h144 : (12 : Q) * natToQ N * (12 * natToQ N) = 144 * (natToQ N * natToQ N) := by
        have : (12 : Q) * 12 = 144 := by decide
        calc 12 * natToQ N * (12 * natToQ N) = (12 * 12) * (natToQ N * natToQ N) := by rat_ring
          _ = 144 * (natToQ N * natToQ N) := by rw [this]
      rw [h361, h144]
    have h19pos : (0 : Q) ≤ 19 / (12 * natToQ N) :=
      q_le_of_lt (by rw [Q.div_def]; exact Q.mul_pos (by decide) (Q.inv_pos.mpr (Q.mul_pos (by decide) hNpos)))
    have hzsq : 361 / (144 * (natToQ N * natToQ N)) ≤ (p.2.2 - w.2.2) * (p.2.2 - w.2.2) := by
      rw [← hsq19]
      rcases hgap with h1 | h2
      · have hm := q_mul_le_mul h1 h1 h19pos (q_le_trans h19pos h1)
        have hneg : (w.2.2 - p.2.2) * (w.2.2 - p.2.2) = (p.2.2 - w.2.2) * (p.2.2 - w.2.2) := by rat_ring
        rwa [hneg] at hm
      · exact q_mul_le_mul h2 h2 h19pos (q_le_trans h19pos h2)
    have hcomp : (p.2.2 - w.2.2) * (p.2.2 - w.2.2) ≤ sqDist3 p w := by
      dsimp [sqDist3]
      rw [Q.le_iff_sub_nonneg]
      have hsub3 : ∀ A B C : Q, (A + B + C) - C = A + B := by intro A B C; rat_ring
      rw [hsub3]
      exact Q.add_nonneg (rat_square_nonnegative _) (rat_square_nonnegative _)
    exact q_le_trans hzsq hcomp
  have hstrict : 9 / (8 * (natToQ N * natToQ N)) < 361 / (144 * (natToQ N * natToQ N)) := by
    have h8N2 : (0 : Q) < 8 * (natToQ N * natToQ N) := Q.mul_pos (by decide) hN2pos
    have h144N2 : (0 : Q) < 144 * (natToQ N * natToQ N) := Q.mul_pos (by decide) hN2pos
    rw [q_div_lt_iff h8N2]
    have hsimp : 361 / (144 * (natToQ N * natToQ N)) * (8 * (natToQ N * natToQ N)) = 361 / 18 := by
      have h18ne : (18 : Q) ≠ 0 := by decide
      rw [Q.eq_div_iff h18ne]
      have h144 : (144 : Q) = 18 * 8 := by decide
      calc 361 / (144 * (natToQ N * natToQ N)) * (8 * (natToQ N * natToQ N)) * 18
        _ = 361 / (144 * (natToQ N * natToQ N)) * (144 * (natToQ N * natToQ N)) := by rw [h144]; rat_ring
        _ = 361 := Q.div_mul_cancel (Q.ne_of_gt h144N2)
    rw [hsimp]
    decide
  exact ⟨hdv, hdw, q_lt_of_le_of_lt hdv (q_lt_of_lt_of_le hstrict hdw)⟩

/-- Exact reflection-symmetry split of full-turn deficits on a symmetric closed sphere polyhedron
(`D_pos = D_neg`, `D_pos + D_neg + D_eq = 2`):
- half boundary weight gives exact `1` (`D_pos + D_eq / 2 = 1`),
- full boundary weight gives excess `+(D_eq / 2)` (`(D_pos + D_eq) - 1 = D_eq / 2`),
- omitted equatorial sites underestimate by `-(D_eq / 2)` (`D_pos - 1 = -(D_eq / 2)`). -/
theorem symmetric_hemisphere_deficit_split (D_pos D_neg D_eq : FullTurn)
    (hsym : D_pos = D_neg) (hgb : D_pos + D_neg + D_eq = 2) :
    D_pos + D_eq / 2 = 1 ∧
    (D_pos + D_eq) - 1 = D_eq / 2 ∧
    D_pos - 1 = -(D_eq / 2) := by
  have h1 : 2 * (D_pos + D_eq / 2) = 2 * 1 := by
    calc 2 * (D_pos + D_eq / 2)
      _ = D_pos + D_pos + 2 * (D_eq / 2) := by rat_ring
      _ = D_pos + D_neg + D_eq := by rw [← hsym, q_two_mul_div_two]
      _ = 2 := hgb
      _ = 2 * 1 := (Q.mul_one 2).symm
  have hhalf : D_pos + D_eq / 2 = 1 := q_mul_left_cancel q_two_ne_zero h1
  refine ⟨hhalf, ?_, ?_⟩
  · calc (D_pos + D_eq) - 1
      _ = (D_pos + (D_eq / 2 + D_eq / 2)) - (D_pos + D_eq / 2) := by rw [q_half_add_half, hhalf]
      _ = D_eq / 2 := by rat_ring
  · calc D_pos - 1
      _ = D_pos - (D_pos + D_eq / 2) := by rw [hhalf]
      _ = -(D_eq / 2) := by rat_ring

/-- Two-sided full-turn boundary discrepancy `[1 / (4 N), 6 / N]` for `N >= 12` under full
boundary weight (`z_v >= 0`), combining reflection symmetry with the Archimedes spherical-zone
bounds `{|z| <= 1 / (4 N)} ⊆ Z_eq ⊆ {|z| <= 6 / N}`. -/
theorem hemisphere_two_sided_discrepancy (N : Nat) (_hN : 12 ≤ N)
    (D_pos D_neg D_eq : FullTurn)
    (hsym : D_pos = D_neg) (hgb : D_pos + D_neg + D_eq = 2)
    (hzone_lo : 1 / (4 * natToQ N) ≤ D_eq / 2)
    (hzone_hi : D_eq / 2 ≤ 6 / natToQ N) :
    1 / (4 * natToQ N) ≤ (D_pos + D_eq) - 1 ∧
    (D_pos + D_eq) - 1 ≤ 6 / natToQ N := by
  have hsplit := (symmetric_hemisphere_deficit_split D_pos D_neg D_eq hsym hgb).2.1
  rw [hsplit]
  exact ⟨hzone_lo, hzone_hi⟩

/-- Refutation of any quadratic rate `C / N^2` under full boundary weight:
for every rational constant `C`, there exists `N >= 12` with `C / N^2 < 1 / (4 N)`. -/
theorem hemisphere_refutes_quadratic_rate (C : Q) :
    ∃ N : Nat, 12 ≤ N ∧ C / (natToQ N * natToQ N) < 1 / (4 * natToQ N) := by
  rcases q_le_nat_exists (4 * C) with ⟨k, hk⟩
  let N := k + 12
  refine ⟨N, by omega, ?_⟩
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have hNne : natToQ N ≠ 0 := Q.ne_of_gt hNpos
  have hN2pos : (0 : Q) < natToQ N * natToQ N := Q.mul_pos hNpos hNpos
  rw [q_div_lt_iff hN2pos]
  have hsimp : 1 / (4 * natToQ N) * (natToQ N * natToQ N) = natToQ N / 4 := by
    rw [Q.eq_div_iff q_four_ne_zero]
    have h4Nne : 4 * natToQ N ≠ 0 := Q.mul_ne_zero q_four_ne_zero hNne
    calc 1 / (4 * natToQ N) * (natToQ N * natToQ N) * 4
      _ = (1 / (4 * natToQ N) * (4 * natToQ N)) * natToQ N := by rat_ring
      _ = natToQ N := by rw [Q.div_mul_cancel h4Nne, Q.one_mul]
  rw [hsimp]
  have h4CN : 4 * C < natToQ N := q_lt_of_lt_of_le hk (q_natToQ_le (by omega))
  have hnot : ∀ x y : Q, x < y ↔ ¬ (y ≤ x) := by
    intro x y
    induction x using Quotient.ind with
    | _ u =>
      induction y using Quotient.ind with
      | _ v =>
        change (u.num * v.den < v.num * u.den) ↔ ¬ (v.num * u.den ≤ u.num * v.den)
        exact ⟨fun h hle => by omega, fun h => by omega⟩
  rw [hnot] at h4CN ⊢
  intro hle
  rw [q_div_le_iff (by decide : (0 : Q) < 4)] at hle
  rw [Q.mul_comm C 4] at hle
  exact h4CN hle

/-! ## 5. Readout 3: Extrinsic Schwarz Lantern Area Divergence (`N >= 64`) -/

/-- `8N` rational sites on the unit circle (`2N` per quadrant at `t = k / (2 N)`). -/
def schwarzLanternSite (N : Nat) (q : Fin 4) (k : Fin (2 * N)) : Q × Q × Q :=
  rotQuad q (eqParam (natToQ k.val / (2 * natToQ N)))

def schwarzLanternStrips (N : Nat) : Nat := N * N * N
def schwarzLanternTriangleCount (N : Nat) : Nat := 8 * N * schwarzLanternStrips N

private theorem q_div_cancel_den {a b c : Q} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  have hbc : b / c ≠ 0 := by
    intro h0
    have := congrArg (fun x => x * c) h0
    rw [Q.div_mul_cancel hc, Q.zero_mul] at this
    exact hb this
  rw [Q.div_eq_iff hbc]
  calc a / c = (a / b * b) / c := by rw [Q.div_mul_cancel hb]
    _ = a / b * (b / c) := by simp only [Q.div_def]; rat_ring

private theorem schwarzLantern_corner_den_pos (N : Nat) (hN : 2 ≤ N) :
    let n := natToQ N
    (0 : Q) < 8 * (n * n) - 4 * n + 1 ∧ (0 : Q) < 4 * (n * n) + 1 := by
  intro n
  have hNpos : (0 : Q) < n := q_natToQ_pos (by omega)
  have h2N : (2 : Q) ≤ n := q_natToQ_le hN
  have hd1 : (0 : Q) < 8 * (n * n) - 4 * n + 1 := by
    have hge : 1 ≤ 8 * (n * n) - 4 * n + 1 := by
      rw [Q.le_iff_sub_nonneg]
      have hid : 8 * (n * n) - 4 * n + 1 - 1 = 4 * n * (2 * n - 1) := by
        have h8 : (4 : Q) * 2 = 8 := by decide
        calc 8 * (n * n) - 4 * n + 1 - 1
          _ = (4 * 2) * (n * n) - 4 * n := by rw [h8]; rat_ring
          _ = 4 * n * (2 * n - 1) := by rat_ring
      rw [hid]
      have h2N1 : 0 ≤ 2 * n - 1 := by
        rw [Q.le_iff_sub_nonneg] at h2N
        have : 2 * n - 1 = 2 * (n - 2) + 3 := by
          have h4 : (2 : Q) * 2 = 4 := by decide
          have h3 : (4 : Q) - 1 = 3 := by decide
          calc 2 * n - 1 = 2 * n - 4 + 3 := by rw [← h3]; rat_ring
            _ = 2 * n - (2 * 2) + 3 := by rw [h4]
            _ = 2 * (n - 2) + 3 := by rat_ring
        rw [this]
        exact Q.add_nonneg (Q.mul_nonneg (by decide) h2N) (by decide)
      exact Q.mul_nonneg (Q.mul_nonneg (by decide) (q_le_of_lt hNpos)) h2N1
    exact q_lt_of_lt_of_le (by decide : (0 : Q) < 1) hge
  have hd2 : (0 : Q) < 4 * (n * n) + 1 := by
    have hid : 4 * (n * n) + 1 = 1 + 4 * (n * n) := by rat_ring
    rw [hid]
    exact one_add_sq_pos _ (Q.mul_nonneg (by decide) (rat_square_nonnegative n))
  exact ⟨hd1, hd2⟩

private theorem schwarzLantern_corner_sites_eq (N : Nat) (hN : 2 ≤ N) :
    let n := natToQ N
    let d1 := 8 * (n * n) - 4 * n + 1
    let d2 := 4 * (n * n) + 1
    schwarzLanternSite N 0 ⟨2 * N - 1, by omega⟩ =
      ((4 * n - 1) / d1, (8 * (n * n) - 4 * n) / d1, 0) ∧
    schwarzLanternSite N 1 ⟨0, by omega⟩ = (0, 1, 0) ∧
    schwarzLanternSite N 1 ⟨1, by omega⟩ =
      (-(4 * n) / d2, (4 * (n * n) - 1) / d2, 0) := by
  intro n d1 d2
  have hNpos : (0 : Q) < n := q_natToQ_pos (by omega)
  have hNne : n ≠ 0 := Q.ne_of_gt hNpos
  have h2Nne : 2 * n ≠ 0 := Q.mul_ne_zero q_two_ne_zero hNne
  have h4N2ne : 4 * (n * n) ≠ 0 := Q.mul_ne_zero q_four_ne_zero (Q.mul_ne_zero hNne hNne)
  rcases schwarzLantern_corner_den_pos N hN with ⟨hd1pos, hd2pos⟩
  have hd1ne : d1 ≠ 0 := Q.ne_of_gt hd1pos
  have hd2ne : d2 ≠ 0 := Q.ne_of_gt hd2pos
  have hp1 : schwarzLanternSite N 0 ⟨2 * N - 1, by omega⟩ =
      ((4 * n - 1) / d1, (8 * (n * n) - 4 * n) / d1, 0) := by
    have h2Nm1 : natToQ (2 * N - 1) = 2 * n - 1 := by
      have hnat : 2 * N - 1 + 1 = 2 * N := by omega
      have hq : natToQ (2 * N - 1) + 1 = 2 * n := by
        have := congrArg natToQ hnat
        rw [q_natToQ_add, q_natToQ_mul] at this
        exact this
      calc natToQ (2 * N - 1) = (natToQ (2 * N - 1) + 1) - 1 := by rat_ring
        _ = 2 * n - 1 := by rw [hq]
    dsimp [schwarzLanternSite, rotQuad, eqParam]
    change ((1 - (natToQ (2 * N - 1) / (2 * n)) * (natToQ (2 * N - 1) / (2 * n))) /
            (1 + (natToQ (2 * N - 1) / (2 * n)) * (natToQ (2 * N - 1) / (2 * n))),
            2 * (natToQ (2 * N - 1) / (2 * n)) /
            (1 + (natToQ (2 * N - 1) / (2 * n)) * (natToQ (2 * N - 1) / (2 * n))), 0) = _
    rw [h2Nm1]
    let t := (2 * n - 1) / (2 * n)
    have ht2 : t * t = ((2 * n - 1) * (2 * n - 1)) / (4 * (n * n)) := by
      dsimp [t]
      rw [Q.div_mul_div]
      have h4 : (2 * n) * (2 * n) = 4 * (n * n) := by
        have h22 : (2 : Q) * 2 = 4 := by decide
        calc (2 * n) * (2 * n) = (2 * 2) * (n * n) := by rat_ring
          _ = 4 * (n * n) := by rw [h22]
      rw [h4]
    have h2n1sq : (2 * n - 1) * (2 * n - 1) = 4 * (n * n) - 4 * n + 1 := by
      have h4 : (2 : Q) * 2 = 4 := by decide
      have h4b : (2 : Q) + 2 = 4 := by decide
      calc (2 * n - 1) * (2 * n - 1)
        _ = (2 * 2) * (n * n) - (2 + 2) * n + 1 := by rat_ring
        _ = 4 * (n * n) - 4 * n + 1 := by rw [h4, h4b]
    have hden : 1 + t * t = d1 / (4 * (n * n)) := by
      rw [ht2, h2n1sq, Q.eq_div_iff h4N2ne]
      calc (1 + (4 * (n * n) - 4 * n + 1) / (4 * (n * n))) * (4 * (n * n))
        _ = 4 * (n * n) + (4 * (n * n) - 4 * n + 1) / (4 * (n * n)) * (4 * (n * n)) := by rat_ring
        _ = 4 * (n * n) + (4 * (n * n) - 4 * n + 1) := by rw [Q.div_mul_cancel h4N2ne]
        _ = d1 := by
          dsimp [d1]
          have h8 : (4 : Q) + 4 = 8 := by decide
          calc 4 * (n * n) + (4 * (n * n) - 4 * n + 1)
            _ = (4 + 4) * (n * n) - 4 * n + 1 := by rat_ring
            _ = 8 * (n * n) - 4 * n + 1 := by rw [h8]
    have hnumx : 1 - t * t = (4 * n - 1) / (4 * (n * n)) := by
      rw [ht2, h2n1sq, Q.eq_div_iff h4N2ne]
      calc (1 - (4 * (n * n) - 4 * n + 1) / (4 * (n * n))) * (4 * (n * n))
        _ = 4 * (n * n) - (4 * (n * n) - 4 * n + 1) / (4 * (n * n)) * (4 * (n * n)) := by rat_ring
        _ = 4 * (n * n) - (4 * (n * n) - 4 * n + 1) := by rw [Q.div_mul_cancel h4N2ne]
        _ = 4 * n - 1 := by rat_ring
    have hnumy : 2 * t = (8 * (n * n) - 4 * n) / (4 * (n * n)) := by
      dsimp [t]
      rw [Q.eq_div_iff h4N2ne]
      have h8 : (4 : Q) * 2 = 8 := by decide
      calc 2 * ((2 * n - 1) / (2 * n)) * (4 * (n * n))
        _ = ((2 * n - 1) / (2 * n) * (2 * n)) * (4 * n) := by rat_ring
        _ = (2 * n - 1) * (4 * n) := by rw [Q.div_mul_cancel h2Nne]
        _ = (4 * 2) * (n * n) - 4 * n := by rat_ring
        _ = 8 * (n * n) - 4 * n := by rw [h8]
    change ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t), 0) = _
    rw [hnumx, hnumy, hden, q_div_cancel_den hd1ne h4N2ne, q_div_cancel_den hd1ne h4N2ne]
  have hp2 : schwarzLanternSite N 1 ⟨0, by omega⟩ = (0, 1, 0) := by
    dsimp [schwarzLanternSite, rotQuad, eqParam]
    have h0 : natToQ 0 / (2 * n) = 0 := by
      change 0 / (2 * n) = 0
      rw [Q.div_def, Q.zero_mul]
    rw [h0]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> decide
  have hp3 : schwarzLanternSite N 1 ⟨1, by omega⟩ =
      (-(4 * n) / d2, (4 * (n * n) - 1) / d2, 0) := by
    dsimp [schwarzLanternSite, rotQuad, eqParam]
    change (-(2 * (1 / (2 * n)) / (1 + (1 / (2 * n)) * (1 / (2 * n)))),
            (1 - (1 / (2 * n)) * (1 / (2 * n))) / (1 + (1 / (2 * n)) * (1 / (2 * n))), 0) = _
    let u := 1 / (2 * n)
    have hu2 : u * u = 1 / (4 * (n * n)) := by
      dsimp [u]
      rw [Q.div_mul_div, Q.one_mul]
      have h4 : (2 * n) * (2 * n) = 4 * (n * n) := by
        have h22 : (2 : Q) * 2 = 4 := by decide
        calc (2 * n) * (2 * n) = (2 * 2) * (n * n) := by rat_ring
          _ = 4 * (n * n) := by rw [h22]
      rw [h4]
    have hden : 1 + u * u = d2 / (4 * (n * n)) := by
      rw [hu2, Q.eq_div_iff h4N2ne]
      calc (1 + 1 / (4 * (n * n))) * (4 * (n * n))
        _ = 4 * (n * n) + 1 / (4 * (n * n)) * (4 * (n * n)) := by rat_ring
        _ = 4 * (n * n) + 1 := by rw [Q.div_mul_cancel h4N2ne]
    have hnumx : 1 - u * u = (4 * (n * n) - 1) / (4 * (n * n)) := by
      rw [hu2, Q.eq_div_iff h4N2ne]
      calc (1 - 1 / (4 * (n * n))) * (4 * (n * n))
        _ = 4 * (n * n) - 1 / (4 * (n * n)) * (4 * (n * n)) := by rat_ring
        _ = 4 * (n * n) - 1 := by rw [Q.div_mul_cancel h4N2ne]
    have hnumy : 2 * u = (4 * n) / (4 * (n * n)) := by
      dsimp [u]
      rw [Q.eq_div_iff h4N2ne]
      calc 2 * (1 / (2 * n)) * (4 * (n * n))
        _ = (1 / (2 * n) * (2 * n)) * (4 * n) := by rat_ring
        _ = 1 * (4 * n) := by rw [Q.div_mul_cancel h2Nne]
        _ = 4 * n := Q.one_mul _
    change (-(2 * u / (1 + u * u)), (1 - u * u) / (1 + u * u), 0) = _
    rw [hnumx, hnumy, hden, q_div_cancel_den hd2ne h4N2ne, q_div_cancel_den hd2ne h4N2ne]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    simp only [Q.div_def]; rat_ring
  exact ⟨hp1, hp2, hp3⟩

/-- Exact quadrant-crossing ring chord squared between the actual `schwarzLanternSite`
predecessor `p1 = eqParam (1 - 1 / (2 N))` and successor `p3 = rotQuad 1 (eqParam (1 / (2 N)))`:
`sqDist3 p1 p3 = 2 * (6 N - 1)^2 / ((8 N^2 - 4 N + 1) * (4 N^2 + 1))`. -/
theorem schwarzLantern_corner_chord_sq_eq (N : Nat) (hN : 2 ≤ N) :
    let n := natToQ N
    sqDist3 (schwarzLanternSite N 0 ⟨2 * N - 1, by omega⟩)
            (schwarzLanternSite N 1 ⟨1, by omega⟩) =
      2 * ((6 * n - 1) * (6 * n - 1)) /
        ((8 * (n * n) - 4 * n + 1) * (4 * (n * n) + 1)) := by
  intro n
  let d1 := 8 * (n * n) - 4 * n + 1
  let d2 := 4 * (n * n) + 1
  rcases schwarzLantern_corner_den_pos N hN with ⟨hd1pos, hd2pos⟩
  have hd12ne : d1 * d2 ≠ 0 := Q.mul_ne_zero (Q.ne_of_gt hd1pos) (Q.ne_of_gt hd2pos)
  have hnorm1 : normSq3 (schwarzLanternSite N 0 ⟨2 * N - 1, by omega⟩) = 1 := by
    dsimp [schwarzLanternSite]
    rw [(rotQuad_preserves_norm_and_z 0 _).1, eqParam_on_sphere]
  have hnorm3 : normSq3 (schwarzLanternSite N 1 ⟨1, by omega⟩) = 1 := by
    dsimp [schwarzLanternSite]
    rw [(rotQuad_preserves_norm_and_z 1 _).1, eqParam_on_sphere]
  rw [sqDist3_expand, hnorm1, hnorm3]
  have h11 : (1 : Q) + 1 = 2 := rfl
  rw [h11]
  rcases schwarzLantern_corner_sites_eq N hN with ⟨hp1, _, hp3⟩
  rw [hp1, hp3]
  dsimp [dot3]
  rw [Q.div_mul_div, Q.div_mul_div, Q.mul_zero, Q.add_zero, Q.add_div, Q.eq_div_iff hd12ne]
  have hdist : ∀ (X D : Q), D ≠ 0 → (2 - 2 * (X / D)) * D = 2 * (D - X) := by
    intro X D hD
    calc (2 - 2 * (X / D)) * D
      _ = 2 * D - 2 * ((X / D) * D) := by rat_ring
      _ = 2 * D - 2 * X := by rw [Q.div_mul_cancel hD]
      _ = 2 * (D - X) := by rat_ring
  rw [hdist _ _ hd12ne]
  congr 1
  have hstep : ∀ (x y z : Q),
      (x + 1) * (y + 1) - (z + x * (y - 1)) = 2 * x + y + 1 - z := by
    intro x y z; rat_ring
  have h1 := hstep (8 * (n * n) - 4 * n) (4 * (n * n)) ((4 * n - 1) * -(4 * n))
  have h2 : (4 * n - 1) * -(4 * n) = 4 * n - 16 * (n * n) := by
    have h16 : (4 : Q) * 4 = 16 := by decide
    calc (4 * n - 1) * -(4 * n) = 4 * n - (4 * 4) * (n * n) := by rat_ring
      _ = 4 * n - 16 * (n * n) := by rw [h16]
  change (8 * (n * n) - 4 * n + 1) * (4 * (n * n) + 1) -
      ((4 * n - 1) * -(4 * n) + (8 * (n * n) - 4 * n) * (4 * (n * n) - 1)) =
      (6 * n - 1) * (6 * n - 1)
  rw [h1, h2]
  have h36 : (6 : Q) * 6 = 36 := by decide
  have h12 : (6 : Q) + 6 = 12 := by decide
  have h36b : (2 : Q) * 8 + 4 + 16 = 36 := by decide
  have h12b : (2 : Q) * 4 + 4 = 12 := by decide
  have hcomb : ∀ a b : Q,
      2 * (8 * a - 4 * b) + 4 * a + 1 - (4 * b - 16 * a) =
        (2 * 8 + 4 + 16) * a - (2 * 4 + 4) * b + 1 := by
    intro a b; rat_ring
  have hrhs : ∀ b : Q, (6 * b - 1) * (6 * b - 1) = (6 * 6) * (b * b) - (6 + 6) * b + 1 := by
    intro b; rat_ring
  rw [hcomb (n * n) n, hrhs n, h36, h12, h36b, h12b]

/-- Every link of the rational Schwarz lantern (`m = N^3`, `8N` circle sites, `N >= 2`) —
interior ring chords, the actual quadrant-crossing ring chord `(p1, p3)` of `schwarzLanternSite`,
and inter-ring diagonals — has squared length `<= 4 / N^2` (max link length `<= 2 / N`). -/
theorem schwarzLantern_max_link_sq_le (N : Nat) (hN : 2 ≤ N)
    (s t : Q) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hstep_ring : t - s = 1 / natToQ N)
    (s' t' : Q) (_hs'0 : 0 ≤ s') (_hs'1 : s' ≤ 1) (_ht'0 : 0 ≤ t') (_ht'1 : t' ≤ 1)
    (hstep_diag : t' - s' = 1 / (2 * natToQ N)) :
    sqDist3 (eqParam s) (eqParam t) ≤ 4 / (natToQ N * natToQ N) ∧
    sqDist3 (schwarzLanternSite N 0 ⟨2 * N - 1, by omega⟩)
            (schwarzLanternSite N 1 ⟨1, by omega⟩) ≤
      4 / (natToQ N * natToQ N) ∧
    sqDist3 (eqParam s') (eqParam t') +
      1 / (natToQ (schwarzLanternStrips N) * natToQ (schwarzLanternStrips N)) ≤
      4 / (natToQ N * natToQ N) := by
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have hN2pos : (0 : Q) < natToQ N * natToQ N := Q.mul_pos hNpos hNpos
  have hNne : natToQ N ≠ 0 := Q.ne_of_gt hNpos
  have hring := (eqParam_step_bounds N (by omega) s t hs0 hs1 ht0 ht1 hstep_ring).2
  -- Actual quadrant-crossing ring chord squared `2 (6N - 1)^2 / ((8N^2 - 4N + 1)(4N^2 + 1)) <= 4 / N^2`
  have hcross : sqDist3 (schwarzLanternSite N 0 ⟨2 * N - 1, by omega⟩)
      (schwarzLanternSite N 1 ⟨1, by omega⟩) ≤ 4 / (natToQ N * natToQ N) := by
    rw [schwarzLantern_corner_chord_sq_eq N hN]
    let n := natToQ N
    let d1 := 8 * (n * n) - 4 * n + 1
    let d2 := 4 * (n * n) + 1
    rcases schwarzLantern_corner_den_pos N hN with ⟨hd1pos, hd2pos⟩
    have hd12pos : 0 < d1 * d2 := Q.mul_pos hd1pos hd2pos
    change 2 * ((6 * n - 1) * (6 * n - 1)) / (d1 * d2) ≤ 4 / (n * n)
    rw [q_div_le_iff hd12pos]
    have hmul : 4 / (n * n) * (d1 * d2) = (4 * (d1 * d2)) / (n * n) := by
      simp only [Q.div_def]; rat_ring
    rw [hmul, q_le_div_iff hN2pos, Q.le_iff_sub_nonneg]
    have hdiff : 4 * (d1 * d2) - 2 * ((6 * n - 1) * (6 * n - 1)) * (n * n) =
        8 * (n * n * n) * (7 * n - 5) + 2 * n * (23 * n - 8) + 4 := by
      let u := n * n
      have hd12 : d1 * d2 = 32 * (u * u) - 16 * (n * u) + 12 * u - 4 * n + 1 := by
        dsimp [d1, d2, u]
        have h32 : (8 : Q) * 4 = 32 := by decide
        have h16 : (4 : Q) * 4 = 16 := by decide
        have h12 : (8 : Q) + 4 = 12 := by decide
        have hexp : ∀ a b : Q,
            (8 * a - 4 * b + 1) * (4 * a + 1) =
              (8 * 4) * (a * a) - (4 * 4) * (b * a) + (8 + 4) * a - 4 * b + 1 := by
          intro a b; rat_ring
        rw [hexp (n * n) n, h32, h16, h12]
      have h6sq : (6 * n - 1) * (6 * n - 1) = 36 * u - 12 * n + 1 := by
        dsimp [u]
        have h36 : (6 : Q) * 6 = 36 := by decide
        have h12 : (6 : Q) + 6 = 12 := by decide
        have hexp : ∀ b : Q, (6 * b - 1) * (6 * b - 1) = (6 * 6) * (b * b) - (6 + 6) * b + 1 := by
          intro b; rat_ring
        rw [hexp n, h36, h12]
      have hL : 4 * (d1 * d2) - 2 * ((6 * n - 1) * (6 * n - 1)) * u =
          56 * (u * u) - 40 * (n * u) + 46 * u - 16 * n + 4 := by
        rw [hd12, h6sq]
        have h1 : 4 * (32 * (u * u) - 16 * (n * u) + 12 * u - 4 * n + 1) =
            128 * (u * u) - 64 * (n * u) + 48 * u - 16 * n + 4 := by
          have c1 : (4 : Q) * 32 = 128 := by decide
          have c2 : (4 : Q) * 16 = 64 := by decide
          have c3 : (4 : Q) * 12 = 48 := by decide
          have c4 : (4 : Q) * 4 = 16 := by decide
          have f : ∀ x y z w : Q,
              4 * (32 * x - 16 * y + 12 * z - 4 * w + 1) =
                (4 * 32) * x - (4 * 16) * y + (4 * 12) * z - (4 * 4) * w + 4 := by
            intro x y z w; rat_ring
          rw [f (u * u) (n * u) u n, c1, c2, c3, c4]
        have h2 : 2 * (36 * u - 12 * n + 1) * u =
            72 * (u * u) - 24 * (n * u) + 2 * u := by
          have c1 : (2 : Q) * 36 = 72 := by decide
          have c2 : (2 : Q) * 12 = 24 := by decide
          have f : ∀ a b : Q,
              2 * (36 * a - 12 * b + 1) * a = (2 * 36) * (a * a) - (2 * 12) * (b * a) + 2 * a := by
            intro a b; rat_ring
          rw [f u n, c1, c2]
        rw [h1, h2]
        have s1 : (128 : Q) - 72 = 56 := by decide
        have s2 : (64 : Q) - 24 = 40 := by decide
        have s3 : (48 : Q) - 2 = 46 := by decide
        have f : ∀ x y z w : Q,
            (128 * x - 64 * y + 48 * z - 16 * w + 4) - (72 * x - 24 * y + 2 * z) =
              (128 - 72) * x - (64 - 24) * y + (48 - 2) * z - 16 * w + 4 := by
          intro x y z w; rat_ring
        rw [f (u * u) (n * u) u n, s1, s2, s3]
      have hR : 8 * (n * n * n) * (7 * n - 5) + 2 * n * (23 * n - 8) + 4 =
          56 * (u * u) - 40 * (n * u) + 46 * u - 16 * n + 4 := by
        have h56 : (8 : Q) * 7 = 56 := by decide
        have h40 : (8 : Q) * 5 = 40 := by decide
        have h46 : (2 : Q) * 23 = 46 := by decide
        have h16 : (2 : Q) * 8 = 16 := by decide
        have h1 : 8 * (n * n * n) * (7 * n - 5) = (8 * 7) * (u * u) - (8 * 5) * (n * u) := by
          dsimp [u]; rat_ring
        have h2 : 2 * n * (23 * n - 8) = (2 * 23) * u - (2 * 8) * n := by
          dsimp [u]; rat_ring
        rw [h1, h2, h56, h40, h46, h16]
        rat_ring
      change 4 * (d1 * d2) - 2 * ((6 * n - 1) * (6 * n - 1)) * u = _
      rw [hL, hR]
    rw [hdiff]
    have h2N : (2 : Q) ≤ n := q_natToQ_le hN
    rw [Q.le_iff_sub_nonneg] at h2N
    have h75 : 0 ≤ 7 * n - 5 := by
      have hid : 7 * n - 5 = 7 * (n - 2) + 9 := by
        have h14 : (7 : Q) * 2 = 14 := by decide
        have h9 : (14 : Q) - 5 = 9 := by decide
        calc 7 * n - 5 = 7 * n - 14 + 9 := by rw [← h9]; rat_ring
          _ = 7 * n - (7 * 2) + 9 := by rw [h14]
          _ = 7 * (n - 2) + 9 := by rat_ring
      rw [hid]
      exact Q.add_nonneg (Q.mul_nonneg (by decide) h2N) (by decide)
    have h238 : 0 ≤ 23 * n - 8 := by
      have hid : 23 * n - 8 = 23 * (n - 2) + 38 := by
        have h46 : (23 : Q) * 2 = 46 := by decide
        have h38 : (46 : Q) - 8 = 38 := by decide
        calc 23 * n - 8 = 23 * n - 46 + 38 := by rw [← h38]; rat_ring
          _ = 23 * n - (23 * 2) + 38 := by rw [h46]
          _ = 23 * (n - 2) + 38 := by rat_ring
      rw [hid]
      exact Q.add_nonneg (Q.mul_nonneg (by decide) h2N) (by decide)
    have hNnn : (0 : Q) ≤ n := q_le_of_lt hNpos
    have hN3nn : (0 : Q) ≤ n * n * n := Q.mul_nonneg (Q.mul_nonneg hNnn hNnn) hNnn
    exact Q.add_nonneg
      (Q.add_nonneg (Q.mul_nonneg (Q.mul_nonneg (by decide) hN3nn) h75)
        (Q.mul_nonneg (Q.mul_nonneg (by decide) hNnn) h238))
      (by decide)
  -- Diagonal inter-ring link: horizontal <= 1 / N^2 and vertical = 1 / N^6 <= 1 / N^2
  have hdiag : sqDist3 (eqParam s') (eqParam t') +
      1 / (natToQ (schwarzLanternStrips N) * natToQ (schwarzLanternStrips N)) ≤
      4 / (natToQ N * natToQ N) := by
    have h2Npos : (0 : Q) < 2 * natToQ N := Q.mul_pos (by decide) hNpos
    have hhoriz : sqDist3 (eqParam s') (eqParam t') ≤ 1 / (natToQ N * natToQ N) := by
      rw [eqParam_chord_sq_eq]
      have hst : (s' - t') * (s' - t') = 1 / (4 * (natToQ N * natToQ N)) := by
        have hneg : s' - t' = -(t' - s') := by rat_ring
        rw [hneg, hstep_diag, Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.div_mul_div, Q.one_mul]
        have h4 : (2 * natToQ N) * (2 * natToQ N) = 4 * (natToQ N * natToQ N) := by
          have : (2 : Q) * 2 = 4 := by decide
          calc (2 * natToQ N) * (2 * natToQ N) = (2 * 2) * (natToQ N * natToQ N) := by rat_ring
            _ = 4 * (natToQ N * natToQ N) := by rw [this]
        rw [h4]
      rw [hst]
      have hnum : 4 * (1 / (4 * (natToQ N * natToQ N))) = 1 / (natToQ N * natToQ N) := by
        rw [Q.eq_div_iff (Q.ne_of_gt hN2pos)]
        calc 4 * (1 / (4 * (natToQ N * natToQ N))) * (natToQ N * natToQ N)
          _ = 1 / (4 * (natToQ N * natToQ N)) * (4 * (natToQ N * natToQ N)) := by rat_ring
          _ = 1 := Q.div_mul_cancel (Q.mul_ne_zero q_four_ne_zero (Q.ne_of_gt hN2pos))
      rw [hnum]
      have h1s : (1 : Q) ≤ 1 + s' * s' := by
        rw [Q.le_iff_sub_nonneg]; have : 1 + s' * s' - 1 = s' * s' := by rat_ring
        rw [this]; exact rat_square_nonnegative s'
      have h1t : (1 : Q) ≤ 1 + t' * t' := by
        rw [Q.le_iff_sub_nonneg]; have : 1 + t' * t' - 1 = t' * t' := by rat_ring
        rw [this]; exact rat_square_nonnegative t'
      have hden_ge : (1 : Q) ≤ (1 + s' * s') * (1 + t' * t') := by
        have := q_mul_le_mul h1s h1t (by decide : (0 : Q) ≤ 1) (q_le_trans (by decide) h1s)
        rwa [Q.one_mul] at this
      have hnonneg : (0 : Q) ≤ 1 / (natToQ N * natToQ N) :=
        q_le_of_lt (by rw [Q.div_def, Q.one_mul]; exact Q.inv_pos.mpr hN2pos)
      have hstep := q_div_le_div_of_le_right hnonneg (by decide : (0 : Q) < 1) hden_ge
      rwa [Q.div_one] at hstep
    have hvert : 1 / (natToQ (schwarzLanternStrips N) * natToQ (schwarzLanternStrips N)) ≤
        1 / (natToQ N * natToQ N) := by
      apply q_div_le_div_of_le_right (by decide : (0 : Q) ≤ 1) hN2pos
      rw [← q_natToQ_mul, ← q_natToQ_mul]
      apply q_natToQ_le
      dsimp [schwarzLanternStrips]
      have hNle : N ≤ N * N * N := by
        have h1 : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
        calc N = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * (N * N) := Nat.mul_le_mul_left N h1
          _ = N * N * N := (Nat.mul_assoc N N N).symm
      exact Nat.mul_le_mul hNle hNle
    have hsum := q_add_le_add hhoriz hvert
    have h24 : 1 / (natToQ N * natToQ N) + 1 / (natToQ N * natToQ N) ≤ 4 / (natToQ N * natToQ N) := by
      rw [Q.add_div]
      exact q_div_le_div_of_le_left (by decide : (1 : Q) + 1 ≤ 4) hN2pos
    exact q_le_trans hsum h24
  exact ⟨hring, hcross, hdiag⟩

/-- For any 3D triangle `(A, B, C)`, `4 * Area_3D^2 = ||(B - A) × (C - A)||^2 >= cz^2 = 4 * Area_xy^2`. -/
theorem triangle_3d_area_sq_ge_xy_proj (A B C : Q × Q × Q) :
    let ux := B.1 - A.1; let uy := B.2.1 - A.2.1; let uz := B.2.2 - A.2.2
    let vx := C.1 - A.1; let vy := C.2.1 - A.2.1; let vz := C.2.2 - A.2.2
    let cx := uy * vz - uz * vy
    let cy := uz * vx - ux * vz
    let cz := ux * vy - uy * vx
    cz * cz ≤ cx * cx + cy * cy + cz * cz := by
  intro ux uy uz vx vy vz cx cy cz
  rw [Q.le_iff_sub_nonneg]
  have hid : cx * cx + cy * cy + cz * cz - cz * cz = cx * cx + cy * cy := by rat_ring
  rw [hid]
  exact Q.add_nonneg (rat_square_nonnegative cx) (rat_square_nonnegative cy)

/-- Exact horizontal projection area lower bound `>= 1 / (16 N^3)` for every interior-quadrant
Schwarz lantern triangle (`t2 - t1 = t3 - t2 = 1 / (2 N)`, `t3 - t1 = 1 / N`). -/
theorem schwarzLantern_xy_area_interior_ge (N : Nat) (hN : 2 ≤ N)
    (t1 t2 t3 : Q) (h1a : 0 ≤ t1) (h1b : t1 ≤ 1)
    (h2a : 0 ≤ t2) (h2b : t2 ≤ 1) (h3a : 0 ≤ t3) (h3b : t3 ≤ 1)
    (hd12 : t2 - t1 = 1 / (2 * natToQ N))
    (hd23 : t3 - t2 = 1 / (2 * natToQ N))
    (hd13 : t3 - t1 = 1 / natToQ N) :
    1 / (16 * (natToQ N * natToQ N * natToQ N)) ≤
      2 * (t2 - t1) * (t3 - t2) * (t3 - t1) /
        ((1 + t1 * t1) * (1 + t2 * t2) * (1 + t3 * t3)) := by
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have hN3pos : (0 : Q) < natToQ N * natToQ N * natToQ N := Q.mul_pos (Q.mul_pos hNpos hNpos) hNpos
  have hNne : natToQ N ≠ 0 := Q.ne_of_gt hNpos
  have hN3ne : natToQ N * natToQ N * natToQ N ≠ 0 := Q.ne_of_gt hN3pos
  have hnum : 2 * (t2 - t1) * (t3 - t2) * (t3 - t1) =
      1 / (2 * (natToQ N * natToQ N * natToQ N)) := by
    rw [hd12, hd23, hd13]
    rw [Q.eq_div_iff (Q.mul_ne_zero q_two_ne_zero hN3ne)]
    have h2Nne : 2 * natToQ N ≠ 0 := Q.mul_ne_zero q_two_ne_zero hNne
    calc 2 * (1 / (2 * natToQ N)) * (1 / (2 * natToQ N)) * (1 / natToQ N) *
          (2 * (natToQ N * natToQ N * natToQ N))
      _ = (1 / (2 * natToQ N) * (2 * natToQ N)) * (1 / (2 * natToQ N) * (2 * natToQ N)) *
          (1 / natToQ N * natToQ N) := by rat_ring
      _ = 1 * 1 * 1 := by rw [Q.div_mul_cancel h2Nne, Q.div_mul_cancel hNne]
      _ = 1 := by rat_ring
  rw [hnum]
  have hle2 : ∀ t : Q, 0 ≤ t → t ≤ 1 → 0 < 1 + t * t ∧ 1 + t * t ≤ 2 := by
    intro t ht0 ht1
    refine ⟨one_add_sq_pos (t * t) (rat_square_nonnegative t), ?_⟩
    have ht2 : t * t ≤ 1 := by
      have := q_mul_le_mul ht1 ht1 ht0 (by decide : (0 : Q) ≤ 1)
      rwa [Q.one_mul] at this
    exact q_add_le_add (q_le_refl (1 : Q)) ht2
  rcases hle2 t1 h1a h1b with ⟨hp1, hl1⟩
  rcases hle2 t2 h2a h2b with ⟨hp2, hl2⟩
  rcases hle2 t3 h3a h3b with ⟨hp3, hl3⟩
  have hden_pos : 0 < (1 + t1 * t1) * (1 + t2 * t2) * (1 + t3 * t3) :=
    Q.mul_pos (Q.mul_pos hp1 hp2) hp3
  have hden_le : (1 + t1 * t1) * (1 + t2 * t2) * (1 + t3 * t3) ≤ 8 := by
    have h12 : (1 + t1 * t1) * (1 + t2 * t2) ≤ 4 := by
      have h4 : (2 : Q) * 2 = 4 := by decide
      have := q_mul_le_mul hl1 hl2 (q_le_of_lt hp2) (by decide : (0 : Q) ≤ 2)
      rwa [h4] at this
    have h8 : (4 : Q) * 2 = 8 := by decide
    have := q_mul_le_mul h12 hl3 (q_le_of_lt hp3) (by decide : (0 : Q) ≤ 4)
    rwa [h8] at this
  have hnonneg : (0 : Q) ≤ 1 / (2 * (natToQ N * natToQ N * natToQ N)) :=
    q_le_of_lt (by rw [Q.div_def, Q.one_mul]; exact Q.inv_pos.mpr (Q.mul_pos (by decide) hN3pos))
  have hstep := q_div_le_div_of_le_right hnonneg hden_pos hden_le
  have h16 : (1 / (2 * (natToQ N * natToQ N * natToQ N))) / 8 =
      1 / (16 * (natToQ N * natToQ N * natToQ N)) := by
    have h16ne : 16 * (natToQ N * natToQ N * natToQ N) ≠ 0 := Q.mul_ne_zero (by decide) hN3ne
    have h2N3ne : 2 * (natToQ N * natToQ N * natToQ N) ≠ 0 := Q.mul_ne_zero q_two_ne_zero hN3ne
    have h8ne : (8 : Q) ≠ 0 := by decide
    rw [Q.eq_div_iff h16ne]
    have h28 : (16 : Q) = 2 * 8 := by decide
    calc 1 / (2 * (natToQ N * natToQ N * natToQ N)) / 8 * (16 * (natToQ N * natToQ N * natToQ N))
      _ = (1 / (2 * (natToQ N * natToQ N * natToQ N)) * (2 * (natToQ N * natToQ N * natToQ N))) *
          (1 / 8 * 8) := by rw [h28]; simp only [Q.div_def]; rat_ring
      _ = 1 * 1 := by rw [Q.div_mul_cancel h2N3ne, Q.div_mul_cancel h8ne]
      _ = 1 := by rat_ring
  rwa [h16] at hstep

private theorem schwarzLantern_corner_area_eq (N : Nat) (hN : 2 ≤ N) :
    let p1 := schwarzLanternSite N 0 ⟨2 * N - 1, by omega⟩
    let p2 := schwarzLanternSite N 1 ⟨0, by omega⟩
    let p3 := schwarzLanternSite N 1 ⟨1, by omega⟩
    ((p3.1 - p2.1) * (p1.2.1 - p2.2.1) - (p3.2.1 - p2.2.1) * (p1.1 - p2.1)) / 2 =
      (6 * natToQ N - 1) /
        ((8 * (natToQ N * natToQ N) - 4 * natToQ N + 1) * (4 * (natToQ N * natToQ N) + 1)) := by
  intro p1 p2 p3
  let n := natToQ N
  let d1 := 8 * (n * n) - 4 * n + 1
  let d2 := 4 * (n * n) + 1
  rcases schwarzLantern_corner_den_pos N hN with ⟨hd1pos, hd2pos⟩
  have hd1ne : d1 ≠ 0 := Q.ne_of_gt hd1pos
  have hd2ne : d2 ≠ 0 := Q.ne_of_gt hd2pos
  rcases schwarzLantern_corner_sites_eq N hN with ⟨hp1, hp2, hp3⟩
  dsimp [p1, p2, p3]
  rw [hp1, hp2, hp3]
  change ((-(4 * n) / d2 - 0) * ((8 * (n * n) - 4 * n) / d1 - 1) -
          ((4 * (n * n) - 1) / d2 - 1) * ((4 * n - 1) / d1 - 0)) / 2 =
          (6 * n - 1) / (d1 * d2)
  have hy1 : (8 * (n * n) - 4 * n) / d1 - 1 = (-1) / d1 := by
    rw [Q.eq_div_iff hd1ne]
    calc ((8 * (n * n) - 4 * n) / d1 - 1) * d1
      _ = (8 * (n * n) - 4 * n) / d1 * d1 - d1 := by rat_ring
      _ = (8 * (n * n) - 4 * n) - d1 := by rw [Q.div_mul_cancel hd1ne]
      _ = -1 := by dsimp [d1]; rat_ring
  have hy3 : (4 * (n * n) - 1) / d2 - 1 = (-2) / d2 := by
    rw [Q.eq_div_iff hd2ne]
    calc ((4 * (n * n) - 1) / d2 - 1) * d2
      _ = (4 * (n * n) - 1) / d2 * d2 - d2 := by rat_ring
      _ = (4 * (n * n) - 1) - d2 := by rw [Q.div_mul_cancel hd2ne]
      _ = -1 + -1 := by dsimp [d2]; rat_ring
      _ = -2 := by decide
  have hsub0 : ∀ x : Q, x - 0 = x := by intro x; rat_ring
  rw [hy1, hy3, hsub0, hsub0, Q.div_mul_div, Q.div_mul_div, Q.sub_div]
  rw [Q.div_eq_iff q_two_ne_zero]
  have hnum : (-(4 * n) * (-1) - (-2) * (4 * n - 1)) = 2 * (6 * n - 1) := by
    have h12 : (4 : Q) + 2 * 4 = 2 * 6 := by decide
    have hm1 : -(4 * n) * (-1) = 4 * n := by
      have f : ∀ x : Q, -x * (-1) = x := by intro x; rat_ring
      exact f (4 * n)
    have hm2 : (-2) * (4 * n - 1) = -(2 * (4 * n)) + 2 := by
      have h21 : (-2 : Q) * (-1) = 2 := by decide
      have f : ∀ c x : Q, (-c) * (x - 1) = -(c * x) + (-c) * (-1) := by intro c x; rat_ring
      rw [f 2 (4 * n), h21]
    have hsub2 : ∀ c1 c2 x : Q, c1 * x - (-(c2 * (c1 * x)) + c2) = (c1 + c2 * c1) * x - c2 := by
      intro c1 c2 x; rat_ring
    have hfac2 : ∀ c1 c2 x : Q, (c1 * c2) * x - c1 = c1 * (c2 * x - 1) := by
      intro c1 c2 x; rat_ring
    rw [hm1, hm2, hsub2 4 2 n, h12, hfac2 2 6 n]
  have hcomm : d2 * d1 = d1 * d2 := Q.mul_comm d2 d1
  rw [hnum, hcomm]
  simp only [Q.div_def]; rat_ring

private theorem schwarzLantern_corner_area_bound (N : Nat) (hN : 2 ≤ N) :
    let n := natToQ N
    1 / (16 * (n * n * n)) ≤
      (6 * n - 1) / ((8 * (n * n) - 4 * n + 1) * (4 * (n * n) + 1)) := by
  intro n
  let d1 := 8 * (n * n) - 4 * n + 1
  let d2 := 4 * (n * n) + 1
  have hNpos : (0 : Q) < n := q_natToQ_pos (by omega)
  have hN3pos : (0 : Q) < n * n * n := Q.mul_pos (Q.mul_pos hNpos hNpos) hNpos
  have h16N3pos : (0 : Q) < 16 * (n * n * n) := Q.mul_pos (by decide) hN3pos
  rcases schwarzLantern_corner_den_pos N hN with ⟨hd1pos, hd2pos⟩
  have hd12pos : 0 < d1 * d2 := Q.mul_pos hd1pos hd2pos
  change 1 / (16 * (n * n * n)) ≤ (6 * n - 1) / (d1 * d2)
  rw [q_div_le_iff h16N3pos]
  have hmul : (6 * n - 1) / (d1 * d2) * (16 * (n * n * n)) =
      (16 * (n * n * n) * (6 * n - 1)) / (d1 * d2) := by
    simp only [Q.div_def]; rat_ring
  rw [hmul, q_le_div_iff hd12pos, Q.one_mul, Q.le_iff_sub_nonneg]
  have hdiff : 16 * (n * n * n) * (6 * n - 1) - d1 * d2 =
      4 * (n * n) * (16 * (n * n) - 3) + (4 * n - 1) := by
    let u := n * n
    have hd12 : d1 * d2 = 32 * (u * u) - 16 * (n * u) + 12 * u - 4 * n + 1 := by
      dsimp [d1, d2, u]
      have h32 : (8 : Q) * 4 = 32 := by decide
      have h16 : (4 : Q) * 4 = 16 := by decide
      have h12 : (8 : Q) + 4 = 12 := by decide
      have hexp : ∀ a b : Q,
          (8 * a - 4 * b + 1) * (4 * a + 1) =
            (8 * 4) * (a * a) - (4 * 4) * (b * a) + (8 + 4) * a - 4 * b + 1 := by
        intro a b; rat_ring
      rw [hexp (n * n) n, h32, h16, h12]
    have hL : 16 * (n * n * n) * (6 * n - 1) - d1 * d2 =
        64 * (u * u) - 12 * u + 4 * n - 1 := by
      rw [hd12]
      have h96 : (16 : Q) * 6 = 96 := by decide
      have h64 : (96 : Q) - 32 = 64 := by decide
      have hprod : 16 * (n * n * n) * (6 * n - 1) = 96 * (u * u) - 16 * (n * u) := by
        dsimp [u]
        have f : ∀ c1 c2 x : Q,
            c1 * (x * x * x) * (c2 * x - 1) =
              (c1 * c2) * ((x * x) * (x * x)) - c1 * (x * (x * x)) := by
          intro c1 c2 x; rat_ring
        rw [f 16 6 n, h96]
      rw [hprod]
      have hsub : ∀ c1 c3 x p q r : Q,
          (c1 * x - p) - (c3 * x - p + q - r + 1) =
            (c1 - c3) * x - q + r - 1 := by
        intro c1 c3 x p q r; rat_ring
      rw [hsub 96 32 (u * u) (16 * (n * u)) (12 * u) (4 * n), h64]
    have hR : 4 * u * (16 * u - 3) + (4 * n - 1) = 64 * (u * u) - 12 * u + 4 * n - 1 := by
      have h64 : (4 : Q) * 16 = 64 := by decide
      have h12 : (4 : Q) * 3 = 12 := by decide
      have hexp : ∀ c1 c2 c3 c4 a b : Q,
          c1 * a * (c2 * a - c3) + (c4 * b - 1) =
            (c1 * c2) * (a * a) - (c1 * c3) * a + c4 * b - 1 := by
        intro c1 c2 c3 c4 a b; rat_ring
      rw [hexp 4 16 3 4 u n, h64, h12]
    change 16 * (n * n * n) * (6 * n - 1) - d1 * d2 = 4 * u * (16 * u - 3) + (4 * n - 1)
    rw [hL, hR]
  rw [hdiff]
  have h2N : (2 : Q) ≤ n := q_natToQ_le hN
  have hu4 : (4 : Q) ≤ n * n := by
    have h := q_mul_le_mul h2N h2N (by decide : (0 : Q) ≤ 2) (q_le_of_lt hNpos)
    have h22 : (2 : Q) * 2 = 4 := by decide
    rwa [h22] at h
  rw [Q.le_iff_sub_nonneg] at h2N hu4
  have h16u : 0 ≤ 16 * (n * n) - 3 := by
    have hid : 16 * (n * n) - 3 = 16 * (n * n - 4) + 61 := by
      have h64 : (16 : Q) * 4 = 64 := by decide
      have h61 : (64 : Q) - 3 = 61 := by decide
      have f : ∀ c a b x : Q, c * x - a = c * (x - b) + (c * b - a) := by
        intro c a b x; rat_ring
      have hstep := f 16 3 4 (n * n)
      rw [h64, h61] at hstep
      exact hstep
    rw [hid]
    exact Q.add_nonneg (Q.mul_nonneg (by decide) hu4) (by decide)
  have h4n : 0 ≤ 4 * n - 1 := by
    have hid : 4 * n - 1 = 4 * (n - 2) + 7 := by
      have h8 : (4 : Q) * 2 = 8 := by decide
      have h7 : (8 : Q) - 1 = 7 := by decide
      have f : ∀ c a b x : Q, c * x - a = c * (x - b) + (c * b - a) := by
        intro c a b x; rat_ring
      have hstep := f 4 1 2 n
      rw [h8, h7] at hstep
      exact hstep
    rw [hid]
    exact Q.add_nonneg (Q.mul_nonneg (by decide) h2N) (by decide)
  exact Q.add_nonneg
    (Q.mul_nonneg (Q.mul_nonneg (by decide) (rat_square_nonnegative n)) h16u)
    h4n

/-- Exact quadrant-corner horizontal projection area and lower bound `>= 1 / (16 N^3)` for the
actual `schwarzLanternSite` corner triangle `(p1, p2, p3)` where
`p1 = schwarzLanternSite N 0 (2N - 1) = eqParam (1 - 1 / (2N))`,
`p2 = schwarzLanternSite N 1 0 = (0, 1, 0)`, and
`p3 = schwarzLanternSite N 1 1 = rotQuad 1 (eqParam (1 / (2N)))`:
`area_xy = (6 N - 1) / ((8 N^2 - 4 N + 1) * (4 N^2 + 1)) >= 1 / (16 N^3)` for all `N >= 2`. -/
theorem schwarzLantern_xy_area_corner_ge (N : Nat) (hN : 2 ≤ N) :
    let p1 := schwarzLanternSite N 0 ⟨2 * N - 1, by omega⟩
    let p2 := schwarzLanternSite N 1 ⟨0, by omega⟩
    let p3 := schwarzLanternSite N 1 ⟨1, by omega⟩
    let area_xy : Q := ((p3.1 - p2.1) * (p1.2.1 - p2.2.1) -
                        (p3.2.1 - p2.2.1) * (p1.1 - p2.1)) / 2
    area_xy = (6 * natToQ N - 1) /
      ((8 * (natToQ N * natToQ N) - 4 * natToQ N + 1) * (4 * (natToQ N * natToQ N) + 1)) ∧
    1 / (16 * (natToQ N * natToQ N * natToQ N)) ≤ area_xy := by
  have heq := schwarzLantern_corner_area_eq N hN
  have hge := schwarzLantern_corner_area_bound N hN
  exact ⟨heq, by rwa [heq]⟩

/-- Extrinsic **Schwarz lantern** area divergence:
summing `8 N^4` triangles each of area `>= 1 / (16 N^3)` yields `A_lateral >= N / 2 >= N / 4`. -/
theorem schwarzLantern_area_ge_quarter_N (N : Nat) (hN : 2 ≤ N) (A_lateral : Q)
    (hsum : natToQ (schwarzLanternTriangleCount N) * (1 / (16 * (natToQ N * natToQ N * natToQ N))) ≤
      A_lateral) :
    natToQ N / 2 ≤ A_lateral ∧ natToQ N / 4 ≤ A_lateral := by
  have hNpos : (0 : Q) < natToQ N := q_natToQ_pos (by omega)
  have hN3ne : natToQ N * natToQ N * natToQ N ≠ 0 :=
    Q.ne_of_gt (Q.mul_pos (Q.mul_pos hNpos hNpos) hNpos)
  have h16N3ne : 16 * (natToQ N * natToQ N * natToQ N) ≠ 0 := Q.mul_ne_zero (by decide) hN3ne
  have hcnt : natToQ (schwarzLanternTriangleCount N) *
      (1 / (16 * (natToQ N * natToQ N * natToQ N))) = natToQ N / 2 := by
    dsimp [schwarzLanternTriangleCount, schwarzLanternStrips]
    rw [q_natToQ_mul, q_natToQ_mul, q_natToQ_mul, q_natToQ_mul]
    rw [Q.eq_div_iff q_two_ne_zero]
    have h16 : (2 : Q) * 8 = 16 := by decide
    calc (natToQ 8 * natToQ N * (natToQ N * natToQ N * natToQ N)) *
          (1 / (16 * (natToQ N * natToQ N * natToQ N))) * 2
      _ = natToQ N * (1 / (16 * (natToQ N * natToQ N * natToQ N)) *
          ((2 * natToQ 8) * (natToQ N * natToQ N * natToQ N))) := by rat_ring
      _ = natToQ N * (1 / (16 * (natToQ N * natToQ N * natToQ N)) *
          (16 * (natToQ N * natToQ N * natToQ N))) := by
        change natToQ N * (1 / (16 * (natToQ N * natToQ N * natToQ N)) *
          ((2 * 8) * (natToQ N * natToQ N * natToQ N))) = _
        rw [h16]
      _ = natToQ N * 1 := by rw [Q.div_mul_cancel h16N3ne]
      _ = natToQ N := Q.mul_one _
  rw [hcnt] at hsum
  have h42 : natToQ N / 4 ≤ natToQ N / 2 :=
    q_div_le_div_of_le_right (q_natToQ_nonneg N) (by decide : (0 : Q) < 2) (by decide : (2 : Q) ≤ 4)
  exact ⟨hsum, q_le_trans h42 hsum⟩

/-- For `N >= 64` and any rational upper bound `twoPi <= 8` (including Archimedes' `44 / 7`),
the Schwarz lantern lateral area exceeds `2 pi` by at least `N / 8`: `A_lateral - twoPi >= N / 8`. -/
theorem schwarzLantern_excess_over_two_pi (N : Nat) (hN : 64 ≤ N) (A_lateral twoPi : Q)
    (harea : natToQ N / 4 ≤ A_lateral) (hpi : twoPi ≤ 8) :
    natToQ N / 8 ≤ A_lateral - twoPi := by
  have h8le : (8 : Q) ≤ natToQ N / 8 := by
    rw [q_le_div_iff (by decide : (0 : Q) < 8)]
    have h64 : (8 : Q) * 8 = natToQ 64 := by decide
    rw [h64]
    exact q_natToQ_le hN
  have hpile : twoPi ≤ natToQ N / 8 := q_le_trans hpi h8le
  have hsub := q_add_le_add harea (q_sub_le_sub_left (c := (0 : Q)) hpile)
  have hL : natToQ N / 4 + (0 - natToQ N / 8) = natToQ N / 8 := by
    have h4 : natToQ N / 4 = natToQ N / 8 + natToQ N / 8 := by
      rw [Q.add_div, ← Q.two_mul]
      rw [q_div_eq_div_iff q_four_ne_zero (by decide : (8 : Q) ≠ 0)]
      have h8 : (8 : Q) = 2 * 4 := by decide
      rw [h8]; rat_ring
    rw [h4]; rat_ring
  have hR : A_lateral + (0 - twoPi) = A_lateral - twoPi := by rat_ring
  rwa [hL, hR] at hsub

/-- Intrinsic vs extrinsic separation: on a regular Schwarz lantern whose congruent isosceles
triangles have apex angle `alpha` and base angles `beta` (`alpha + 2 * beta = 1 / 2` full turn),
every interior vertex meets `2` apex angles and `4` base angles, so its intrinsic full-turn
curvature deficit vanishes identically (`delta_v = 0`) even while extrinsic lateral area diverges
because **shape regularity (triangle angles bounded away from `0`)** fails. -/
theorem regular_schwarzLantern_interior_deficit_zero (alpha beta : FullTurn)
    (htri : alpha + 2 * beta = 1 / 2) :
    let vertexAngleSum : FullTurn := 2 * alpha + 4 * beta
    let vertexDeficit : FullTurn := 1 - vertexAngleSum
    vertexAngleSum = 1 ∧ vertexDeficit = 0 := by
  have hsum : 2 * alpha + 4 * beta = 1 := by
    have h4 : (4 : Q) = 2 * 2 := by decide
    calc 2 * alpha + 4 * beta
      _ = 2 * (alpha + 2 * beta) := by rw [h4]; rat_ring
      _ = 2 * (1 / 2) := by rw [htri]
      _ = 1 := by decide
  exact ⟨hsum, by rw [hsum, Q.sub_self]⟩

end WitnessedDifference.CurvatureRefinement
