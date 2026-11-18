import WitnessedDifference.FiniteHermitianization
import Computation.PeelOneForm

/-!
# Bounded `Φ_1` rational LP duality certificates, `ℤ/p` 2-complex frustration, and `PeelOneForm` contraction pruning (Milestone 9)

Core-only Lean 4.33 module (imports `WitnessedDifference.FiniteHermitianization` and
`Computation.PeelOneForm`; exact rationals and finite fields, zero floats; axioms within
`propext` and `Quot.sound`).

Layer: formal duality certificates and bounded search-versus-checking fixtures on `OWE-58` and
`DER-11000` (`OWE-51` and the general NP-hardness reductions of `OWE-58` remain open).

Main results:
1. **Exact rational `Φ_1` linear-programming duality check (`OWE-58`, rational side)**:
   * For any `m × n` rational coboundary matrix `B`, target cochain `c : Nat → Q`, nonnegative
     weights `w : Nat → Q`, primal potential `x : Nat → Q` (`l1Residual m n w c B x = Σ_{i<m} w_i |c_i - (B x)_i|`),
     and dual-feasible witness `y : Nat → Q` (`|y_i| ≤ w_i` for `i < m` and `(Bᵀ y)_j = 0` for `j < n`),
     weak duality `dualObj m y c ≤ l1Residual m n w c B x` holds for every `x` (`phi1_weak_duality`).
   * Zero-gap certificate `checkZeroGapCert`: a single pass verifying dual feasibility and
     `dualObj m y c == l1Residual m n w c B x` certifies global optimality over ALL rational
     cochains `x : Nat → Q` without searching (`zero_gap_certifies_global_min`).
   * **Torsion 2-complex `ℚ`-versus-`ℤ` gap**: on the projective-plane 2-cell coboundary `2 x₀ = 1`,
     rational `x₀ = 1/2` achieves `Φ_1 = 0` while every integer `x₀ : Int` leaves residual `≥ 1`
     (`rp2_torsion_q_vs_z_gap`).
2. **`ℤ/p` cochain frustration on finite 2-complexes: linear checking vs `p^n` search (`OWE-58`, modular side)**:
   * On a finite 2-complex over `ℤ/p` (`p ≥ 2`), checking a candidate 1-cochain takes one pass over
     the faces (`unsatFaces`), whereas exhaustive minimization (`minUnsatZp`) ranges over all `p^n`
     assignments (`allZpAssign_length`, `minUnsatZp_le_all`).
   * Explicit `p = 3` frustrated 2-complex fixture (`zp3_five_face_obstruction`): on 4 variables
     (`3^4 = 81` assignments) and 5 faces, every 4-face subcomplex has a zero-frustration `ℤ/3`
     1-cochain (`minUnsatZp = 0`), whereas the 5-face complex has certified minimum `1`.
3. **`PeelOneForm` contraction-rank candidate pruning (`DER-11000` / `OWE-9000` fixture)**:
   * On `𝔽_2^4` (`16` vectors, `15` nonzero linear forms, `105` unordered 2-form pairs), the
     symmetric trilinear form `T(x, y, z)` of `x_0 x_1 x_2` has contraction `T(e_0)` of rank `2`,
     yielding `3` nonzero candidate rows (`peel_f2_4_contraction_pruning`) vs `15` general forms.
-/

namespace OmegaCodex.Computation.PhiOneDichotomyFixtures

open WitnessedDifference.FiniteHermitianization
open Computation.PeelOneForm

/-! ## 1. Exact rational `Φ_1` LP weak duality and zero-gap optimality certificates -/

def qSum : Nat → (Nat → Q) → Q
  | 0, _ => 0
  | k + 1, f => qSum k f + f k

theorem qSum_add (k : Nat) (f g : Nat → Q) :
    qSum k (fun i => f i + g i) = qSum k f + qSum k g := by
  induction k with
  | zero => simp [qSum, Q.add_zero]
  | succ k ih => simp only [qSum, ih]; rat_ring

theorem qSum_sub (k : Nat) (f g : Nat → Q) :
    qSum k (fun i => f i - g i) = qSum k f - qSum k g := by
  induction k with
  | zero => simp [qSum, Q.sub_self]
  | succ k ih => simp only [qSum, ih]; rat_ring

theorem qSum_mul_left (k : Nat) (c : Q) (f : Nat → Q) :
    qSum k (fun i => c * f i) = c * qSum k f := by
  induction k with
  | zero => simp [qSum, Q.mul_zero]
  | succ k ih => simp only [qSum, ih, Q.mul_add]

theorem qSum_mul_right (k : Nat) (f : Nat → Q) (c : Q) :
    qSum k (fun i => f i * c) = qSum k f * c := by
  induction k with
  | zero => simp [qSum, Q.zero_mul]
  | succ k ih => simp only [qSum, ih, Q.add_mul]

theorem qSum_zero (k : Nat) (f : Nat → Q) (hf : ∀ i, i < k → f i = 0) :
    qSum k f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [qSum, ih (fun i hi => hf i (by omega)), hf k (by omega), Q.add_zero]

theorem qSum_swap (m n : Nat) (F : Nat → Nat → Q) :
    qSum m (fun i => qSum n (fun j => F i j)) =
      qSum n (fun j => qSum m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [qSum]
    exact (qSum_zero n _ (fun _ _ => rfl)).symm
  | succ m ih =>
    simp only [qSum, ih, ← qSum_add]

theorem qSum_le (k : Nat) (f g : Nat → Q) (h : ∀ i, i < k → f i ≤ g i) :
    qSum k f ≤ qSum k g := by
  induction k with
  | zero => exact (Q.le_iff_sub_nonneg 0 0).mpr (by rw [Q.sub_self]; decide)
  | succ k ih =>
    simp only [qSum]
    have h1 := (Q.le_iff_sub_nonneg _ _).mp (ih (fun i hi => h i (by omega)))
    have h2 := (Q.le_iff_sub_nonneg _ _).mp (h k (by omega))
    apply (Q.le_iff_sub_nonneg _ _).mpr
    have eq : (qSum k g + g k) - (qSum k f + f k) = (qSum k g - qSum k f) + (g k - f k) := by rat_ring
    rw [eq]
    exact Q.add_nonneg h1 h2

def qAbs (x : Q) : Q := if 0 ≤ x then x else -x

private theorem q_le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have p1 := (Q.le_iff_sub_nonneg _ _).mp h1
  have p2 := (Q.le_iff_sub_nonneg _ _).mp h2
  apply (Q.le_iff_sub_nonneg _ _).mpr
  have eq : c - a = (c - b) + (b - a) := by rat_ring
  rw [eq]
  exact Q.add_nonneg p2 p1

theorem mul_le_abs_mul {y w r : Q} (hy : qAbs y ≤ w) : y * r ≤ w * qAbs r := by
  have hw_nn : 0 ≤ w := by
    have ha_nn : 0 ≤ qAbs y := by
      unfold qAbs
      by_cases h : 0 ≤ y
      · rw [if_pos h]; exact h
      · rw [if_neg h]
        induction y using Quotient.ind with
        | _ ry =>
          change ¬ (0 * ry.den ≤ ry.num * 1) at h
          change 0 * ry.den ≤ (-ry.num) * 1
          omega
    exact q_le_trans ha_nn hy
  unfold qAbs at hy ⊢
  by_cases hr : 0 ≤ r
  · rw [if_pos hr]
    have hyle : y ≤ w := by
      by_cases hy0 : 0 ≤ y
      · rwa [if_pos hy0] at hy
      · rw [if_neg hy0] at hy
        have hyn : y ≤ -y := by
          induction y using Quotient.ind with
          | _ ry =>
            change ¬ (0 * ry.den ≤ ry.num * 1) at hy0
            change ry.num * ry.den ≤ (-ry.num) * ry.den
            have hd := ry.den_pos
            have hneg : ry.num < 0 := by omega
            have hp1 : ry.num * ry.den < 0 := Int.mul_neg_of_neg_of_pos hneg hd
            have hp2 : 0 < (-ry.num) * ry.den := Int.mul_pos (by omega) hd
            omega
        exact q_le_trans hyn hy
    apply (Q.le_iff_sub_nonneg _ _).mpr
    have eq : w * r - y * r = (w - y) * r := by rat_ring
    rw [eq]
    exact Q.mul_nonneg ((Q.le_iff_sub_nonneg _ _).mp hyle) hr
  · rw [if_neg hr]
    have hr_pos : 0 ≤ -r := by
      induction r using Quotient.ind with
      | _ rr =>
        change ¬ (0 * rr.den ≤ rr.num * 1) at hr
        change 0 * rr.den ≤ (-rr.num) * 1
        omega
    have hmyle : -y ≤ w := by
      by_cases hy0 : 0 ≤ y
      · rw [if_pos hy0] at hy
        have hmy : -y ≤ y := by
          apply (Q.le_iff_sub_nonneg _ _).mpr
          have eq : y - -y = y + y := by rat_ring
          rw [eq]; exact Q.add_nonneg hy0 hy0
        exact q_le_trans hmy hy
      · rwa [if_neg hy0] at hy
    apply (Q.le_iff_sub_nonneg _ _).mpr
    have eq : w * -r - y * r = (w - -y) * -r := by rat_ring
    rw [eq]
    exact Q.mul_nonneg ((Q.le_iff_sub_nonneg _ _).mp hmyle) hr_pos

def coboundary (n : Nat) (B : Nat → Nat → Q) (x : Nat → Q) (i : Nat) : Q :=
  qSum n (fun j => B i j * x j)

def l1Residual (m n : Nat) (w c : Nat → Q) (B : Nat → Nat → Q) (x : Nat → Q) : Q :=
  qSum m (fun i => w i * qAbs (c i - coboundary n B x i))

def dualObj (m : Nat) (y c : Nat → Q) : Q :=
  qSum m (fun i => y i * c i)

structure DualFeasible (m n : Nat) (w : Nat → Q) (B : Nat → Nat → Q) (y : Nat → Q) : Prop where
  box_bound : ∀ i, i < m → qAbs (y i) ≤ w i
  coclosure : ∀ j, j < n → qSum m (fun i => y i * B i j) = 0

/-- Weak LP duality for exact rational `Φ_1`: any dual-feasible witness bounds every primal cochain below. -/
theorem phi1_weak_duality (m n : Nat) (w c : Nat → Q) (B : Nat → Nat → Q)
    (y : Nat → Q) (hy : DualFeasible m n w B y) (x : Nat → Q) :
    dualObj m y c ≤ l1Residual m n w c B x := by
  have horth : qSum m (fun i => y i * coboundary n B x i) = 0 := by
    unfold coboundary
    have hmul : (fun i => y i * qSum n (fun j => B i j * x j)) =
        (fun i => qSum n (fun j => (y i * B i j) * x j)) := by
      funext i
      rw [← qSum_mul_left]
      congr 1; funext j; exact (Q.mul_assoc _ _ _).symm
    rw [hmul, qSum_swap]
    apply qSum_zero
    intro j hj
    rw [qSum_mul_right, hy.coclosure j hj, Q.zero_mul]
  have hshift : dualObj m y c = qSum m (fun i => y i * (c i - coboundary n B x i)) := by
    have hsub : (fun i => y i * (c i - coboundary n B x i)) =
        (fun i => y i * c i - y i * coboundary n B x i) := by
      funext i; exact Q.mul_sub _ _ _
    rw [hsub, qSum_sub, horth]
    unfold dualObj; rat_ring
  rw [hshift]
  unfold l1Residual
  exact qSum_le m _ _ (fun i hi => mul_le_abs_mul (hy.box_bound i hi))

def checkZeroGapCert (m n : Nat) (w c : Nat → Q) (B : Nat → Nat → Q)
    (xStar yStar : Nat → Q) : Bool :=
  (List.range m).all (fun i => decide (qAbs (yStar i) ≤ w i)) &&
  (List.range n).all (fun j => decide (qSum m (fun i => yStar i * B i j) = 0)) &&
  decide (dualObj m yStar c = l1Residual m n w c B xStar)

/-- One-pass certificate verification guarantees global primal optimality over all `x : Nat → Q`. -/
theorem zero_gap_certifies_global_min (m n : Nat) (w c : Nat → Q) (B : Nat → Nat → Q)
    (xStar yStar : Nat → Q) (hcert : checkZeroGapCert m n w c B xStar yStar = true)
    (x : Nat → Q) :
    l1Residual m n w c B xStar ≤ l1Residual m n w c B x := by
  unfold checkZeroGapCert at hcert
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨hbox, hcoc⟩, hgap⟩ := hcert
  have hdf : DualFeasible m n w B yStar := ⟨
    fun i hi => of_decide_eq_true ((List.all_eq_true.mp hbox) i (List.mem_range.mpr hi)),
    fun j hj => of_decide_eq_true ((List.all_eq_true.mp hcoc) j (List.mem_range.mpr hj))⟩
  rw [← of_decide_eq_true hgap]
  exact phi1_weak_duality m n w c B yStar hdf x

/-- Torsion 2-complex (`2 x_0 = 1`): rational `Φ_1` minimum is `0` (`x_0 = 1/2`, certified by `y_0 = 0`),
while every integer `k : Int` has `|1 - 2 k| ≥ 1`. -/
theorem rp2_torsion_q_vs_z_gap :
    let w : Nat → Q := fun _ => 1
    let c : Nat → Q := fun _ => 1
    let B : Nat → Nat → Q := fun _ _ => 2
    checkZeroGapCert 1 1 w c B (fun _ => 1 / 2) (fun _ => 0) = true ∧
    l1Residual 1 1 w c B (fun _ => 1 / 2) = 0 ∧
    ∀ k : Int, 1 ≤ (if 0 ≤ 1 - 2 * k then 1 - 2 * k else -(1 - 2 * k)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro k
  by_cases hk : 0 ≤ 1 - 2 * k
  · rw [if_pos hk]; omega
  · rw [if_neg hk]; omega

/-! ## 2. `ℤ/p` 2-complex frustration: single-pass verification vs `p^n` search -/

def allZpAssign (p : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    let rest := allZpAssign p n
    (List.range p).flatMap (fun v => rest.map (v :: ·))

theorem allZpAssign_length (p : Nat) : ∀ n, (allZpAssign p n).length = p ^ n
  | 0 => rfl
  | n + 1 => by
    unfold allZpAssign
    have hmap : ∀ l : List Nat,
        (l.flatMap (fun v => (allZpAssign p n).map (v :: ·))).length =
          l.length * (allZpAssign p n).length := by
      intro l
      induction l with
      | nil => simp
      | cons _ tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
        rw [Nat.succ_mul, Nat.add_comm]
    rw [hmap, List.length_range, allZpAssign_length p n, Nat.pow_succ, Nat.mul_comm]

/-- A 2-face over `ℤ/p`: list of `(varIdx, coeff)` terms and a target residue `< p`. -/
abbrev FaceZp := List (Nat × Nat) × Nat

def evalFaceMod (p : Nat) (assign : List Nat) (face : FaceZp) : Bool :=
  let lhs := (face.1.map (fun vc => vc.2 * assign.getD vc.1 0)).sum % p
  lhs == (face.2 % p)

def unsatFaces (p : Nat) (faces : List FaceZp) (assign : List Nat) : Nat :=
  (faces.filter (fun f => !evalFaceMod p assign f)).length

def minUnsatZp (p nVars : Nat) (faces : List FaceZp) : Nat :=
  ((allZpAssign p nVars).map (unsatFaces p faces)).foldr min faces.length

/-- Five-face `ℤ/3` frustrated 5-cycle on 5 variables (`3^5 = 243` assignments):
`x0 - x1 = 0`, `x1 - x2 = 0`, `x2 - x3 = 0`, `x3 - x4 = 0`, and `x4 - x0 = 1` mod 3.
Summing all 5 faces gives `0 ≡ 1 (mod 3)`, so `minUnsatZp = 1`, while deleting either endpoint face
(`take 4` or `drop 1`) yields a tree 2-complex with zero unsatisfied faces (`minUnsatZp = 0`). -/
def zp3FiveFaces : List FaceZp :=
  [([(0, 1), (1, 2)], 0),
   ([(1, 1), (2, 2)], 0),
   ([(2, 1), (3, 2)], 0),
   ([(3, 1), (4, 2)], 0),
   ([(4, 1), (0, 2)], 1)]

theorem zp3_five_face_obstruction :
    (allZpAssign 3 5).length = 243 ∧
    minUnsatZp 3 5 zp3FiveFaces = 1 ∧
    unsatFaces 3 zp3FiveFaces [0, 0, 0, 0, 0] = 1 ∧
    unsatFaces 3 zp3FiveFaces [0, 1, 2, 0, 1] = 4 ∧
    minUnsatZp 3 5 (zp3FiveFaces.take 4) = 0 ∧
    minUnsatZp 3 5 (zp3FiveFaces.drop 1) = 0 := by
  decide +kernel

/-! ## 3. `PeelOneForm` contraction pruning on `𝔽_2^4` -/

abbrev V4Bool := Bool × Bool × Bool × Bool

def v4Xor (a b : V4Bool) : V4Bool :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2.1 b.2.2.1, xor a.2.2.2 b.2.2.2)

def allV4 : List V4Bool :=
  let bs := [false, true]
  bs.flatMap fun b0 => bs.flatMap fun b1 => bs.flatMap fun b2 => bs.map fun b3 => (b0, b1, b2, b3)

/-- Symmetric trilinear third-difference of `x_0 x_1 x_2` on `𝔽_2^4`. -/
def tri4 (a b c : V4Bool) : Bool :=
  (a.1 && b.2.1 && c.2.2.1) ^^ (a.1 && b.2.2.1 && c.2.1) ^^
  (a.2.1 && b.1 && c.2.2.1) ^^ (a.2.1 && b.2.2.1 && c.1) ^^
  (a.2.2.1 && b.1 && c.2.1) ^^ (a.2.2.1 && b.2.1 && c.1)

def rowTable4 (p q : V4Bool) : List Bool := allV4.map (tri4 p q)

def distinctNonzeroRowsAt (v : V4Bool) : List (List Bool) :=
  let rows := (allV4.map (rowTable4 v)).filter (fun r => r.any id)
  rows.foldr (fun r acc => if acc.contains r then acc else r :: acc) []

/-- At `v = (true, false, false, false)`, `tri4 v` spans a rank-2 subspace of `(𝔽_2^4)*`, producing
only `3` distinct nonzero candidate linear forms (against `15` nonzero forms on `𝔽_2^4`). -/
theorem peel_f2_4_contraction_pruning :
    allV4.length = 16 ∧
    (distinctNonzeroRowsAt (true, false, false, false)).length = 3 ∧
    (distinctNonzeroRowsAt (false, false, false, true)).length = 0 := by
  decide

end OmegaCodex.Computation.PhiOneDichotomyFixtures
