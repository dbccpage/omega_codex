import WitnessedDifference.EmpiricalRepair

/-!
  # DualWitness.LinearCertificates
  Inequality-form linear certificates over `Int`: weak duality, zero-gap optimality, Farkas infeasibility,
  left-null refutation of `A x = b`, and unboundedness from a feasible point and a ray.

  Source: PFP (proposal_fidelity_protocol_pfp), revision 8050c66900899771766f33e8f5fdd200b7dd9120, paths read:
  - `workflows/tasks/certified_challenges/c051_exact_lp_solver_with_duals/judge_packet/exact_checker.py`
    (`check_solution`, branches OPTIMAL, INFEASIBLE, UNBOUNDED; `parse_canonical_fraction`, `is_malformed_case`),
  - `workflows/tasks/certified_challenges/c051_exact_lp_solver_with_duals/reference_solver/simplex.py`
    (`solve_lp_exact`, the certificate producer),
  - `workflows/tasks/certified_challenges/c051_exact_lp_solver_with_duals/participant_packet/TASK.md`,
  - `workflows/tasks/certified_challenges/c054_exact_linear_systems/participant_packet/TASK.md` (item 2, the
    left-null witness `y^T A = 0`, `y^T b != 0`) and `.../c054_exact_linear_systems/judge_packet/independent_checker.py`
    (`independent_check`, INCONSISTENT branch).
  The source checks these certificates in Python with `Fraction` arithmetic; it states no Lean theorem. This file
  is a Lean 4.33 core-only reconstruction from the checked conditions, not a copy of any legacy text. The copy of
  `workflows/wf11_dual_certificate_synthesis/pilots/c051_exact_lp_solver_with_duals/` cited for the same checker is
  not present in the sparse checkout; the `tasks/certified_challenges` copy listed above was read instead.

  Layer: structural obstruction. The statements are certificate soundness: a supplied certificate that meets the
  checked conditions rules out (or bounds) every competitor. This is NOT a solver, NOT LP strong duality, and NOT
  a statement that a certificate exists for a given system.

  Carrier. Vectors are `Nat -> Int` read on indices below a length (`n` columns, `m` rows), a matrix is
  `Nat -> Nat -> Int`, and sums are `WitnessedDifference.EmpiricalRepair.sum`, whose lemmas (`sum_add`, `sum_mul`,
  `sum_congr`, `sum_le`, `sum_zero`, `transpose_pairing`) are imported and reused. Values off the index range are
  never read by any statement.

  Content.
  General sum and dot-product lemmas, for every length and every vector: `sum_sub`, `mul_sum`, `sum_nonneg`,
  `sum_eq_zero`, `dot_add_right`, `dot_smul_right`, `dot_zero_left`, `dot_le_dot_left` (left factor increased
  against a nonnegative right factor), `dot_le_dot_right`, `dot_nonneg`, `dot_mulVec` (`y . (A x) = (y^T A) . x`),
  `mulVec_add_smul`.
  Certificates, for the problem max `c . x` subject to `A x <= b`, `x >= 0`:
  - `weak_duality`: `x >= 0`, `A x <= b`, `y >= 0`, `y^T A >= c` give `c . x <= y . b`.
  - `weak_duality_scaled`: the same with `A x <= D b` and conclusion `c . x <= D (y . b)`, for every `D`.
  - `zero_gap_primal_optimal`: `y >= 0`, `y^T A >= c` and `c . x = y . b` give `c . z <= c . x` for every
    primal-feasible `z`; `zero_gap_primal_optimal_scaled` gives `c . z <= D (c . x)` for every `z >= 0` with
    `A z <= D b`. Feasibility of `x` itself is not used by these bounds and is not assumed.
  - `zero_gap_dual_optimal`: `x >= 0`, `A x <= b` and `c . x = y . b` give `y . b <= y' . b` for every
    dual-feasible `y'`.
  - `farkas_infeasible_scaled`: `y >= 0`, `y^T A >= 0`, `y . b < 0` and `0 < D` leave no `x >= 0` with
    `A x <= D b`; `farkas_infeasible` is the case `D = 1`.
  - `left_null_refutes_scaled`: `y^T A = 0`, `y . b != 0` and `D != 0` leave no `x` with `A x = D b`;
    `left_null_refutes` is the case `D = 1`.
  - `ray_feasible`, `ray_value`, `ray_unbounded`: a feasible `x`, a ray `d >= 0` with `A d <= 0`, give feasible
    `x + t d` for every `t >= 0` with value `c . x + t (c . d)`; if also `0 < c . d`, then for every bound `M` there
    is a feasible `z` with `M < c . z`.

  Rational data. All statements are over `Int` and cover rational data only through cleared denominators.
  Rational `A`, `b`, `c` are admitted as already scaled by positive common denominators (row-wise for `A x <= b`,
  which leaves the feasible set unchanged, and one positive factor for `c`, which leaves the order of objective
  values unchanged). A rational candidate point `x` with common denominator `D > 0` is the integer point `D x`
  with `A (D x) <= D b`, which is what the `_scaled` statements quantify over: `farkas_infeasible_scaled` and
  `left_null_refutes_scaled` therefore rule out rational solutions, and `zero_gap_primal_optimal_scaled` bounds
  rational competitors. No real-valued version is claimed.

  Admissions, by name:
  - S0_lean_core_host: Lean 4.33 core only, no Mathlib or Std; axioms propext and Quot.sound only.
  - Chosen carrier: `Nat -> Int` vectors with explicit lengths, `EmpiricalRepair.sum`.
  - Int carrier at common denominator scale: rational data cleared as above.
  - Supplied data: the certificates (`x`, `y`, `d`) are supplied, not computed.
  - Nonnegativity of `x` is part of the problem form, as in the source.

  Bounds and minima. Every bound here is a comparison of objective values. `weak_duality`: TASK maximise `c . x`
  over `{x >= 0, A x <= b}`; COMPARISON CLASS all integer points of that set (rational points through
  `weak_duality_scaled`); COST MEASURE the linear objective `c . x`, bounded by the dual value `y . b`.
  `zero_gap_primal_optimal`: same TASK and COMPARISON CLASS, same COST MEASURE; the maximum is attained at `x`
  in the sense that no feasible point exceeds `c . x` (feasibility of `x` is a separate check).
  `zero_gap_dual_optimal`: TASK minimise `y' . b` over `{y' >= 0, y'^T A >= c}`; COMPARISON CLASS all integer dual
  points; COST MEASURE `y' . b`. `ray_unbounded`: TASK the same maximisation; it states that no finite upper bound
  holds over integer feasible points.

  Negative fixtures, each decided or with explicit witnesses. `fx_*`: the LP max `x0 + 2 x1` with
  `x0 <= 2`, `x1 <= 3`, `x0 + x1 <= 4` has primal certificate `(1, 3)` and dual certificate `(0, 1, 1)`, both of
  value 7 (`fx_primal_feasible`, `fx_dual_feasible`, `fx_zero_gap`, `fx_optimal`, `fx_dual_optimal`), and the
  feasible point `(0, 0)` is not optimal (`fx_gap_needed`). `farkas_fixture_infeasible`: `x0 + x1 <= 1`,
  `-x0 - x1 <= -3` with `y = (1, 1)`. `left_null_fixture`: `x0 + x1 = 1`, `2 x0 + 2 x1 = 3` with `y = (2, -1)`;
  `left_null_fixture_rational` rules out every rational solution through `D`. `ray_fixture_unbounded`.
  Countermodels, one for every hypothesis of `weak_duality`, `farkas_infeasible(_scaled)`,
  `farkas_free_infeasible`, `left_null_refutes(_scaled)`, `ray_feasible` and `ray_unbounded`:
  `weak_duality_needs_x_nonneg`, `weak_duality_needs_primal`, `weak_duality_needs_y_nonneg`,
  `weak_duality_needs_dual`, `farkas_needs_y_nonneg`, `farkas_needs_dual_nonneg`, `farkas_needs_negative_value`,
  `farkas_scaled_needs_pos`, `farkas_free_needs_y_nonneg`, `farkas_free_needs_negative_value`,
  `farkas_free_needs_annihilation`, `left_null_needs_annihilation`,
  `left_null_needs_nonzero_value`, `left_null_scaled_needs_nonzero`, `ray_feasible_needs_x_nonneg`,
  `ray_feasible_needs_primal`, `ray_feasible_needs_d_nonneg`, `ray_feasible_needs_Ad_nonpos`,
  `ray_feasible_needs_t_nonneg`, `ray_unbounded_needs_x_nonneg`, `ray_unbounded_needs_primal`,
  `ray_needs_d_nonneg`, `ray_needs_Ad_nonpos`, `ray_needs_positive_value`, `ray_needs_feasible_point`: in each,
  every hypothesis except the named one holds and the conclusion fails. `farkas_needs_x_nonneg` is not a
  hypothesis countermodel: it shows that the `x >= 0` built into the problem form of `farkas_infeasible` is
  needed, since without it the system `x0 <= -1` has a solution although the Farkas conditions hold
  (`farkas_free_infeasible` is the form without that sign condition, with `y^T A = 0`).

  Free-variable Farkas form. `farkas_free_infeasible`: `y >= 0`, `y^T A = 0`, `y . b < 0` leave no `x` at all
  (no sign condition on `x`) with `A x <= b`. This is the free-variable Farkas soundness statement (the m114
  form recorded in the integration map); it is added beside the inequality form.

  Differences from the legacy. The source works over `Fraction` with canonical rational strings and length and
  sign checks on the parsed answer; here the data are `Int` with explicit lengths, string canonicality and
  malformed-case handling are not carried (they belong to the checker, not to the certificate condition), and
  rational points enter only through the `_scaled` statements. The OPTIMAL branch checks `x >= 0, A x <= b,
  y >= 0, A^T y >= c, c . x = b . y`; it is split into two bounds, each with only the hypotheses it uses
  (`zero_gap_primal_optimal` without feasibility of `x`, `zero_gap_dual_optimal` without dual feasibility of `y`).
  The UNBOUNDED branch requires `x >= 0`, `A x <= b`, `d >= 0`, `A d <= 0`, `c . d > 0` and leaves the conclusion
  implicit; here the conclusion (feasible points of arbitrarily large value) is stated, with `t` an `Int`
  multiplier `t >= 0`. The c054 left-null condition is stated for `A x = D b` for every `D != 0`. The legacy
  statement `INFEASIBLE` from c051 uses `y^T A >= 0`, which is what is assumed here. The OPTIMAL branch also
  checks that `c . x` equals the reported value field; that value-field equality is a check on the answer
  format and is not carried (the statements use `c . x` directly). Not carried: the simplex
  solver and certificate production, the CONSISTENT branch of c054 (rank, nullspace and minors), the c052
  max-flow min-cut certificate (left to a separate module that imports this one), LP strong duality, and the
  L1 gauge problem of `DualWitnessCertificateCore`: these statements do not discharge
  `DualWitnessCertificateCore.weak_duality` (that is done by `GeneralCertificate.weak_duality_of_box_cocycle`)
  and are not a restatement of `EmpiricalRepair.weak_duality`, which is the equality form `A x = b`.
-/

namespace ProjectionObstruction.DualWitness.LinearCertificates

open WitnessedDifference.EmpiricalRepair

/-! ## General sum lemmas -/

theorem sum_sub (n : Nat) (f g : Nat → Int) :
    sum n (fun j => f j - g j) = sum n f - sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem mul_sum (n : Nat) (a : Int) (f : Nat → Int) :
    sum n (fun j => a * f j) = a * sum n f := by
  rw [Int.mul_comm a, ← sum_mul]
  exact sum_congr n _ _ (fun j _ => Int.mul_comm a (f j))

theorem sum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ j, j < n → 0 ≤ f j) : 0 ≤ sum n f := by
  have h0 := sum_le n (fun _ => 0) f h
  rw [sum_zero] at h0
  exact h0

theorem sum_eq_zero (n : Nat) (f : Nat → Int) (h : ∀ j, j < n → f j = 0) : sum n f = 0 := by
  rw [sum_congr n f (fun _ => 0) h, sum_zero]

/-! ## Dot product, matrix-vector products -/

/-- `dot n u v = sum_{j < n} u_j * v_j`. -/
def dot (n : Nat) (u v : Nat → Int) : Int := sum n (fun j => u j * v j)

/-- `(A x)_i = sum_{j < n} A_ij * x_j`. -/
def mulVec (n : Nat) (a : Nat → Nat → Int) (x : Nat → Int) (i : Nat) : Int :=
  sum n (fun j => a i j * x j)

/-- `(y^T A)_j = sum_{i < m} y_i * A_ij`. -/
def vecMul (m : Nat) (a : Nat → Nat → Int) (y : Nat → Int) (j : Nat) : Int :=
  sum m (fun i => y i * a i j)

theorem dot_add_right (n : Nat) (u v w : Nat → Int) :
    dot n u (fun j => v j + w j) = dot n u v + dot n u w := by
  unfold dot
  rw [← sum_add]
  exact sum_congr n _ _ (fun j _ => Int.mul_add (u j) (v j) (w j))

theorem dot_smul_right (n : Nat) (u v : Nat → Int) (t : Int) :
    dot n u (fun j => t * v j) = t * dot n u v := by
  unfold dot
  rw [← mul_sum]
  apply sum_congr
  intro j _
  rw [← Int.mul_assoc, Int.mul_comm (u j) t, Int.mul_assoc]

theorem dot_zero_left (n : Nat) (v : Nat → Int) : dot n (fun _ => 0) v = 0 :=
  sum_eq_zero n _ (fun j _ => Int.zero_mul (v j))

theorem dot_le_dot_left (n : Nat) (u u' v : Nat → Int)
    (hv : ∀ j, j < n → 0 ≤ v j) (h : ∀ j, j < n → u j ≤ u' j) :
    dot n u v ≤ dot n u' v :=
  sum_le n _ _ (fun j hj => Int.mul_le_mul_of_nonneg_right (h j hj) (hv j hj))

theorem dot_le_dot_right (n : Nat) (u v v' : Nat → Int)
    (hu : ∀ j, j < n → 0 ≤ u j) (h : ∀ j, j < n → v j ≤ v' j) :
    dot n u v ≤ dot n u v' :=
  sum_le n _ _ (fun j hj => Int.mul_le_mul_of_nonneg_left (h j hj) (hu j hj))

theorem dot_nonneg (n : Nat) (u v : Nat → Int)
    (hu : ∀ j, j < n → 0 ≤ u j) (hv : ∀ j, j < n → 0 ≤ v j) : 0 ≤ dot n u v :=
  sum_nonneg n _ (fun j hj => Int.mul_nonneg (hu j hj) (hv j hj))

/-- Transpose pairing in dot-product form: `y . (A x) = (y^T A) . x`. -/
theorem dot_mulVec (m n : Nat) (a : Nat → Nat → Int) (x y : Nat → Int) :
    dot m y (mulVec n a x) = dot n (vecMul m a y) x :=
  transpose_pairing m n a x y

theorem mulVec_add_smul (n : Nat) (a : Nat → Nat → Int) (x d : Nat → Int) (t : Int) (i : Nat) :
    mulVec n a (fun j => x j + t * d j) i = mulVec n a x i + t * mulVec n a d i := by
  unfold mulVec
  rw [← mul_sum, ← sum_add]
  apply sum_congr
  intro j _
  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (a i j) t, Int.mul_assoc]

/-! ## Feasibility -/

/-- Primal feasibility for max `c . x`, `A x <= b`, `x >= 0` with `m` rows and `n` columns. -/
def PrimalFeasible (m n : Nat) (a : Nat → Nat → Int) (b x : Nat → Int) : Prop :=
  (∀ j, j < n → 0 ≤ x j) ∧ ∀ i, i < m → mulVec n a x i ≤ b i

/-- Dual feasibility: `y >= 0`, `y^T A >= c`. -/
def DualFeasible (m n : Nat) (a : Nat → Nat → Int) (c y : Nat → Int) : Prop :=
  (∀ i, i < m → 0 ≤ y i) ∧ ∀ j, j < n → c j ≤ vecMul m a y j

instance (m n : Nat) (a : Nat → Nat → Int) (b x : Nat → Int) :
    Decidable (PrimalFeasible m n a b x) := by
  unfold PrimalFeasible; exact inferInstance

instance (m n : Nat) (a : Nat → Nat → Int) (c y : Nat → Int) :
    Decidable (DualFeasible m n a c y) := by
  unfold DualFeasible; exact inferInstance

/-! ## Weak duality and zero gap -/

theorem weak_duality (m n : Nat) (a : Nat → Nat → Int) (b c x y : Nat → Int)
    (hx : ∀ j, j < n → 0 ≤ x j) (hAx : ∀ i, i < m → mulVec n a x i ≤ b i)
    (hy : ∀ i, i < m → 0 ≤ y i) (hyA : ∀ j, j < n → c j ≤ vecMul m a y j) :
    dot n c x ≤ dot m y b := by
  calc dot n c x ≤ dot n (vecMul m a y) x := dot_le_dot_left n c _ x hx hyA
    _ = dot m y (mulVec n a x) := (dot_mulVec m n a x y).symm
    _ ≤ dot m y b := dot_le_dot_right m y _ b hy hAx

theorem weak_duality_scaled (m n : Nat) (a : Nat → Nat → Int) (b c x y : Nat → Int) (D : Int)
    (hx : ∀ j, j < n → 0 ≤ x j) (hAx : ∀ i, i < m → mulVec n a x i ≤ D * b i)
    (hy : ∀ i, i < m → 0 ≤ y i) (hyA : ∀ j, j < n → c j ≤ vecMul m a y j) :
    dot n c x ≤ D * dot m y b := by
  rw [← dot_smul_right]
  exact weak_duality m n a (fun i => D * b i) c x y hx hAx hy hyA

theorem zero_gap_primal_optimal (m n : Nat) (a : Nat → Nat → Int) (b c x y : Nat → Int)
    (hy : ∀ i, i < m → 0 ≤ y i) (hyA : ∀ j, j < n → c j ≤ vecMul m a y j)
    (gap : dot n c x = dot m y b) :
    ∀ z, PrimalFeasible m n a b z → dot n c z ≤ dot n c x := by
  intro z hz
  rw [gap]
  exact weak_duality m n a b c z y hz.1 hz.2 hy hyA

theorem zero_gap_primal_optimal_scaled (m n : Nat) (a : Nat → Nat → Int) (b c x y : Nat → Int)
    (hy : ∀ i, i < m → 0 ≤ y i) (hyA : ∀ j, j < n → c j ≤ vecMul m a y j)
    (gap : dot n c x = dot m y b) (D : Int) :
    ∀ z, (∀ j, j < n → 0 ≤ z j) → (∀ i, i < m → mulVec n a z i ≤ D * b i) →
      dot n c z ≤ D * dot n c x := by
  intro z hz hAz
  rw [gap]
  exact weak_duality_scaled m n a b c z y D hz hAz hy hyA

theorem zero_gap_dual_optimal (m n : Nat) (a : Nat → Nat → Int) (b c x y : Nat → Int)
    (hx : ∀ j, j < n → 0 ≤ x j) (hAx : ∀ i, i < m → mulVec n a x i ≤ b i)
    (gap : dot n c x = dot m y b) :
    ∀ y', DualFeasible m n a c y' → dot m y b ≤ dot m y' b := by
  intro y' hy'
  rw [← gap]
  exact weak_duality m n a b c x y' hx hAx hy'.1 hy'.2

/-! ## Farkas infeasibility and left-null refutation -/

theorem farkas_infeasible_scaled (m n : Nat) (a : Nat → Nat → Int) (b y : Nat → Int) (D : Int)
    (hD : 0 < D) (hy : ∀ i, i < m → 0 ≤ y i) (hyA : ∀ j, j < n → 0 ≤ vecMul m a y j)
    (hb : dot m y b < 0) :
    ¬ ∃ x, (∀ j, j < n → 0 ≤ x j) ∧ ∀ i, i < m → mulVec n a x i ≤ D * b i := by
  intro ⟨x, hx, hAx⟩
  have h := weak_duality_scaled m n a b (fun _ => 0) x y D hx hAx hy hyA
  rw [dot_zero_left] at h
  have hneg : D * dot m y b < 0 := Int.mul_neg_of_pos_of_neg hD hb
  exact absurd (Int.lt_of_le_of_lt h hneg) (Int.lt_irrefl 0)

theorem farkas_infeasible (m n : Nat) (a : Nat → Nat → Int) (b y : Nat → Int)
    (hy : ∀ i, i < m → 0 ≤ y i) (hyA : ∀ j, j < n → 0 ≤ vecMul m a y j)
    (hb : dot m y b < 0) :
    ¬ ∃ x, PrimalFeasible m n a b x := by
  intro ⟨x, hx, hAx⟩
  exact farkas_infeasible_scaled m n a b y 1 (by decide) hy hyA hb
    ⟨x, hx, fun i hi => by rw [Int.one_mul]; exact hAx i hi⟩

theorem left_null_refutes_scaled (m n : Nat) (a : Nat → Nat → Int) (b y : Nat → Int) (D : Int)
    (hD : D ≠ 0) (hy : ∀ j, j < n → vecMul m a y j = 0) (hb : dot m y b ≠ 0) :
    ¬ ∃ x, ∀ i, i < m → mulVec n a x i = D * b i := by
  intro ⟨x, hx⟩
  have h1 : dot m y (mulVec n a x) = D * dot m y b := by
    rw [← dot_smul_right]
    exact sum_congr m _ _ (fun i hi => by rw [hx i hi])
  have h2 : dot n (vecMul m a y) x = 0 :=
    sum_eq_zero n _ (fun j hj => by rw [hy j hj, Int.zero_mul])
  rw [dot_mulVec, h2] at h1
  exact Int.mul_ne_zero hD hb h1.symm

theorem left_null_refutes (m n : Nat) (a : Nat → Nat → Int) (b y : Nat → Int)
    (hy : ∀ j, j < n → vecMul m a y j = 0) (hb : dot m y b ≠ 0) :
    ¬ ∃ x, ∀ i, i < m → mulVec n a x i = b i := by
  intro ⟨x, hx⟩
  exact left_null_refutes_scaled m n a b y 1 (by decide) hy hb
    ⟨x, fun i hi => by rw [Int.one_mul]; exact hx i hi⟩

/-- Free-variable Farkas form: `y >= 0`, `y^T A = 0`, `y . b < 0` leave no `x` of any sign with `A x <= b`. -/
theorem farkas_free_infeasible (m n : Nat) (a : Nat → Nat → Int) (b y : Nat → Int)
    (hy : ∀ i, i < m → 0 ≤ y i) (hyA : ∀ j, j < n → vecMul m a y j = 0)
    (hb : dot m y b < 0) :
    ¬ ∃ x, ∀ i, i < m → mulVec n a x i ≤ b i := by
  intro ⟨x, hAx⟩
  have h1 := dot_le_dot_right m y _ b hy hAx
  have h2 : dot n (vecMul m a y) x = 0 :=
    sum_eq_zero n _ (fun j hj => by rw [hyA j hj, Int.zero_mul])
  rw [dot_mulVec, h2] at h1
  exact absurd (Int.lt_of_le_of_lt h1 hb) (Int.lt_irrefl 0)

/-! ## Rays and unboundedness -/

theorem ray_feasible (m n : Nat) (a : Nat → Nat → Int) (b x d : Nat → Int)
    (hx : ∀ j, j < n → 0 ≤ x j) (hAx : ∀ i, i < m → mulVec n a x i ≤ b i)
    (hd : ∀ j, j < n → 0 ≤ d j) (hAd : ∀ i, i < m → mulVec n a d i ≤ 0)
    (t : Int) (ht : 0 ≤ t) :
    PrimalFeasible m n a b (fun j => x j + t * d j) := by
  refine ⟨fun j hj => Int.add_nonneg (hx j hj) (Int.mul_nonneg ht (hd j hj)), fun i hi => ?_⟩
  rw [mulVec_add_smul]
  have h1 : t * mulVec n a d i ≤ t * 0 := Int.mul_le_mul_of_nonneg_left (hAd i hi) ht
  rw [Int.mul_zero] at h1
  have h2 := hAx i hi
  omega

theorem ray_value (n : Nat) (c x d : Nat → Int) (t : Int) :
    dot n c (fun j => x j + t * d j) = dot n c x + t * dot n c d := by
  rw [dot_add_right, dot_smul_right]

theorem ray_unbounded (m n : Nat) (a : Nat → Nat → Int) (b c x d : Nat → Int)
    (hx : ∀ j, j < n → 0 ≤ x j) (hAx : ∀ i, i < m → mulVec n a x i ≤ b i)
    (hd : ∀ j, j < n → 0 ≤ d j) (hAd : ∀ i, i < m → mulVec n a d i ≤ 0)
    (hcd : 0 < dot n c d) :
    ∀ M : Int, ∃ z, PrimalFeasible m n a b z ∧ M < dot n c z := by
  intro M
  have ht : (0 : Int) ≤ ((M - dot n c x).natAbs : Int) + 1 := by omega
  refine ⟨_, ray_feasible m n a b x d hx hAx hd hAd _ ht, ?_⟩
  rw [ray_value]
  have h1 : (((M - dot n c x).natAbs : Int) + 1) * 1 ≤
      (((M - dot n c x).natAbs : Int) + 1) * dot n c d :=
    Int.mul_le_mul_of_nonneg_left (by omega) ht
  have h2 : M - dot n c x ≤ ((M - dot n c x).natAbs : Int) := Int.le_natAbs
  generalize (((M - dot n c x).natAbs : Int) + 1) * dot n c d = p at *
  omega

/-! ## Fixtures -/

/-- Matrix read from a list of rows; entries off the list are 0. -/
def mat (l : List (List Int)) : Nat → Nat → Int := fun i j => (l.getD i []).getD j 0

/-- Vector read from a list; entries off the list are 0. -/
def vec (l : List Int) : Nat → Int := fun j => l.getD j 0

/-- max `x0 + 2 x1` with `x0 <= 2`, `x1 <= 3`, `x0 + x1 <= 4`, `x >= 0`. -/
def fxA : Nat → Nat → Int := mat [[1, 0], [0, 1], [1, 1]]
def fxB : Nat → Int := vec [2, 3, 4]
def fxC : Nat → Int := vec [1, 2]
def fxX : Nat → Int := vec [1, 3]
def fxY : Nat → Int := vec [0, 1, 1]

theorem fx_primal_feasible : PrimalFeasible 3 2 fxA fxB fxX := by decide

theorem fx_dual_feasible : DualFeasible 3 2 fxA fxC fxY := by decide

theorem fx_zero_gap : dot 2 fxC fxX = 7 ∧ dot 3 fxY fxB = 7 := by decide

theorem fx_optimal : ∀ z, PrimalFeasible 3 2 fxA fxB z → dot 2 fxC z ≤ 7 := by
  have h := zero_gap_primal_optimal 3 2 fxA fxB fxC fxX fxY
    fx_dual_feasible.1 fx_dual_feasible.2 (by decide)
  intro z hz
  have := h z hz
  rw [fx_zero_gap.1] at this
  exact this

theorem fx_dual_optimal : ∀ y', DualFeasible 3 2 fxA fxC y' → 7 ≤ dot 3 y' fxB := by
  have h := zero_gap_dual_optimal 3 2 fxA fxB fxC fxX fxY
    fx_primal_feasible.1 fx_primal_feasible.2 (by decide)
  intro y' hy'
  have := h y' hy'
  rw [fx_zero_gap.2] at this
  exact this

/-- Without the zero gap the bound fails: `(0, 0)` is feasible and `(1, 3)` beats it. -/
theorem fx_gap_needed :
    dot 2 fxC (vec [0, 0]) < dot 3 fxY fxB ∧ PrimalFeasible 3 2 fxA fxB (vec [0, 0]) ∧
      dot 2 fxC (vec [0, 0]) < dot 2 fxC fxX := by decide

/-- `x0 + x1 <= 1` and `-x0 - x1 <= -3` with `x >= 0`: Farkas witness `y = (1, 1)`. -/
theorem farkas_fixture_infeasible :
    ¬ ∃ x, PrimalFeasible 2 2 (mat [[1, 1], [-1, -1]]) (vec [1, -3]) x :=
  farkas_infeasible 2 2 _ _ (vec [1, 1]) (by decide) (by decide) (by decide)

/-- `x0 + x1 = 1`, `2 x0 + 2 x1 = 3`: left-null witness `y = (2, -1)`, `y . b = -1`. -/
theorem left_null_fixture :
    ¬ ∃ x, ∀ i, i < 2 → mulVec 2 (mat [[1, 1], [2, 2]]) x i = vec [1, 3] i :=
  left_null_refutes 2 2 _ _ (vec [2, -1]) (by decide) (by decide)

/-- The same system has no rational solution: no integer `x` with `A x = D b` for any `D != 0`. -/
theorem left_null_fixture_rational (D : Int) (hD : D ≠ 0) :
    ¬ ∃ x, ∀ i, i < 2 → mulVec 2 (mat [[1, 1], [2, 2]]) x i = D * vec [1, 3] i :=
  left_null_refutes_scaled 2 2 _ _ (vec [2, -1]) D hD (by decide) (by decide)

/-- max `x0 + x1` with `x0 - x1 <= 1`: point `(0, 0)`, ray `(1, 1)`. -/
theorem ray_fixture_unbounded :
    ∀ M : Int, ∃ z, PrimalFeasible 1 2 (mat [[1, -1]]) (vec [1]) z ∧ M < dot 2 (vec [1, 1]) z :=
  ray_unbounded 1 2 _ _ _ (vec [0, 0]) (vec [1, 1]) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-! ## Countermodels: each hypothesis is needed -/

/-- Drop `x >= 0`: `A = [1]`, `b = 0`, `c = -1`, `x = -1`, `y = 0`. -/
theorem weak_duality_needs_x_nonneg :
    (∀ i, i < 1 → mulVec 1 (mat [[1]]) (vec [-1]) i ≤ vec [0] i) ∧
    (∀ i, i < 1 → 0 ≤ vec [0] i) ∧ (∀ j, j < 1 → vec [-1] j ≤ vecMul 1 (mat [[1]]) (vec [0]) j) ∧
    ¬ dot 1 (vec [-1]) (vec [-1]) ≤ dot 1 (vec [0]) (vec [0]) := by decide

/-- Drop `A x <= b`: `A = [1]`, `b = 0`, `c = 1`, `x = 1`, `y = 1`. -/
theorem weak_duality_needs_primal :
    (∀ j, j < 1 → 0 ≤ vec [1] j) ∧
    (∀ i, i < 1 → 0 ≤ vec [1] i) ∧ (∀ j, j < 1 → vec [1] j ≤ vecMul 1 (mat [[1]]) (vec [1]) j) ∧
    ¬ dot 1 (vec [1]) (vec [1]) ≤ dot 1 (vec [1]) (vec [0]) := by decide

/-- Drop `y >= 0`: `A = [-1]`, `b = 0`, `c = 1`, `x = 1`, `y = -1`. -/
theorem weak_duality_needs_y_nonneg :
    (∀ j, j < 1 → 0 ≤ vec [1] j) ∧ (∀ i, i < 1 → mulVec 1 (mat [[-1]]) (vec [1]) i ≤ vec [0] i) ∧
    (∀ j, j < 1 → vec [1] j ≤ vecMul 1 (mat [[-1]]) (vec [-1]) j) ∧
    ¬ dot 1 (vec [1]) (vec [1]) ≤ dot 1 (vec [-1]) (vec [0]) := by decide

/-- Drop `y^T A >= c`: `A = [1]`, `b = 1`, `c = 2`, `x = 1`, `y = 0`. -/
theorem weak_duality_needs_dual :
    (∀ j, j < 1 → 0 ≤ vec [1] j) ∧ (∀ i, i < 1 → mulVec 1 (mat [[1]]) (vec [1]) i ≤ vec [1] i) ∧
    (∀ i, i < 1 → 0 ≤ vec [0] i) ∧
    ¬ dot 1 (vec [2]) (vec [1]) ≤ dot 1 (vec [0]) (vec [1]) := by decide

/-- Drop `y >= 0` in Farkas: `-x0 <= 1` is feasible, `y = -1` has `y^T A = 1`, `y . b = -1`. -/
theorem farkas_needs_y_nonneg :
    (∀ j, j < 1 → 0 ≤ vecMul 1 (mat [[-1]]) (vec [-1]) j) ∧ dot 1 (vec [-1]) (vec [1]) < 0 ∧
    PrimalFeasible 1 1 (mat [[-1]]) (vec [1]) (vec [0]) := by decide

/-- The `x >= 0` of the problem form is needed (it is not a hypothesis of `farkas_infeasible`): `x0 <= -1`
    with `y = 1` meets the Farkas conditions, and the point `x = -1` solves `A x <= b`. -/
theorem farkas_needs_x_nonneg :
    (∀ i, i < 1 → 0 ≤ vec [1] i) ∧ (∀ j, j < 1 → 0 ≤ vecMul 1 (mat [[1]]) (vec [1]) j) ∧
    dot 1 (vec [1]) (vec [-1]) < 0 ∧
    (∀ i, i < 1 → mulVec 1 (mat [[1]]) (vec [-1]) i ≤ vec [-1] i) := by decide

/-- Drop `0 < D`: with `D = 0` the point `x = 0` meets `A x <= D b`. -/
theorem farkas_scaled_needs_pos :
    (∀ i, i < 1 → 0 ≤ vec [1] i) ∧ (∀ j, j < 1 → 0 ≤ vecMul 1 (mat [[1]]) (vec [1]) j) ∧
    dot 1 (vec [1]) (vec [-1]) < 0 ∧ (∀ j, j < 1 → 0 ≤ vec [0] j) ∧
    (∀ i, i < 1 → mulVec 1 (mat [[1]]) (vec [0]) i ≤ 0 * vec [-1] i) := by decide

/-- Drop `y^T A = 0`: `x0 = 1` is solvable, `y = 1` has `y . b = 1`. -/
theorem left_null_needs_annihilation :
    dot 1 (vec [1]) (vec [1]) ≠ 0 ∧ ¬ (∀ j, j < 1 → vecMul 1 (mat [[1]]) (vec [1]) j = 0) ∧
    (∀ i, i < 1 → mulVec 1 (mat [[1]]) (vec [1]) i = vec [1] i) := by decide

/-- Drop `D != 0`: with `D = 0` the point `x = 0` solves `A x = D b`. -/
theorem left_null_scaled_needs_nonzero :
    (∀ j, j < 2 → vecMul 2 (mat [[1, 1], [2, 2]]) (vec [2, -1]) j = 0) ∧
    dot 2 (vec [2, -1]) (vec [1, 3]) ≠ 0 ∧
    (∀ i, i < 2 → mulVec 2 (mat [[1, 1], [2, 2]]) (vec [0, 0]) i = 0 * vec [1, 3] i) := by decide

/-- Drop `0 <= t` in `ray_feasible`: `x = 0`, `d = 1`, `t = -1` leaves the orthant. -/
theorem ray_feasible_needs_t_nonneg :
    PrimalFeasible 1 1 (mat [[0]]) (vec [0]) (vec [0]) ∧ (∀ j, j < 1 → 0 ≤ vec [1] j) ∧
    (∀ i, i < 1 → mulVec 1 (mat [[0]]) (vec [1]) i ≤ 0) ∧
    ¬ PrimalFeasible 1 1 (mat [[0]]) (vec [0]) (fun j => vec [0] j + (-1) * vec [1] j) := by decide

/-- Drop `d >= 0`: max `-x0` with `x0 <= 0`, `x = 0`, `d = -1`; the value is at most 0. -/
theorem ray_needs_d_nonneg :
    PrimalFeasible 1 1 (mat [[1]]) (vec [0]) (vec [0]) ∧
    (∀ i, i < 1 → mulVec 1 (mat [[1]]) (vec [-1]) i ≤ 0) ∧ 0 < dot 1 (vec [-1]) (vec [-1]) ∧
    ¬ ∀ M : Int, ∃ z, PrimalFeasible 1 1 (mat [[1]]) (vec [0]) z ∧ M < dot 1 (vec [-1]) z := by
  refine ⟨by decide, by decide, by decide, fun h => ?_⟩
  obtain ⟨z, ⟨hz, _⟩, hlt⟩ := h 0
  have h0 := hz 0 (by decide)
  simp only [dot, sum, vec, List.getD, List.getElem?_cons_zero, Option.getD_some] at hlt
  omega

/-- Drop `A d <= 0`: max `x0` with `x0 <= 0`, `x = 0`, `d = 1`; the value is at most 0. -/
theorem ray_needs_Ad_nonpos :
    PrimalFeasible 1 1 (mat [[1]]) (vec [0]) (vec [0]) ∧
    (∀ j, j < 1 → 0 ≤ vec [1] j) ∧ 0 < dot 1 (vec [1]) (vec [1]) ∧
    ¬ ∀ M : Int, ∃ z, PrimalFeasible 1 1 (mat [[1]]) (vec [0]) z ∧ M < dot 1 (vec [1]) z := by
  refine ⟨by decide, by decide, by decide, fun h => ?_⟩
  obtain ⟨z, ⟨_, hAz⟩, hlt⟩ := h 0
  have h0 := hAz 0 (by decide)
  simp only [dot, mulVec, mat, sum, vec, List.getD, List.getElem?_cons_zero, Option.getD_some]
    at hlt h0
  omega

/-- Drop `0 < c . d`: objective `c = 0` with `x = 0`, `d = 1`; every value is 0. -/
theorem ray_needs_positive_value :
    PrimalFeasible 1 1 (mat [[0]]) (vec [0]) (vec [0]) ∧
    (∀ j, j < 1 → 0 ≤ vec [1] j) ∧ (∀ i, i < 1 → mulVec 1 (mat [[0]]) (vec [1]) i ≤ 0) ∧
    ¬ ∀ M : Int, ∃ z, PrimalFeasible 1 1 (mat [[0]]) (vec [0]) z ∧ M < dot 1 (vec [0]) z := by
  refine ⟨by decide, by decide, by decide, fun h => ?_⟩
  obtain ⟨z, _, hlt⟩ := h 0
  simp only [dot, sum, vec, List.getD, List.getElem?_cons_zero, Option.getD_some] at hlt
  omega

/-- Drop the feasible point: `x0 <= -1` with `x >= 0` is infeasible, though `d = (0, 1)` is a ray with
    `c . d = 1`. -/
theorem ray_needs_feasible_point :
    (∀ j, j < 2 → 0 ≤ vec [0, 1] j) ∧ (∀ i, i < 1 → mulVec 2 (mat [[1, 0]]) (vec [0, 1]) i ≤ 0) ∧
    0 < dot 2 (vec [0, 1]) (vec [0, 1]) ∧
    ¬ ∀ M : Int, ∃ z, PrimalFeasible 1 2 (mat [[1, 0]]) (vec [-1]) z ∧ M < dot 2 (vec [0, 1]) z := by
  refine ⟨by decide, by decide, by decide, fun h => ?_⟩
  obtain ⟨z, hz, _⟩ := h 0
  exact farkas_infeasible 1 2 (mat [[1, 0]]) (vec [-1]) (vec [1]) (by decide) (by decide) (by decide)
    ⟨z, hz⟩

/-- Drop `y^T A >= 0` in Farkas: `-x0 <= -1` with `y = 1`, `y^T A = -1`, `y . b = -1`; `x = 1` is feasible. -/
theorem farkas_needs_dual_nonneg :
    (∀ i, i < 1 → 0 ≤ vec [1] i) ∧ dot 1 (vec [1]) (vec [-1]) < 0 ∧
    ¬ (∀ j, j < 1 → 0 ≤ vecMul 1 (mat [[-1]]) (vec [1]) j) ∧
    PrimalFeasible 1 1 (mat [[-1]]) (vec [-1]) (vec [1]) := by decide

/-- Drop `y . b < 0` in Farkas: `x0 <= 0` with `y = 1`, `y . b = 0`; `x = 0` is feasible. -/
theorem farkas_needs_negative_value :
    (∀ i, i < 1 → 0 ≤ vec [1] i) ∧ (∀ j, j < 1 → 0 ≤ vecMul 1 (mat [[1]]) (vec [1]) j) ∧
    ¬ dot 1 (vec [1]) (vec [0]) < 0 ∧
    PrimalFeasible 1 1 (mat [[1]]) (vec [0]) (vec [0]) := by decide

/-- Drop `y >= 0` in the free form: `0 x0 <= 1` with `y = -1`, `y^T A = 0`, `y . b = -1`; `x = 0` solves it. -/
theorem farkas_free_needs_y_nonneg :
    (∀ j, j < 1 → vecMul 1 (mat [[0]]) (vec [-1]) j = 0) ∧ dot 1 (vec [-1]) (vec [1]) < 0 ∧
    (∀ i, i < 1 → mulVec 1 (mat [[0]]) (vec [0]) i ≤ vec [1] i) := by decide

/-- Drop `y . b != 0` in left-null: `x0 = 0` with `y = 0`; `x = 0` solves it. -/
theorem left_null_needs_nonzero_value :
    (∀ j, j < 1 → vecMul 1 (mat [[1]]) (vec [0]) j = 0) ∧ ¬ dot 1 (vec [0]) (vec [0]) ≠ 0 ∧
    (∀ i, i < 1 → mulVec 1 (mat [[1]]) (vec [0]) i = vec [0] i) := by decide

/-- Drop `x >= 0` in `ray_feasible`: `0 x0 <= 0`, `x = -1`, `d = 0`, `t = 0`. -/
theorem ray_feasible_needs_x_nonneg :
    (∀ i, i < 1 → mulVec 1 (mat [[0]]) (vec [-1]) i ≤ vec [0] i) ∧ (∀ j, j < 1 → 0 ≤ vec [0] j) ∧
    (∀ i, i < 1 → mulVec 1 (mat [[0]]) (vec [0]) i ≤ 0) ∧
    ¬ PrimalFeasible 1 1 (mat [[0]]) (vec [0]) (fun j => vec [-1] j + 0 * vec [0] j) := by decide

/-- Drop `A x <= b` in `ray_feasible`: `x0 <= 0`, `x = 1`, `d = 0`, `t = 0`. -/
theorem ray_feasible_needs_primal :
    (∀ j, j < 1 → 0 ≤ vec [1] j) ∧ (∀ j, j < 1 → 0 ≤ vec [0] j) ∧
    (∀ i, i < 1 → mulVec 1 (mat [[1]]) (vec [0]) i ≤ 0) ∧
    ¬ PrimalFeasible 1 1 (mat [[1]]) (vec [0]) (fun j => vec [1] j + 0 * vec [0] j) := by decide

/-- Drop `d >= 0` in `ray_feasible`: `0 x0 <= 0`, `x = 0`, `d = -1`, `t = 1`. -/
theorem ray_feasible_needs_d_nonneg :
    PrimalFeasible 1 1 (mat [[0]]) (vec [0]) (vec [0]) ∧
    (∀ i, i < 1 → mulVec 1 (mat [[0]]) (vec [-1]) i ≤ 0) ∧
    ¬ PrimalFeasible 1 1 (mat [[0]]) (vec [0]) (fun j => vec [0] j + 1 * vec [-1] j) := by decide

/-- Drop `A d <= 0` in `ray_feasible`: `x0 <= 0`, `x = 0`, `d = 1`, `t = 1`. -/
theorem ray_feasible_needs_Ad_nonpos :
    PrimalFeasible 1 1 (mat [[1]]) (vec [0]) (vec [0]) ∧ (∀ j, j < 1 → 0 ≤ vec [1] j) ∧
    ¬ PrimalFeasible 1 1 (mat [[1]]) (vec [0]) (fun j => vec [0] j + 1 * vec [1] j) := by decide

/-- Drop only `x >= 0` in `ray_unbounded`: `x0 <= -1`, `x = (-1, 0)` meets `A x <= b`, ray `d = (0, 1)`,
    and the problem with `x >= 0` is infeasible. -/
theorem ray_unbounded_needs_x_nonneg :
    (∀ i, i < 1 → mulVec 2 (mat [[1, 0]]) (vec [-1, 0]) i ≤ vec [-1] i) ∧
    (∀ j, j < 2 → 0 ≤ vec [0, 1] j) ∧ (∀ i, i < 1 → mulVec 2 (mat [[1, 0]]) (vec [0, 1]) i ≤ 0) ∧
    0 < dot 2 (vec [0, 1]) (vec [0, 1]) ∧
    ¬ ∀ M : Int, ∃ z, PrimalFeasible 1 2 (mat [[1, 0]]) (vec [-1]) z ∧ M < dot 2 (vec [0, 1]) z :=
  ⟨by decide, ray_needs_feasible_point⟩

/-- Drop only `A x <= b` in `ray_unbounded`: same problem, `x = (0, 0)` is nonnegative. -/
theorem ray_unbounded_needs_primal :
    (∀ j, j < 2 → 0 ≤ vec [0, 0] j) ∧
    (∀ j, j < 2 → 0 ≤ vec [0, 1] j) ∧ (∀ i, i < 1 → mulVec 2 (mat [[1, 0]]) (vec [0, 1]) i ≤ 0) ∧
    0 < dot 2 (vec [0, 1]) (vec [0, 1]) ∧
    ¬ ∀ M : Int, ∃ z, PrimalFeasible 1 2 (mat [[1, 0]]) (vec [-1]) z ∧ M < dot 2 (vec [0, 1]) z :=
  ⟨by decide, ray_needs_feasible_point⟩

/-- Drop `y . b < 0` in the free form: `0 x0 <= 0` with `y = 1`, `y^T A = 0`, `y . b = 0`; `x = 0`
solves it. -/
theorem farkas_free_needs_negative_value :
    (∀ i, i < 1 → 0 ≤ vec [1] i) ∧ (∀ j, j < 1 → vecMul 1 (mat [[0]]) (vec [1]) j = 0) ∧
    ¬ dot 1 (vec [1]) (vec [0]) < 0 ∧
    (∀ i, i < 1 → mulVec 1 (mat [[0]]) (vec [0]) i ≤ vec [0] i) := by decide

/-- Drop `y^T A = 0` in the free form: `x0 <= -1` with `y = 1`, `y . b = -1`; `x = -1` solves it. -/
theorem farkas_free_needs_annihilation :
    (∀ i, i < 1 → 0 ≤ vec [1] i) ∧ ¬ (∀ j, j < 1 → vecMul 1 (mat [[1]]) (vec [1]) j = 0) ∧
    dot 1 (vec [1]) (vec [-1]) < 0 ∧
    (∀ i, i < 1 → mulVec 1 (mat [[1]]) (vec [-1]) i ≤ vec [-1] i) := by decide

end ProjectionObstruction.DualWitness.LinearCertificates
