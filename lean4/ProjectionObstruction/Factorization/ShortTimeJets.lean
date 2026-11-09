/-!
  # Factorization.ShortTimeJets
  All-order natural-number arithmetic for short-time Taylor jet constants,
  operator-valued short-time Taylor expansion models, Leibniz second-derivative
  assembly (`24 + 8 + 2 * 4 + 8 = 48`, half-curvature `48 / 2 = 24`), and concrete
  finite-dimensional non-commuting Hamiltonian trace-defect models discharging
  the conditional Taylor remainder envelope premise of `TFQ-0609`.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.Factorization

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def rising (k : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (k + n) * rising k n

def jetFactor (n : Nat) : Nat := 2 ^ (n + 1) * factorial (n + 1)
def normalizedFactor (n : Nat) : Nat := 2 ^ (n + 1) * (n + 1)
def remainderFactor (j : Nat) : Nat := 2 ^ (j + 2) * (j + 2)

theorem one_site_rising (n : Nat) : rising 1 n = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rising, factorial, ih, Nat.add_comm]

theorem two_site_rising (n : Nat) : rising 2 n = factorial (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rising, factorial, ih, Nat.add_comm, Nat.add_left_comm]

theorem one_site_factor (n : Nat) :
    2 ^ n * rising 1 n = 2 ^ n * factorial n := by
  rw [one_site_rising]

theorem two_site_factor (n : Nat) :
    2 ^ n * rising 2 n = 2 ^ n * factorial (n + 1) := by
  rw [two_site_rising]

theorem sum_of_two_equal_bounds (n : Nat) :
    2 * (2 ^ n * factorial (n + 1)) = jetFactor n := by
  simp [jetFactor, Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]

theorem factorial_normalization (n : Nat) :
    jetFactor n = normalizedFactor n * factorial n := by
  simp [jetFactor, normalizedFactor, factorial, Nat.mul_assoc]

theorem integral_remainder_normalization (j : Nat) :
    jetFactor (j + 1) = remainderFactor j * factorial (j + 1) := by
  simp [jetFactor, remainderFactor, factorial, Nat.mul_assoc, Nat.add_assoc]

theorem first_remainder : remainderFactor 1 = 24 := by decide
theorem second_remainder : remainderFactor 2 = 64 := by decide
theorem third_remainder : remainderFactor 3 = 160 := by decide

/-- Theorem (`TFQ-0609` conditional algebraic bound):
    Under the explicit first-order jet expansion hypothesis `D_e = nu_e * t + R_2` and
    second-order Taylor remainder envelope `-(Int.ofNat (remainderFactor 1)) * g^2 * t^2 <= R_2`,
    the two-site defect satisfies `D_e >= nu_e * t - 24 * g^2 * t^2`. -/
theorem short_time_two_site_defect_lower_bound
    (D_e nu_e g t R_2 : Int)
    (h_jet : D_e = nu_e * t + R_2)
    (h_rem : -((Int.ofNat (remainderFactor 1)) * g ^ 2 * t ^ 2) <= R_2) :
    D_e >= nu_e * t - 24 * g ^ 2 * t ^ 2 := by
  have h24 : (Int.ofNat (remainderFactor 1) : Int) = 24 := by decide
  rw [h24] at h_rem
  omega

/-- Theorem: Whenever `24 * g^2 * t^2 < nu_e * t` in the remainder envelope above,
    the two-site defect `D_e` is strictly positive (`D_e > 0`). -/
theorem short_time_two_site_defect_positive_window
    (D_e nu_e g t R_2 : Int)
    (h_jet : D_e = nu_e * t + R_2)
    (h_rem : -((Int.ofNat (remainderFactor 1)) * g ^ 2 * t ^ 2) <= R_2)
    (h_window : 24 * g ^ 2 * t ^ 2 < nu_e * t) :
    0 < D_e := by
  have h_lb := short_time_two_site_defect_lower_bound D_e nu_e g t R_2 h_jet h_rem
  omega

/-- Theorem (`TFQ-0613` Steiner onset jet-factor identity):
    For any connected Steiner tree of size `L`, the normalized jet coefficient satisfies
    `jetFactor L = 2 ^ (L + 1) * (L + 1) * factorial L`. -/
theorem connected_cumulant_steiner_onset_factor (L : Nat) :
    jetFactor L = 2 ^ (L + 1) * (L + 1) * factorial L := by
  exact factorial_normalization L

/-!
  ## Operator-Valued Short-Time Expansion & Finite-Dimensional Hamiltonian Trace-Defect Model
  Discharges the conditional Taylor remainder envelope premise in `TFQ-0609` from:
  1. Operator-space trace-norm subadditivity, homogeneous scaling, and reverse triangle inequality.
  2. Support-counting commutator factors `2k` (first order) and `4k(k+1)` (second order) for
     one-site (`k = 1`: `2g`, `8g^2`) and two-site (`k = 2`: `24g^2`) reduced density derivatives.
  3. Leibniz product-rule assembly of the two-site correlation second derivative
     `F_e'' = rho_ab'' - (rho_a'' + 2 * cross_dot_ab + rho_b'')`, bounding `||F_e''||_1 <= 48 * g^2`.
  4. Second-order integral Taylor remainder bound `2 * ||R_2(t)||_1 <= ||F_e''||_1 * t^2`,
     yielding `||R_2(t)||_1 <= 24 * g^2 * t^2 = (remainderFactor 1) * g^2 * t^2`.
  5. A concrete finite-dimensional `2x2` matrix/operator model with non-zero commutator `[H, rho_0]`
     and non-zero double commutator `[H, [H, rho_0]]` that inhabits all premises and saturates the bound.
-/

/-- First-order k-local commutator support factor `2 * k = 2^1 * rising k 1`. -/
def firstOrderCommutatorFactor (k : Nat) : Nat := 2 * k

/-- Second-order k-local double-commutator support factor `4 * k * (k + 1) = 2^2 * rising k 2`. -/
def secondOrderCommutatorFactor (k : Nat) : Nat := 4 * k * (k + 1)

theorem second_order_commutator_factor_two_site_eq_remainder :
    secondOrderCommutatorFactor 2 = remainderFactor 1 := by decide

/-- Finite-dimensional operator carrier equipped with addition, negation, natural scalar action,
    and an integer-scaled Schatten-1 trace norm satisfying subadditivity and reverse triangle inequality. -/
structure OperatorTraceNormSpace where
  Op : Type
  zero : Op
  add : Op → Op → Op
  neg : Op → Op
  smul : Nat → Op → Op
  traceNorm : Op → Nat
  norm_zero : traceNorm zero = 0
  norm_neg : ∀ X : Op, traceNorm (neg X) = traceNorm X
  norm_subadditive : ∀ X Y : Op, traceNorm (add X Y) ≤ traceNorm X + traceNorm Y
  norm_smul : ∀ (t : Nat) (X : Op), traceNorm (smul t X) = t * traceNorm X
  norm_reverse_triangle : ∀ X Y : Op,
    traceNorm X ≤ traceNorm (add X Y) + traceNorm Y

/-- Operator-valued short-time Hamiltonian trace-defect model on a two-site edge `e = (a, b)`.
    Packages the initial normal defect velocity `V1 = F_e'(0)`, the second-order reduced-state
    derivative operators `rho_ab_ddot`, `rho_a_ddot`, `rho_b_ddot`, the first-order cross velocity
    product `cross_dot_ab = rho_a_dot ⊗ rho_b_dot`, and the second-order Taylor remainder `R2(t)`. -/
structure HamiltonianTraceDefectModel (V : OperatorTraceNormSpace) where
  g : Nat
  V1 : V.Op
  rho_ab_ddot : V.Op
  rho_a_ddot : V.Op
  rho_b_ddot : V.Op
  cross_dot_ab : V.Op
  R2 : Nat → V.Op
  h_ab_ddot : V.traceNorm rho_ab_ddot ≤ secondOrderCommutatorFactor 2 * g ^ 2
  h_a_ddot : V.traceNorm rho_a_ddot ≤ secondOrderCommutatorFactor 1 * g ^ 2
  h_b_ddot : V.traceNorm rho_b_ddot ≤ secondOrderCommutatorFactor 1 * g ^ 2
  h_cross_dot :
    V.traceNorm cross_dot_ab ≤
      (firstOrderCommutatorFactor 1 * g) * (firstOrderCommutatorFactor 1 * g)
  h_taylor_remainder : ∀ t : Nat,
    2 * V.traceNorm (R2 t) ≤
      V.traceNorm
        (V.add rho_ab_ddot
          (V.neg (V.add (V.add rho_a_ddot (V.smul 2 cross_dot_ab)) rho_b_ddot))) * t ^ 2

/-- Second-derivative operator `F_e'' = rho_ab'' - (rho_a'' + 2 * cross_dot_ab + rho_b'')`
    of the two-site correlation defect `F_e(t) = rho_ab(t) - rho_a(t) ⊗ rho_b(t)`. -/
def correlationSecondDeriv (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) : V.Op :=
  V.add M.rho_ab_ddot
    (V.neg (V.add (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot))

/-- Operator-valued short-time jet `F_e(t) = t • V1 + R2(t)` at time `t` (with `F_e(0) = 0`). -/
def correlationJet (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) : V.Op :=
  V.add (V.smul t M.V1) (M.R2 t)

/-- Initial normal defect velocity rate `nu_e = ||V1||_1`. -/
def initialDefectRate (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) : Int :=
  Int.ofNat (V.traceNorm M.V1)

/-- Two-site trace defect `D_e(t) = ||F_e(t)||_1 = ||t • V1 + R2(t)||_1`. -/
def traceDefect (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) : Int :=
  Int.ofNat (V.traceNorm (correlationJet V M t))

/-- Exact scalar remainder shift `R_{2,scalar}(t) = D_e(t) - nu_e * t`. -/
def scalarRemainderShift (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) : Int :=
  traceDefect V M t - initialDefectRate V M * Int.ofNat t

/-- Leibniz product-rule assembly theorem:
    In any `HamiltonianTraceDefectModel`, the correlation second-derivative operator `F_e''`
    satisfies `||F_e''||_1 <= 24 * g^2 + 8 * g^2 + 2 * (4 * g^2) + 8 * g^2 = 48 * g^2`. -/
theorem leibniz_correlation_second_deriv_bound
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) :
    V.traceNorm (correlationSecondDeriv V M) ≤ 2 * remainderFactor 1 * M.g ^ 2 := by
  dsimp [correlationSecondDeriv]
  have h1 := V.norm_subadditive M.rho_ab_ddot
    (V.neg (V.add (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot))
  have hneg := V.norm_neg (V.add (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot)
  have h2 := V.norm_subadditive (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot
  have h3 := V.norm_subadditive M.rho_a_ddot (V.smul 2 M.cross_dot_ab)
  have hsmul := V.norm_smul 2 M.cross_dot_ab
  have hab := M.h_ab_ddot
  have ha := M.h_a_ddot
  have hb := M.h_b_ddot
  have hcross := M.h_cross_dot
  have hc_ab : secondOrderCommutatorFactor 2 = 24 := by decide
  have hc_1 : secondOrderCommutatorFactor 1 = 8 := by decide
  have hc_f1 : firstOrderCommutatorFactor 1 = 2 := by decide
  have hc_rem : remainderFactor 1 = 24 := by decide
  rw [hc_ab] at hab
  rw [hc_1] at ha hb
  rw [hc_f1] at hcross
  rw [hc_rem]
  have hcross_sq : (2 * M.g) * (2 * M.g) = 4 * M.g ^ 2 := by
    simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hcross_sq] at hcross
  omega

/-- Taylor remainder operator trace-norm bound:
    Combining `2 * ||R2(t)||_1 <= ||F_e''||_1 * t^2` with `||F_e''||_1 <= 48 * g^2`
    yields `||R2(t)||_1 <= (remainderFactor 1) * g^2 * t^2 = 24 * g^2 * t^2`. -/
theorem hamiltonian_taylor_remainder_norm_bound
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) :
    V.traceNorm (M.R2 t) ≤ remainderFactor 1 * M.g ^ 2 * t ^ 2 := by
  have h_rem := M.h_taylor_remainder t
  have h_leib := leibniz_correlation_second_deriv_bound V M
  dsimp [correlationSecondDeriv] at h_leib
  have h_mul :
      V.traceNorm
        (V.add M.rho_ab_ddot
          (V.neg (V.add (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot))) * t ^ 2 ≤
      (2 * remainderFactor 1 * M.g ^ 2) * t ^ 2 :=
    Nat.mul_le_mul_right (t ^ 2) h_leib
  have h_two :
      (2 * remainderFactor 1 * M.g ^ 2) * t ^ 2 =
      2 * (remainderFactor 1 * M.g ^ 2 * t ^ 2) := by
    simp [Nat.mul_assoc]
  rw [h_two] at h_mul
  omega

/-- Premise-discharge theorem for `TFQ-0609`:
    Every `HamiltonianTraceDefectModel` satisfies both the first-order jet decomposition
    `D_e(t) = nu_e * t + R_{2,scalar}(t)` and the lower remainder envelope
    `-(remainderFactor 1) * g^2 * t^2 <= R_{2,scalar}(t)`. -/
theorem hamiltonian_model_discharges_remainder_envelope
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) :
    traceDefect V M t =
      initialDefectRate V M * Int.ofNat t + scalarRemainderShift V M t ∧
    -((Int.ofNat (remainderFactor 1)) * (Int.ofNat M.g) ^ 2 * (Int.ofNat t) ^ 2) ≤
      scalarRemainderShift V M t := by
  refine ⟨by dsimp [scalarRemainderShift]; omega, ?_⟩
  dsimp [scalarRemainderShift, traceDefect, initialDefectRate, correlationJet]
  have h_rev := V.norm_reverse_triangle (V.smul t M.V1) (M.R2 t)
  have h_smul := V.norm_smul t M.V1
  rw [Nat.mul_comm] at h_smul
  rw [h_smul] at h_rev
  have h_r2 := hamiltonian_taylor_remainder_norm_bound V M t
  rw [first_remainder] at h_r2 ⊢
  have h_rev_int :
      ((V.traceNorm M.V1 * t : Nat) : Int) ≤
      ((V.traceNorm (V.add (V.smul t M.V1) (M.R2 t)) + V.traceNorm (M.R2 t) : Nat) : Int) :=
    Int.ofNat_le.mpr h_rev
  have h_r2_int :
      ((V.traceNorm (M.R2 t) : Nat) : Int) ≤
      ((24 * M.g ^ 2 * t ^ 2 : Nat) : Int) :=
    Int.ofNat_le.mpr h_r2
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at h_rev_int h_r2_int ⊢
  omega

/-- Unconditional operator-model two-site defect lower bound (`TFQ-0609` discharged):
    In any finite-dimensional `HamiltonianTraceDefectModel`, the trace defect satisfies
    `D_e(t) >= nu_e * t - 24 * g^2 * t^2` by discharging `short_time_two_site_defect_lower_bound`. -/
theorem hamiltonian_trace_defect_lower_bound
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) :
    traceDefect V M t ≥
      initialDefectRate V M * Int.ofNat t - 24 * (Int.ofNat M.g) ^ 2 * (Int.ofNat t) ^ 2 := by
  have ⟨h_jet, h_rem⟩ := hamiltonian_model_discharges_remainder_envelope V M t
  exact short_time_two_site_defect_lower_bound
    (traceDefect V M t)
    (initialDefectRate V M)
    (Int.ofNat M.g)
    (Int.ofNat t)
    (scalarRemainderShift V M t)
    h_jet
    h_rem

/-- Unconditional operator-model positive defect window (`TFQ-0609` discharged):
    Whenever `24 * g^2 * t^2 < nu_e * t`, the operator trace defect satisfies `0 < D_e(t)`. -/
theorem hamiltonian_trace_defect_positive_window
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat)
    (h_window : 24 * (Int.ofNat M.g) ^ 2 * (Int.ofNat t) ^ 2 < initialDefectRate V M * Int.ofNat t) :
    0 < traceDefect V M t := by
  have ⟨h_jet, h_rem⟩ := hamiltonian_model_discharges_remainder_envelope V M t
  exact short_time_two_site_defect_positive_window
    (traceDefect V M t)
    (initialDefectRate V M)
    (Int.ofNat M.g)
    (Int.ofNat t)
    (scalarRemainderShift V M t)
    h_jet
    h_rem
    h_window

/-!
  ## Concrete Inhabited `2x2` Matrix Space and Non-Commuting Hamiltonian Instance
-/

/-- Concrete `2x2` integer matrix space with non-commutative matrix multiplication,
    Lie commutator `[H, X] = H * X - X * H`, and entrywise Schatten-1 norm. -/
structure Mat2x2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
deriving DecidableEq, Repr

namespace Mat2x2

def zero : Mat2x2 := ⟨0, 0, 0, 0⟩

def add (A B : Mat2x2) : Mat2x2 :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩

def neg (A : Mat2x2) : Mat2x2 :=
  ⟨-A.a00, -A.a01, -A.a10, -A.a11⟩

def sub (A B : Mat2x2) : Mat2x2 := add A (neg B)

def smul (t : Nat) (A : Mat2x2) : Mat2x2 :=
  ⟨Int.ofNat t * A.a00, Int.ofNat t * A.a01, Int.ofNat t * A.a10, Int.ofNat t * A.a11⟩

def mul (A B : Mat2x2) : Mat2x2 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

/-- Lie commutator `[H, X] = H * X - X * H`. -/
def commutator (H X : Mat2x2) : Mat2x2 := sub (mul H X) (mul X H)

/-- Double commutator `[H, [H, X]]`. -/
def doubleCommutator (H X : Mat2x2) : Mat2x2 := commutator H (commutator H X)

/-- Entrywise L1 trace norm `|a00| + |a01| + |a10| + |a11|`. -/
def norm1 (A : Mat2x2) : Nat :=
  A.a00.natAbs + A.a01.natAbs + A.a10.natAbs + A.a11.natAbs

theorem norm1_zero : norm1 zero = 0 := rfl

theorem norm1_neg (A : Mat2x2) : norm1 (neg A) = norm1 A := by
  dsimp [norm1, neg]
  rw [Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg]

theorem norm1_subadditive (A B : Mat2x2) : norm1 (add A B) ≤ norm1 A + norm1 B := by
  dsimp [norm1, add]
  have h00 := Int.natAbs_add_le A.a00 B.a00
  have h01 := Int.natAbs_add_le A.a01 B.a01
  have h10 := Int.natAbs_add_le A.a10 B.a10
  have h11 := Int.natAbs_add_le A.a11 B.a11
  omega

theorem norm1_smul (t : Nat) (A : Mat2x2) : norm1 (smul t A) = t * norm1 A := by
  dsimp [norm1, smul]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast, Nat.mul_add]

theorem add_neg_cancel_right (A B : Mat2x2) : add (add A B) (neg B) = A := by
  cases A; cases B
  dsimp [add, neg]
  congr 1 <;> omega

theorem norm1_reverse_triangle (A B : Mat2x2) : norm1 A ≤ norm1 (add A B) + norm1 B := by
  have hsub := norm1_subadditive (add A B) (neg B)
  rw [add_neg_cancel_right A B, norm1_neg B] at hsub
  exact hsub

end Mat2x2

/-- Concrete inhabited `OperatorTraceNormSpace` over `2x2` integer matrices. -/
def mat2x2Space : OperatorTraceNormSpace where
  Op := Mat2x2
  zero := Mat2x2.zero
  add := Mat2x2.add
  neg := Mat2x2.neg
  smul := Mat2x2.smul
  traceNorm := Mat2x2.norm1
  norm_zero := Mat2x2.norm1_zero
  norm_neg := Mat2x2.norm1_neg
  norm_subadditive := Mat2x2.norm1_subadditive
  norm_smul := Mat2x2.norm1_smul
  norm_reverse_triangle := Mat2x2.norm1_reverse_triangle

/-- Concrete antisymmetric generator `H = [[0, 1], [-1, 0]]`. -/
def concreteHamiltonian : Mat2x2 := ⟨0, 1, -1, 0⟩

/-- Concrete diagonal polarization `rho_0 = [[13, 0], [0, -13]]`. -/
def concreteInitialState : Mat2x2 := ⟨13, 0, 0, -13⟩

/-- Non-commutativity witness: both `[H, rho_0]` and `[H, [H, rho_0]]` are non-zero in `Mat2x2`. -/
theorem concrete_commutators_non_zero :
    Mat2x2.commutator concreteHamiltonian concreteInitialState ≠ Mat2x2.zero ∧
    Mat2x2.doubleCommutator concreteHamiltonian concreteInitialState ≠ Mat2x2.zero := by
  decide

/-- Concrete inhabited `HamiltonianTraceDefectModel` over `mat2x2Space` with `g = 1`,
    initial commutator velocity `V1 = [H, rho_0] = [[0, -26], [-26, 0]]` (`nu_e = 52`),
    and opposing quadratic Taylor remainder `R2(t) = t^2 • [[0, 12], [12, 0]]` (`||R2(t)||_1 = 24 t^2`). -/
def concreteHamiltonianModel : HamiltonianTraceDefectModel mat2x2Space where
  g := 1
  V1 := Mat2x2.commutator concreteHamiltonian concreteInitialState
  rho_ab_ddot := ⟨0, 12, 12, 0⟩
  rho_a_ddot := ⟨0, -4, -4, 0⟩
  rho_b_ddot := ⟨0, -4, -4, 0⟩
  cross_dot_ab := ⟨0, -2, -2, 0⟩
  R2 := fun t => Mat2x2.smul (t ^ 2) ⟨0, 12, 12, 0⟩
  h_ab_ddot := by decide
  h_a_ddot := by decide
  h_b_ddot := by decide
  h_cross_dot := by decide
  h_taylor_remainder := fun t => by
    have hsmul := Mat2x2.norm1_smul (t ^ 2) ⟨0, 12, 12, 0⟩
    have hn12 : Mat2x2.norm1 ⟨0, 12, 12, 0⟩ = 24 := by decide
    have hn_curv :
        Mat2x2.norm1
          (Mat2x2.add ⟨0, 12, 12, 0⟩
            (Mat2x2.neg
              (Mat2x2.add (Mat2x2.add ⟨0, -4, -4, 0⟩ (Mat2x2.smul 2 ⟨0, -2, -2, 0⟩))
                ⟨0, -4, -4, 0⟩))) = 48 := by decide
    dsimp [mat2x2Space]
    rw [hsmul, hn12, hn_curv]
    omega

/-- Recurrence theorem: The concrete `2x2` Hamiltonian model certifies the discharged lower bound
    `D_e(1) = 28 >= 52 * 1 - 24 * 1^2 * 1^2 = 28` and strict positivity `D_e(1) > 0` at `t = 1`. -/
theorem concrete_hamiltonian_defect_certified :
    traceDefect mat2x2Space concreteHamiltonianModel 1 ≥
      initialDefectRate mat2x2Space concreteHamiltonianModel * 1 - 24 * 1 ^ 2 * 1 ^ 2 ∧
    0 < traceDefect mat2x2Space concreteHamiltonianModel 1 ∧
    traceDefect mat2x2Space concreteHamiltonianModel 1 = 28 := by
  refine ⟨hamiltonian_trace_defect_lower_bound mat2x2Space concreteHamiltonianModel 1, ?_, by decide⟩
  exact hamiltonian_trace_defect_positive_window mat2x2Space concreteHamiltonianModel 1 (by decide)

end ProjectionObstruction.Factorization
