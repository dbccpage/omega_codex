import ProjectionObstruction.DualWitness.GeneralCertificate
import WitnessedDifference.ComponentRepair

/-!
# Gamma reconciliation, residual splitting, the closure premium and the repair-policy refutation

Sources (read-only). TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
`code/rust/src/functional/gamma_reconciliation.rs`, `code/rust/src/functional/residual_splitting.rs`,
`code/rust/src/wdp/solver_of_solvers.rs`. PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`: `code/rust/core_functional/src/gamma_reconciliation.rs`
(`RepairQuotientProblem`, `verify_vertex_table`, `verify_vertex_farkas`, `verify_value_gap`,
`verify_zero_test_gap`, `verify_raw_descent`, `verify_quotient_descent`),
`code/rust/core_functional/src/residual_splitting.rs` (`weighted_l1_operator_norm`,
`ResidualSplittingCertificate::verify`, `verify_transport`),
`code/rust/core_solvers/src/solver_cohomology_splitting.rs` (the LP4 distortion system and the
13-row certificate test), `code/rust/core_wdp/src/solver_of_solvers.rs` (the strict closedness gap
fixture, `closure_premium`, the status labels) and
`code/rust/tests/core_wdp/derivation_controls/wdp_repair_policy.rs`. The two Rust copies of each
functional file carry the same checks (the TFQM copy has no doc comments). This module is a Lean 4.33
core-only reconstruction from the stated claims, not a copy of any legacy proof.

Layers. Formal distinction: the vertex criterion and the sandwich are statements about given finite
data. Structural obstruction: the Farkas value gap, the 13-row relaxation (no contractive complement
of `span(1,1,1)`) and the closure premium. Operational specification: only the gate of the repair
policy (accept a step iff `Φ₁` strictly decreases) is modelled, as `StrictRun`. No performed
witnessing is claimed; no solver is run.

Content.
(1) Gamma reconciliation. Data `D : Fin m → Fin n → Int`, `A : Fin m → Fin k → Int`, weights
`w : Fin m → Nat`. `rawGamma` is `‖D x‖_{1,w}`, `repairedGamma` is `‖D x + A u‖_{1,w}`, the objective
of `Γquot(x) = min_u`. `quotient_dual_bound` (box weak duality, reusing `dotProduct_le_weightedL1`
of DER-115): `z` in the box with `Aᵀ z = 0` gives `⟨z, D x⟩ ≤ ‖D x + A u‖` for every `u`.
`vertex_table_sufficiency` and `vertex_table_raw_eq_quot`: if every sign vector `s` has a
`VertexExtension` (box, `Aᵀ z = 0`, `Dᵀ z = Dᵀ (w ⊙ s)`), then `Γraw(x)` is the attained minimum
`Γquot(x)` at every `x`; the sign of `D x` is decided entrywise on `Int` (`signOf`).
`farkas_value_gap`: multipliers `upper, lower ≥ 0`, `λ`, `μ` with
`upper - lower + A λ + D μ = 0` and `w · (upper + lower) + ⟨μ, Dᵀ (w ⊙ s)⟩ < 0` give the explicit
gap `‖D x + A u‖ < ‖D x‖` at `x = -μ`, `u = -λ`. `farkas_excludes_extension`: a vertex with an
extension has no such certificate. `zero_test_gap`, `zero_tests_agree_iff` (the vector zero tests
"`D x + A u = 0` for some `u`" and "`D x = 0`" agree for every `x` iff `im D ∩ im A = 0`; it is stated
on the vectors, and the step to `Γ = 0` for positive weights is not restated), `raw_descent` (`D d₀ = 0`) and `quotient_descent` (`D d₀ = A G`).
Fixtures: the duplicated repair `D = (1,1)ᵀ`, `A = (1,0)ᵀ` (`dup_raw`, `dup_quot`: `2` vs `1`;
`dup_weighted`: `5` vs `3` for weights `(2,3)`; `dup_farkas_gap` replays the source certificate;
`dup_no_vertex_table` follows from the sufficiency theorem and the gap; `dup_mixed_vertex_extends`);
the opposite repair `A = (1,-1)ᵀ` with its complete table (`opp_table_complete`, `opp_raw_eq_quot`);
`D = A = (1)` (`identity_zero_test_gap`, `identity_no_raw_descent`, `identity_quotient_descent`).
(2) Residual splitting. `weightedL1_mulVec_le`: column masses `Σ_i w_i |L_ij| ≤ N w_j` give
`‖L y‖_{1,w} ≤ N ‖y‖_{1,w}` (the weighted operator norm is `max_j Σ_i w_i |L_ij| / w_j`).
`residual_sandwich` at scale `c`: from `c x - L x = d₀ (P x)` and `L d₀ = 0`, every lower bound of
`a ↦ ‖c x - d₀ a‖` is at most `‖L x‖`, and `‖L x‖ ≤ N ‖x - d₀ a‖` for every `a`; with `L = c L_true`
this is `Φ₁(x) ≤ ‖L_true x‖ ≤ ‖L_true‖ Φ₁(x)`. The diagonal line in `Q²` with `H = p / c`:
`line2_identities` (`C + L = c I`, `C C = c C`, `L d₀ = 0`, `C = d₀ P`), `line2_split`,
`line2_colSum` (`‖L_H‖ = |H| + |H - 1|`), `line2_contractive_iff` (`‖L_H‖ ≥ 1`, equal to `1` iff
`0 ≤ H ≤ 1`), `line2_half_sandwich` (`H = 1/2`), `line2_two_distortion_three` (`H = 2`, norm `3`,
attained at `e₁`), `weighted_norm_seven`, `line2_transport`.
(3) No contractive complement of `span(1,1,1)` in `Q³`. `four_thirds_relaxation`: the 13 rows of the
source (scale `s`, bound `T`, `τ = T / s`) imply `4 s ≤ 3 T`, so every `τ < 4/3` (among them `1` and
`1333/1000`) is infeasible; `no_contractive_complement_line3`; `four_thirds_floor` at every scale
(at `s = 3` it is `ComponentRepair.some_column_ge_four_thirds`); `four_thirds_attained`;
`farkas13_replays` and `farkas13_tampered` replay the all-ones certificate as integer data.
(4) Closure premium. Filled triangle `012` with pendant cycle `0 → 3 → 1`, weights `(1,1,1,5,5)`,
`ω = (-1,0,0,1,1)`. `premium_span_lower` (`v* ≥ 4`, through `weak_duality_of_box_cocycle`),
`premium_closed_lower` (`v_closed ≥ 16/3` over closed residuals), `closure_premium` (at scale `3`:
minima `12` and `16`, premium `4/3` unscaled), `premium_span_attained_unscaled`.
(5) Repair policy. `nat_strict_decrease_impossible` (on `Nat` strict decrease terminates),
`one_cell_run_strict`, `one_cell_no_uniform_decrement`; the filled triangle with gauge repairs only:
`tri_phi` (`Φ₁ = |d₁ x|`, so `Γ₂ / Φ₁ = 1` whenever `Φ₁ > 0`; the ratio has no value at `Φ₁ = 0`),
`tri_run_value`, `tri_run_strict`, `tri_coboundary_edit_refused`, and
`strict_decrease_does_not_terminate`: the iterates `δ_n = 2^-n (1, 1, 0)` (at scale `2^N`, `n ≤ N`)
have `Φ₁(δ_n)` equal to the run value `2 / 2^n` as an attained minimum, positive at every step, every
step is accepted by the gate, and the values fall below every `ε = p / q > 0`. Termination here means
a finite accepted run that reaches `Φ₁ = 0`; the gate accepts this run forever and it never does.

Status labels (documentation only). The source labels a window `ExactRepair` (`v* = 0`),
`ClosedResidual` (`v* > 0`, `v_closed = v*`) or `ActiveClosureFailure` (`v_closed > v*`). These
compare two optimal values. The Omega classifier labels of DER-54 and
`scripts/check_l1_cochain_classifier.py` (`EXACT`, `CLOSURE_FAILURE`, `CLOSED_NONEXACT`) test the
predicates `d₁ ω = 0` and `ω ∈ im d₀` on one cochain. The same-sounding names are different
predicates: the premium fixture has `d₁ ω = -1 ≠ 0` and a value gap, while a cochain can fail closure
with zero premium (the source's 13-edge carrier). Inside `wdp_repair_policy.rs` the label
`ActiveClosureFailure` means `Γ₂ > 0` on the current state, a third use.

Admissions, by name: `S0_lean_core_host` (Lean 4.33 core only); Int carrier at common denominator
scale (rational data are assumed cleared; every bound is stated at an arbitrary scale `c` or `s`
where it matters, which covers rational data only, never real data); weights are `Nat`; matrices are
functions `Fin m → Fin n → Int`; sign vectors are `Fin m → Bool` (`true` is `+1`); the zero-test and
`signOf` conventions (`0` gets sign `+1`); `StrictRun` models only the strict-decrease gate.

Bounds and minima. `vertex_table_raw_eq_quot`: task `Γquot(x)`, comparison class all integer repairs
`u` at the given scale, cost `‖D x + A u‖_{1,w}`. `residual_sandwich`: task `Φ₁(x)`, class all
`a`, cost `‖x - d₀ a‖_{1,w}`, against the residual `L x`. `four_thirds_floor`: task the distortion of a
projection onto `span(1,1,1)`, class all projections `e aᵀ / s` with `Σ a = s` (every projection onto
that line has this form), cost the largest column mass of `L`. `closure_premium`: task the distance of
`ω` to `im d₀ + im ∂₂`, class all gauges (respectively all gauges with closed residual), cost the
weighted `ℓ¹` norm.

Restated. (a) The statement "if `C + L = I`, `C C = C` and `L d₀ = 0` then
`Φ₁ ≤ ‖L x‖`" is false as written: `sandwich_needs_image` gives `d₀ = 0`, `C = 1`, `L = 0`. The source
check also replays `B = d₀ F` and `C = B (U + H Q)`, which give `im C ⊆ im d₀`; the theorem carries that
condition as `c x - L x = d₀ (P x)` and does not use `C C = C`. (b) The vertex criterion is carried in
the sufficiency direction and in the direction "a supplied Farkas certificate gives a gap"; the
converse (every failed vertex has a certificate) is the Farkas lemma and is not carried. (c) The
13-row system is the source's hand reduction (one side of each absolute value and `Σ a ≥ s`); it is a
relaxation of LP4, so its infeasibility implies infeasibility of LP4. (d) The repair-policy values
`2^-n` are carried as numerator/denominator pairs over `Nat`, and the triangle iterates at a common
scale `2^N`.

Left out: LP strong duality and the Farkas lemma itself; the necessity direction of the vertex
criterion; the LP4 system in the `H` parametrisation for `Q³`; `MAX_VERTEX_ROWS` (a resource fence of
the checker, not mathematics); the review counterexample, the bowtie and the 13-edge carrier of
`solver_of_solvers` (checked in `scripts/check_gamma_reconciliation.py` only); the window lift and the
30-edge carrier (not carried); any continuum or real-valued statement.

Negative fixtures: `dup_no_vertex_table`, `sufficiency_needs_box`, `sufficiency_needs_annihilation`,
`sandwich_needs_image`, `identity_no_raw_descent`, `farkas13_tampered`,
`premium_span_attained_unscaled` (the unrestricted optimum is not closed),
`tri_coboundary_edit_refused`.
-/

namespace WitnessedDifference.GammaReconciliation

open ProjectionObstruction.DualWitness
open WitnessedDifference.ComponentRepair (qabs qabs_nonneg le_qabs neg_le_qabs IsMinValue colNorm)

/-! ## Matrices over `Int` and sum lemmas -/

/-- `M x` for `M : Fin m → Fin n → Int`. -/
def mulVec {m n : Nat} (M : Fin m → Fin n → Int) (x : Fin n → Int) : Fin m → Int :=
  fun i => finSum n (fun j => M i j * x j)

/-- `Mᵀ z` for `M : Fin m → Fin n → Int`. -/
def mulVecT {m n : Nat} (M : Fin m → Fin n → Int) (z : Fin m → Int) : Fin n → Int :=
  fun j => finSum m (fun i => M i j * z i)

/-- The matrix product `M N`. -/
def matMul {m n p : Nat} (M : Fin m → Fin n → Int) (N : Fin n → Fin p → Int) : Fin m → Fin p → Int :=
  fun i l => finSum n (fun j => M i j * N j l)

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [ih]; rfl

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.mul_add]

theorem finSum_mul_right (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  rw [Int.mul_comm (finSum n f) c, ← finSum_mul_left]
  exact finSum_congr n _ _ (fun i => Int.mul_comm (f i) c)

theorem finSum_neg (n : Nat) (f : Fin n → Int) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    omega

/-- Exchange of two finite sums. -/
theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) = finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j), ← finSum_add]

/-- The finite triangle inequality, stated with `natAbs`. -/
theorem natAbs_finSum_le (n : Nat) (f : Fin n → Int) :
    Int.ofNat (Int.natAbs (finSum n f)) ≤ finSum n (fun i => Int.ofNat (Int.natAbs (f i))) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have h2 := Int.natAbs_add_le (f ⟨0, Nat.zero_lt_succ n⟩)
      (finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
    have h3 : Int.ofNat (Int.natAbs (f ⟨0, Nat.zero_lt_succ n⟩ +
        finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) ≤
        Int.ofNat (Int.natAbs (f ⟨0, Nat.zero_lt_succ n⟩) +
          Int.natAbs (finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) :=
      Int.ofNat_le.mpr h2
    have h4 : Int.ofNat (Int.natAbs (f ⟨0, Nat.zero_lt_succ n⟩) +
          Int.natAbs (finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) =
        Int.ofNat (Int.natAbs (f ⟨0, Nat.zero_lt_succ n⟩)) +
          Int.ofNat (Int.natAbs (finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) := rfl
    omega

/-- A sum of nonnegative terms with one positive term is positive. -/
theorem finSum_pos_of_pos_at (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) (i₀ : Fin n)
    (hi : 0 < f i₀) : 0 < finSum n f := by
  induction n with
  | zero => exact absurd i₀.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [finSum]
    have hrest : 0 ≤ finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      have := finSum_mono n (fun _ => 0) (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => h _)
      rw [finSum_zero] at this
      exact this
    have h0 := h ⟨0, Nat.zero_lt_succ n⟩
    by_cases hz : i₀.val = 0
    · have : f i₀ = f ⟨0, Nat.zero_lt_succ n⟩ := congrArg f (Fin.ext hz)
      omega
    · have hlt : i₀.val - 1 < n := by have := i₀.isLt; omega
      have := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => h _) ⟨i₀.val - 1, hlt⟩
        (by
          have e : (⟨i₀.val - 1 + 1, Nat.succ_lt_succ hlt⟩ : Fin (n + 1)) = i₀ := Fin.ext (by simp; omega)
          simp only [e]; exact hi)
      omega

theorem dotProduct_comm {m : Nat} (u v : Fin m → Int) : dotProduct u v = dotProduct v u :=
  finSum_congr m _ _ (fun i => Int.mul_comm (u i) (v i))

theorem dotProduct_add_right {m : Nat} (u v r : Fin m → Int) :
    dotProduct u (fun i => v i + r i) = dotProduct u v + dotProduct u r := by
  unfold dotProduct
  rw [← finSum_add]
  exact finSum_congr m _ _ (fun i => Int.mul_add (u i) (v i) (r i))

theorem dotProduct_smul_right {m : Nat} (u v : Fin m → Int) (c : Int) :
    dotProduct u (fun i => c * v i) = c * dotProduct u v := by
  unfold dotProduct
  rw [← finSum_mul_left]
  exact finSum_congr m _ _ (fun i => Int.mul_left_comm (u i) c (v i))

theorem dotProduct_zero_right {m : Nat} (u : Fin m → Int) : dotProduct u (fun _ => 0) = 0 := by
  unfold dotProduct
  exact (finSum_congr m _ _ (fun i => Int.mul_zero (u i))).trans (finSum_zero m)

/-- Adjointness: `⟨x, Mᵀ z⟩ = ⟨M x, z⟩`. -/
theorem dotProduct_mulVecT {m n : Nat} (M : Fin m → Fin n → Int) (x : Fin n → Int) (z : Fin m → Int) :
    dotProduct x (mulVecT M z) = dotProduct (mulVec M x) z := by
  unfold dotProduct mulVec mulVecT
  have hl : finSum n (fun j => x j * finSum m (fun i => M i j * z i)) =
      finSum n (fun j => finSum m (fun i => M i j * x j * z i)) := by
    refine finSum_congr n _ _ (fun j => ?_)
    rw [← finSum_mul_left]
    refine finSum_congr m _ _ (fun i => ?_)
    rw [Int.mul_comm (M i j) (x j), Int.mul_assoc, Int.mul_left_comm (x j) (M i j)]
  have hr : finSum m (fun i => finSum n (fun j => M i j * x j) * z i) =
      finSum m (fun i => finSum n (fun j => M i j * x j * z i)) := by
    refine finSum_congr m _ _ (fun i => ?_)
    rw [← finSum_mul_right]
  rw [hl, hr, finSum_comm]

theorem mulVec_zero {m n : Nat} (M : Fin m → Fin n → Int) : mulVec M (fun _ => 0) = fun _ => 0 := by
  funext i
  unfold mulVec
  exact (finSum_congr n _ _ (fun j => Int.mul_zero (M i j))).trans (finSum_zero n)

theorem mulVec_add {m n : Nat} (M : Fin m → Fin n → Int) (x y : Fin n → Int) :
    mulVec M (fun j => x j + y j) = fun i => mulVec M x i + mulVec M y i := by
  funext i
  unfold mulVec
  rw [← finSum_add]
  exact finSum_congr n _ _ (fun j => Int.mul_add (M i j) (x j) (y j))

theorem mulVec_neg {m n : Nat} (M : Fin m → Fin n → Int) (x : Fin n → Int) :
    mulVec M (fun j => -x j) = fun i => -mulVec M x i := by
  funext i
  unfold mulVec
  rw [← finSum_neg]
  exact finSum_congr n _ _ (fun j => Int.mul_neg (M i j) (x j))

theorem mulVec_sub {m n : Nat} (M : Fin m → Fin n → Int) (x y : Fin n → Int) :
    mulVec M (fun j => x j - y j) = fun i => mulVec M x i - mulVec M y i := by
  funext i
  unfold mulVec
  rw [← finSum_sub]
  exact finSum_congr n _ _ (fun j => Int.mul_sub (M i j) (x j) (y j))

/-- `M (N y) = (M N) y`. -/
theorem mulVec_mulVec {m n p : Nat} (M : Fin m → Fin n → Int) (N : Fin n → Fin p → Int) (y : Fin p → Int) :
    mulVec M (mulVec N y) = mulVec (matMul M N) y := by
  funext i
  unfold mulVec matMul
  have hl : finSum n (fun j => M i j * finSum p (fun l => N j l * y l)) =
      finSum n (fun j => finSum p (fun l => M i j * N j l * y l)) := by
    refine finSum_congr n _ _ (fun j => ?_)
    rw [← finSum_mul_left]
    exact finSum_congr p _ _ (fun l => (Int.mul_assoc _ _ _).symm)
  have hr : finSum p (fun l => finSum n (fun j => M i j * N j l) * y l) =
      finSum p (fun l => finSum n (fun j => M i j * N j l * y l)) := by
    refine finSum_congr p _ _ (fun l => ?_)
    rw [← finSum_mul_right]
  rw [hl, hr, finSum_comm]

/-! ## Raw versus quotient Gamma: the vertex-table criterion -/

/-- `Γraw(x) = ‖D x‖_{1,w}`. -/
def rawGamma {m n : Nat} (D : Fin m → Fin n → Int) (w : Fin m → Nat) (x : Fin n → Int) : Int :=
  weightedL1 w (mulVec D x)

/-- `‖D x + A u‖_{1,w}`, the objective of `Γquot(x) = min_u ‖D x + A u‖_{1,w}`. -/
def repairedGamma {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int) (w : Fin m → Nat)
    (x : Fin n → Int) (u : Fin k → Int) : Int :=
  weightedL1 w (fun i => mulVec D x i + mulVec A u i)

/-- The weighted sign vector `w ⊙ s`, with `true` read as `+1` and `false` as `-1`. -/
def sgnW {m : Nat} (w : Fin m → Nat) (s : Fin m → Bool) : Fin m → Int :=
  fun i => if s i then Int.ofNat (w i) else -Int.ofNat (w i)

/-- The sign vector of `y` (`0` gets `+1`); decided entrywise on `Int`. -/
def signOf {m : Nat} (y : Fin m → Int) : Fin m → Bool :=
  fun i => decide (0 ≤ y i)

/-- A vertex extension of `s`: `z` in the weight box, `Aᵀ z = 0` and `Dᵀ z = Dᵀ (w ⊙ s)`. -/
def VertexExtension {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int) (w : Fin m → Nat)
    (s : Fin m → Bool) (z : Fin m → Int) : Prop :=
  (∀ i, Int.natAbs (z i) ≤ w i) ∧ (∀ j, mulVecT A z j = 0) ∧
    (∀ j, mulVecT D z j = mulVecT D (sgnW w s) j)

theorem sgnW_box {m : Nat} (w : Fin m → Nat) (s : Fin m → Bool) (i : Fin m) :
    Int.natAbs (sgnW w s i) ≤ w i := by
  unfold sgnW; split <;> simp

/-- `⟨w ⊙ sign(y), y⟩ = ‖y‖_{1,w}`. -/
theorem dotProduct_sgnW_signOf {m : Nat} (w : Fin m → Nat) (y : Fin m → Int) :
    dotProduct (sgnW w (signOf y)) y = weightedL1 w y := by
  unfold dotProduct weightedL1
  refine finSum_congr m _ _ (fun i => ?_)
  unfold sgnW signOf
  by_cases h : 0 ≤ y i
  · have ha : Int.ofNat (Int.natAbs (y i)) = y i := by rw [Int.ofNat_eq_natCast]; omega
    simp only [h, decide_true, if_true]
    rw [ha]
  · have ha : Int.ofNat (Int.natAbs (y i)) = -y i := by rw [Int.ofNat_eq_natCast]; omega
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [ha, Int.neg_mul, Int.mul_neg]

/-- A dual certificate of `Γquot`: `z` in the weight box with `Aᵀ z = 0` gives
`⟨z, D x⟩ ≤ ‖D x + A u‖_{1,w}` for every `u` (box weak duality, as in DER-115). -/
theorem quotient_dual_bound {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (z : Fin m → Int) (hbox : ∀ i, Int.natAbs (z i) ≤ w i)
    (hann : ∀ j, mulVecT A z j = 0) (x : Fin n → Int) (u : Fin k → Int) :
    dotProduct z (mulVec D x) ≤ repairedGamma D A w x u := by
  have h2 : dotProduct z (mulVec A u) = 0 := by
    rw [dotProduct_comm, ← dotProduct_mulVecT]
    unfold dotProduct
    exact (finSum_congr k _ _ (fun j => by rw [hann j, Int.mul_zero])).trans (finSum_zero k)
  have h3 : dotProduct z (fun i => mulVec D x i + mulVec A u i) ≤ repairedGamma D A w x u :=
    dotProduct_le_weightedL1 w z _ hbox
  rw [dotProduct_add_right, h2] at h3
  omega

/-- Sufficiency of a complete vertex table: if every sign vector has a vertex extension, then
for every `x` and every `u`, `‖D x‖_{1,w} ≤ ‖D x + A u‖_{1,w}`. -/
theorem vertex_table_sufficiency {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (table : (Fin m → Bool) → Fin m → Int)
    (htable : ∀ s, VertexExtension D A w s (table s)) (x : Fin n → Int) (u : Fin k → Int) :
    rawGamma D w x ≤ repairedGamma D A w x u := by
  obtain ⟨hbox, hann, hres⟩ := htable (signOf (mulVec D x))
  have h1 : rawGamma D w x = dotProduct (table (signOf (mulVec D x))) (mulVec D x) := by
    unfold rawGamma
    rw [← dotProduct_sgnW_signOf, dotProduct_comm, ← dotProduct_mulVecT, dotProduct_comm _ (mulVec D x),
      ← dotProduct_mulVecT]
    unfold dotProduct
    exact finSum_congr n _ _ (fun j => by rw [hres j])
  rw [h1]
  exact quotient_dual_bound D A w _ hbox hann x u

/-- With a complete vertex table, `Γraw(x)` is the attained minimum `Γquot(x)` (at `u = 0`). -/
theorem vertex_table_raw_eq_quot {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (table : (Fin m → Bool) → Fin m → Int)
    (htable : ∀ s, VertexExtension D A w s (table s)) (x : Fin n → Int) :
    IsMinValue (repairedGamma D A w x) (rawGamma D w x) := by
  refine ⟨⟨fun _ => 0, ?_⟩, vertex_table_sufficiency D A w table htable x⟩
  unfold repairedGamma rawGamma
  rw [mulVec_zero]
  simp only [Int.add_zero]

/-- A Farkas certificate for the vertex `s` gives an explicit value gap: with `x = -μ`, `u = -λ`,
`‖D x + A u‖_{1,w} < ‖D x‖_{1,w}`. -/
theorem farkas_value_gap {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (s : Fin m → Bool) (upper lower : Fin m → Int) (lam : Fin k → Int)
    (mu : Fin n → Int) (hu : ∀ i, 0 ≤ upper i) (hl : ∀ i, 0 ≤ lower i)
    (hcomb : ∀ i, upper i - lower i + mulVec A lam i + mulVec D mu i = 0)
    (hneg : finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +
      dotProduct mu (mulVecT D (sgnW w s)) < 0) :
    repairedGamma D A w (fun j => -mu j) (fun j => -lam j) < rawGamma D w (fun j => -mu j) := by
  have hres : (fun i => mulVec D (fun j => -mu j) i + mulVec A (fun j => -lam j) i) =
      fun i => upper i - lower i := by
    funext i
    rw [mulVec_neg, mulVec_neg]
    dsimp only
    have := hcomb i
    omega
  have hcap : repairedGamma D A w (fun j => -mu j) (fun j => -lam j) ≤
      finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) := by
    unfold repairedGamma weightedL1
    rw [hres]
    refine finSum_mono m _ _ (fun i => ?_)
    have h1 : Int.ofNat (Int.natAbs (upper i - lower i)) ≤ upper i + lower i := by
      have := hu i; have := hl i; rw [Int.ofNat_eq_natCast]; omega
    exact Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _)
  have hraw : dotProduct (sgnW w s) (mulVec D (fun j => -mu j)) ≤ rawGamma D w (fun j => -mu j) :=
    dotProduct_le_weightedL1 w _ _ (sgnW_box w s)
  have hpair : dotProduct (sgnW w s) (mulVec D (fun j => -mu j)) =
      -dotProduct mu (mulVecT D (sgnW w s)) := by
    rw [dotProduct_comm, ← dotProduct_mulVecT]
    unfold dotProduct
    rw [← finSum_neg]
    exact finSum_congr n _ _ (fun j => Int.neg_mul _ _)
  omega

/-- The two alternatives exclude each other: a vertex with an extension has no Farkas certificate. -/
theorem farkas_excludes_extension {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (s : Fin m → Bool) (z : Fin m → Int) (hz : VertexExtension D A w s z)
    (upper lower : Fin m → Int) (lam : Fin k → Int) (mu : Fin n → Int)
    (hu : ∀ i, 0 ≤ upper i) (hl : ∀ i, 0 ≤ lower i)
    (hcomb : ∀ i, upper i - lower i + mulVec A lam i + mulVec D mu i = 0) :
    0 ≤ finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +
      dotProduct mu (mulVecT D (sgnW w s)) := by
  obtain ⟨hbox, hann, hres⟩ := hz
  have hzero : dotProduct z (fun i => upper i - lower i) + dotProduct z (mulVec A lam) +
      dotProduct z (mulVec D mu) = 0 := by
    unfold dotProduct
    rw [← finSum_add, ← finSum_add]
    refine (finSum_congr m _ _ (fun i => ?_)).trans (finSum_zero m)
    rw [← Int.mul_add, ← Int.mul_add, hcomb i, Int.mul_zero]
  have hA : dotProduct z (mulVec A lam) = 0 := by
    rw [dotProduct_comm, ← dotProduct_mulVecT]
    unfold dotProduct
    exact (finSum_congr k _ _ (fun j => by rw [hann j, Int.mul_zero])).trans (finSum_zero k)
  have hD : dotProduct z (mulVec D mu) = dotProduct mu (mulVecT D (sgnW w s)) := by
    rw [dotProduct_comm, ← dotProduct_mulVecT]
    unfold dotProduct
    exact finSum_congr n _ _ (fun j => by rw [hres j])
  have hup : dotProduct z (fun i => upper i - lower i) ≤
      finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) := by
    unfold dotProduct
    refine finSum_mono m _ _ (fun i => ?_)
    have hb := hbox i
    have hp := hu i
    have hq := hl i
    have hz1 : -Int.ofNat (w i) ≤ z i := by rw [Int.ofNat_eq_natCast]; omega
    have hz2 : z i ≤ Int.ofNat (w i) := by rw [Int.ofNat_eq_natCast]; omega
    have a1 : z i * upper i ≤ Int.ofNat (w i) * upper i := Int.mul_le_mul_of_nonneg_right hz2 hp
    have a2 : -Int.ofNat (w i) * lower i ≤ z i * lower i := Int.mul_le_mul_of_nonneg_right hz1 hq
    rw [Int.neg_mul] at a2
    rw [Int.mul_sub, Int.mul_add]
    omega
  omega

/-- A zero-test gap: `D x + A u = 0` with `(D x)_i ≠ 0` at a positive weight gives
`‖D x + A u‖ = 0 < ‖D x‖`. -/
theorem zero_test_gap {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (x : Fin n → Int) (u : Fin k → Int)
    (hzero : ∀ i, mulVec D x i + mulVec A u i = 0) (i₀ : Fin m) (hne : mulVec D x i₀ ≠ 0)
    (hw : 0 < w i₀) :
    repairedGamma D A w x u = 0 ∧ 0 < rawGamma D w x := by
  constructor
  · unfold repairedGamma weightedL1
    exact (finSum_congr m _ _ (fun i => by dsimp only; rw [hzero i]; rfl)).trans (finSum_zero m)
  · unfold rawGamma weightedL1
    have hpos : ∀ i, 0 ≤ Int.ofNat (w i) * Int.ofNat (Int.natAbs (mulVec D x i)) :=
      fun i => Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hi : 0 < Int.ofNat (w i₀) * Int.ofNat (Int.natAbs (mulVec D x i₀)) := by
      apply Int.mul_pos
      · exact Int.ofNat_lt.mpr hw
      · have : Int.natAbs (mulVec D x i₀) ≠ 0 := by omega
        exact Int.ofNat_lt.mpr (Nat.pos_of_ne_zero this)
    exact finSum_pos_of_pos_at m _ hpos i₀ hi

/-- The zero tests `Γraw = 0` and "`D x` is repaired to `0`" agree for every `x` exactly when
`im D ∩ im A = 0`. -/
theorem zero_tests_agree_iff {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int) :
    (∀ x, (∃ u, ∀ i, mulVec D x i + mulVec A u i = 0) → ∀ i, mulVec D x i = 0) ↔
      (∀ x u, (∀ i, mulVec D x i = mulVec A u i) → ∀ i, mulVec D x i = 0) := by
  constructor
  · intro h x u hxu
    refine h x ⟨fun j => -u j, fun i => ?_⟩
    rw [mulVec_neg]
    dsimp only
    have := hxu i
    omega
  · rintro h x ⟨u, hu⟩
    refine h x (fun j => -u j) (fun i => ?_)
    rw [mulVec_neg]
    dsimp only
    have := hu i
    omega

/-- Raw descent: `D d₀ = 0` gives `Γraw(x + d₀ y) = Γraw(x)`. -/
theorem raw_descent {m n c : Nat} (D : Fin m → Fin n → Int) (d0 : Fin n → Fin c → Int) (w : Fin m → Nat)
    (h : ∀ i l, matMul D d0 i l = 0) (x : Fin n → Int) (y : Fin c → Int) :
    rawGamma D w (fun j => x j + mulVec d0 y j) = rawGamma D w x := by
  unfold rawGamma
  rw [mulVec_add, mulVec_mulVec]
  have : mulVec (matMul D d0) y = fun _ => 0 := by
    funext i
    unfold mulVec
    exact (finSum_congr c _ _ (fun l => by rw [h i l, Int.zero_mul])).trans (finSum_zero c)
  rw [this]
  simp only [Int.add_zero]

/-- Quotient descent: `D d₀ = A G` gives `‖D (x + d₀ y) + A u‖ = ‖D x + A (u + G y)‖`, so the
quotient value of `x + d₀ y` equals that of `x`. -/
theorem quotient_descent {m n k c : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (d0 : Fin n → Fin c → Int) (G : Fin k → Fin c → Int) (w : Fin m → Nat)
    (h : ∀ i l, matMul D d0 i l = matMul A G i l) (x : Fin n → Int) (y : Fin c → Int) (u : Fin k → Int) :
    repairedGamma D A w (fun j => x j + mulVec d0 y j) u =
      repairedGamma D A w x (fun j => u j + mulVec G y j) := by
  unfold repairedGamma
  rw [mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec]
  have : mulVec (matMul D d0) y = mulVec (matMul A G) y := by
    funext i
    unfold mulVec
    exact finSum_congr c _ _ (fun l => by rw [h i l])
  rw [this]
  unfold weightedL1
  refine finSum_congr m _ _ (fun i => ?_)
  dsimp only
  rw [show mulVec D x i + mulVec (matMul A G) y i + mulVec A u i =
    mulVec D x i + (mulVec A u i + mulVec (matMul A G) y i) by omega]

/-! ## Fixtures for the reconciliation criterion -/

/-- `D x = (x, x)`. -/
def colD : Fin 2 → Fin 1 → Int := fun _ _ => 1
/-- Duplicated repair `A u = (u, 0)`. -/
def dupA : Fin 2 → Fin 1 → Int := fun i _ => if i.val = 0 then 1 else 0
/-- Opposite repair `A u = (u, -u)`. -/
def oppA : Fin 2 → Fin 1 → Int := fun i _ => if i.val = 0 then 1 else -1
/-- Unit weights on two rows. -/
def unitW : Fin 2 → Nat := fun _ => 1
/-- Weights `(2, 3)`. -/
def w23 : Fin 2 → Nat := fun i => if i.val = 0 then 2 else 3
/-- A vector of `Int¹`. -/
def vec1 (a : Int) : Fin 1 → Int := fun _ => a
/-- A vector of `Int²`. -/
def vec2 (a b : Int) : Fin 2 → Int := fun i => if i.val = 0 then a else b
/-- A sign vector of length two. -/
def sgn2 (a b : Bool) : Fin 2 → Bool := fun i => if i.val = 0 then a else b

theorem eq_sgn2 (s : Fin 2 → Bool) : s = sgn2 (s ⟨0, by decide⟩) (s ⟨1, by decide⟩) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Duplicated repair, unit weights: `Γraw(1) = 2`. -/
theorem dup_raw : rawGamma colD unitW (vec1 1) = 2 := by decide

/-- Duplicated repair, unit weights: `Γquot(1) = 1`, attained at `u = -1`, certified by the dual
`z = (0, 1)` through `quotient_dual_bound`. -/
theorem dup_quot : IsMinValue (repairedGamma colD dupA unitW (vec1 1)) 1 := by
  refine ⟨⟨vec1 (-1), by decide⟩, fun u => ?_⟩
  have h := quotient_dual_bound colD dupA unitW (vec2 0 1) (by decide) (by decide) (vec1 1) u
  have e : dotProduct (vec2 0 1) (mulVec colD (vec1 1)) = 1 := by decide
  omega

/-- Weights `(2, 3)`: `Γraw(1) = 5` and `Γquot(1) = 3` (dual `z = (0, 3)`). -/
theorem dup_weighted : rawGamma colD w23 (vec1 1) = 5 ∧
    IsMinValue (repairedGamma colD dupA w23 (vec1 1)) 3 := by
  refine ⟨by decide, ⟨vec1 (-1), by decide⟩, fun u => ?_⟩
  have h := quotient_dual_bound colD dupA w23 (vec2 0 3) (by decide) (by decide) (vec1 1) u
  have e : dotProduct (vec2 0 3) (mulVec colD (vec1 1)) = 3 := by decide
  omega

/-- The Farkas certificate of the source for the vertex `(1, 1)` of the duplicated repair
(upper `(0, 1)`, lower `0`, annihilator `1`, restriction `-1`) yields the gap at `x = 1`, `u = -1`:
`‖D x + A u‖ = 1 < 2 = ‖D x‖`. -/
theorem dup_farkas_gap :
    repairedGamma colD dupA unitW (fun j => -(vec1 (-1)) j) (fun j => -(vec1 1) j) <
      rawGamma colD unitW (fun j => -(vec1 (-1)) j) ∧
    repairedGamma colD dupA unitW (vec1 1) (vec1 (-1)) = 1 :=
  ⟨farkas_value_gap colD dupA unitW (sgn2 true true) (vec2 0 1) (vec2 0 0) (vec1 1) (vec1 (-1))
    (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- The duplicated repair has no complete vertex table (from `vertex_table_sufficiency` and the
gap, not by enumeration). -/
theorem dup_no_vertex_table :
    ¬ ∃ table : (Fin 2 → Bool) → Fin 2 → Int, ∀ s, VertexExtension colD dupA unitW s (table s) := by
  rintro ⟨table, h⟩
  have := vertex_table_sufficiency colD dupA unitW table h (vec1 1) (vec1 (-1))
  revert this
  decide

/-- The mixed vertex `(1, -1)` of the duplicated repair extends by `z = 0`, so by
`farkas_excludes_extension` no Farkas certificate for it exists. -/
theorem dup_mixed_vertex_extends : VertexExtension colD dupA unitW (sgn2 true false) (vec2 0 0) := by
  unfold VertexExtension; decide

/-- The vertex table of the opposite repair `A u = (u, -u)`. -/
def oppTable (s : Fin 2 → Bool) : Fin 2 → Int :=
  if s ⟨0, by decide⟩ = s ⟨1, by decide⟩ then
    (if s ⟨0, by decide⟩ then vec2 1 1 else vec2 (-1) (-1))
  else vec2 0 0

/-- The opposite-repair table `(-1,-1) ↦ (-1,-1)`, mixed signs `↦ 0`, `(1,1) ↦ (1,1)` is complete. -/
theorem opp_table_complete : ∀ s, VertexExtension colD oppA unitW s (oppTable s) := by
  intro s
  rw [eq_sgn2 s]
  generalize s ⟨0, by decide⟩ = a
  generalize s ⟨1, by decide⟩ = b
  revert a b
  unfold VertexExtension
  decide

/-- For the opposite repair, `Γraw(x) = Γquot(x)` at every `x`. -/
theorem opp_raw_eq_quot (x : Fin 1 → Int) :
    IsMinValue (repairedGamma colD oppA unitW x) (rawGamma colD unitW x) :=
  vertex_table_raw_eq_quot colD oppA unitW oppTable opp_table_complete x

/-- The box is needed: `z_s = (0, s₁ + s₂)` meets annihilation and restriction for every `s` of the
duplicated repair but leaves the box at `(1, 1)`, and the conclusion of the sufficiency theorem fails. -/
theorem sufficiency_needs_box :
    (∀ s, (∀ j, mulVecT dupA (fun i => if i.val = 0 then 0 else sgnW unitW s ⟨0, by decide⟩ +
        sgnW unitW s ⟨1, by decide⟩) j = 0) ∧
      (∀ j, mulVecT colD (fun i => if i.val = 0 then 0 else sgnW unitW s ⟨0, by decide⟩ +
        sgnW unitW s ⟨1, by decide⟩) j = mulVecT colD (sgnW unitW s) j)) ∧
    ¬ (Int.natAbs (sgnW unitW (sgn2 true true) ⟨0, by decide⟩ + sgnW unitW (sgn2 true true) ⟨1, by decide⟩)
        ≤ unitW ⟨1, by decide⟩) ∧
    ¬ (rawGamma colD unitW (vec1 1) ≤ repairedGamma colD dupA unitW (vec1 1) (vec1 (-1))) := by
  refine ⟨fun s => ?_, by decide, by decide⟩
  rw [eq_sgn2 s]
  generalize s ⟨0, by decide⟩ = a
  generalize s ⟨1, by decide⟩ = b
  revert a b
  decide

/-- Annihilation is needed: `z_s = w ⊙ s` is in the box for every `s` (and meets the restriction by
construction), but does not annihilate `A` for the duplicated repair at `(1, 1)`, and the conclusion
of the sufficiency theorem fails. -/
theorem sufficiency_needs_annihilation :
    (∀ s i, Int.natAbs (sgnW unitW s i) ≤ unitW i) ∧
    ¬ (∀ j, mulVecT dupA (sgnW unitW (sgn2 true true)) j = 0) ∧
    ¬ (rawGamma colD unitW (vec1 1) ≤ repairedGamma colD dupA unitW (vec1 1) (vec1 (-1))) :=
  ⟨fun s => sgnW_box unitW s, by decide, by decide⟩

/-- `D = A = (1)` on `Int¹`. -/
def idD : Fin 1 → Fin 1 → Int := fun _ _ => 1
/-- Unit weight on one row. -/
def oneW : Fin 1 → Nat := fun _ => 1

/-- Zero-test gap for `D = A = (1)`: `D 1 + A (-1) = 0` while `D 1 ≠ 0`. -/
theorem identity_zero_test_gap :
    repairedGamma idD idD oneW (vec1 1) (vec1 (-1)) = 0 ∧ 0 < rawGamma idD oneW (vec1 1) :=
  zero_test_gap idD idD oneW (vec1 1) (vec1 (-1)) (by decide) ⟨0, by decide⟩ (by decide) (by decide)

/-- No raw descent for `D = (1)`, `d₀ = (1)`: `D d₀ ≠ 0` and `Γraw(0 + d₀ 1) = 1 ≠ 0 = Γraw(0)`. -/
theorem identity_no_raw_descent :
    ¬ (∀ i l, matMul idD idD i l = 0) ∧
    rawGamma idD oneW (fun j => vec1 0 j + mulVec idD (vec1 1) j) ≠ rawGamma idD oneW (vec1 0) :=
  ⟨by decide, by decide⟩

/-- Quotient descent for `D = A = (1)`, `d₀ = G = (1)` (`D d₀ = A G`): the quotient objective is
invariant along `d₀`. -/
theorem identity_quotient_descent (x y u : Fin 1 → Int) :
    repairedGamma idD idD oneW (fun j => x j + mulVec idD y j) u =
      repairedGamma idD idD oneW x (fun j => u j + mulVec idD y j) :=
  quotient_descent idD idD idD idD oneW (fun _ _ => rfl) x y u

/-! ## Residual splitting: the distortion sandwich -/

/-- Weighted column sum `Σ_i w_i |L_ij|`. -/
def colSumW {m : Nat} (L : Fin m → Fin m → Int) (w : Fin m → Nat) (j : Fin m) : Int :=
  finSum m (fun i => Int.ofNat (w i) * Int.ofNat (Int.natAbs (L i j)))

theorem ofNat_natAbs_eq_qabs (a : Int) : Int.ofNat (Int.natAbs a) = qabs a := by
  unfold qabs; rw [Int.ofNat_eq_natCast]; split <;> omega

/-- Operator bound: `Σ_i w_i |L_ij| ≤ N w_j` for every column gives `‖L y‖_{1,w} ≤ N ‖y‖_{1,w}`. -/
theorem weightedL1_mulVec_le {m : Nat} (L : Fin m → Fin m → Int) (w : Fin m → Nat) (N : Int)
    (hcol : ∀ j, colSumW L w j ≤ N * Int.ofNat (w j)) (y : Fin m → Int) :
    weightedL1 w (mulVec L y) ≤ N * weightedL1 w y := by
  have s1 : weightedL1 w (mulVec L y) ≤ finSum m (fun i => finSum m (fun j =>
      Int.ofNat (w i) * Int.ofNat (Int.natAbs (L i j)) * Int.ofNat (Int.natAbs (y j)))) := by
    unfold weightedL1 mulVec
    refine finSum_mono m _ _ (fun i => ?_)
    have h := natAbs_finSum_le m (fun j => L i j * y j)
    have e : finSum m (fun j => Int.ofNat (Int.natAbs (L i j * y j))) =
        finSum m (fun j => Int.ofNat (Int.natAbs (L i j)) * Int.ofNat (Int.natAbs (y j))) :=
      finSum_congr m _ _ (fun j => by rw [Int.natAbs_mul]; rfl)
    rw [e] at h
    have h2 := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (w i))
    rw [← finSum_mul_left] at h2
    refine Int.le_trans h2 (Int.le_of_eq ?_)
    exact finSum_congr m _ _ (fun j => (Int.mul_assoc _ _ _).symm)
  have s2 : finSum m (fun i => finSum m (fun j =>
      Int.ofNat (w i) * Int.ofNat (Int.natAbs (L i j)) * Int.ofNat (Int.natAbs (y j)))) =
      finSum m (fun j => colSumW L w j * Int.ofNat (Int.natAbs (y j))) := by
    rw [finSum_comm]
    refine finSum_congr m _ _ (fun j => ?_)
    unfold colSumW
    rw [finSum_mul_right]
  have s3 : finSum m (fun j => colSumW L w j * Int.ofNat (Int.natAbs (y j))) ≤
      finSum m (fun j => N * (Int.ofNat (w j) * Int.ofNat (Int.natAbs (y j)))) := by
    refine finSum_mono m _ _ (fun j => ?_)
    rw [← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (hcol j) (Int.natCast_nonneg _)
  have s4 : finSum m (fun j => N * (Int.ofNat (w j) * Int.ofNat (Int.natAbs (y j)))) =
      N * weightedL1 w y := finSum_mul_left m N _
  omega

/-- The distortion sandwich at common denominator scale `c`. Hypotheses: `c x - L x = d₀ (P x)` for
every `x` (the projection `C = c I - L` has image inside `im d₀`), `L d₀ = 0`, and the column bound
`Σ_i w_i |L_ij| ≤ N w_j` (so `‖L / c‖_{1,w} ≤ N / c`). Then every lower bound of
`a ↦ ‖c x - d₀ a‖_{1,w}` (that is, of `c Φ₁(x)`) is at most `‖L x‖_{1,w}`, and
`‖L x‖_{1,w} ≤ N ‖x - d₀ a‖_{1,w}` for every `a`. -/
theorem residual_sandwich {m k : Nat} (d0 : Fin m → Fin k → Int) (L : Fin m → Fin m → Int)
    (P : Fin k → Fin m → Int) (w : Fin m → Nat) (c N : Int)
    (hsplit : ∀ x i, c * x i - mulVec L x i = mulVec d0 (mulVec P x) i)
    (hkill : ∀ i l, matMul L d0 i l = 0)
    (hcol : ∀ j, colSumW L w j ≤ N * Int.ofNat (w j)) (x : Fin m → Int) :
    (∀ φ, (∀ a, φ ≤ weightedL1 w (fun i => c * x i - mulVec d0 a i)) → φ ≤ weightedL1 w (mulVec L x)) ∧
    (∀ a, weightedL1 w (mulVec L x) ≤ N * weightedL1 w (fun i => x i - mulVec d0 a i)) := by
  constructor
  · intro φ hφ
    have h := hφ (mulVec P x)
    have e : (fun i => c * x i - mulVec d0 (mulVec P x) i) = mulVec L x := by
      funext i; have := hsplit x i; omega
    rw [e] at h
    exact h
  · intro a
    have e : mulVec L (fun i => x i - mulVec d0 a i) = mulVec L x := by
      rw [mulVec_sub, mulVec_mulVec]
      funext i
      have : mulVec (matMul L d0) a i = 0 := by
        unfold mulVec
        exact (finSum_congr k _ _ (fun l => by rw [hkill i l, Int.zero_mul])).trans (finSum_zero k)
      omega
    rw [← e]
    exact weightedL1_mulVec_le L w N hcol _

/-- `C = (1)` on `Int¹`. -/
def oneC : Fin 1 → Fin 1 → Int := fun _ _ => 1
/-- The zero matrix on `Int¹`, used as `L` and as `d₀`. -/
def zeroM : Fin 1 → Fin 1 → Int := fun _ _ => 0

/-- The image condition is needed: on `Int¹` with `d₀ = 0`, `C = 1`, `L = 0`, the identities
`C + L = I`, `C C = C` and `L d₀ = 0` hold, yet `Φ₁(1) = 1 > 0 = ‖L 1‖`. So `C + L = I`,
`C C = C`, `L d₀ = 0` alone do not give the left inequality. -/
theorem sandwich_needs_image :
    (∀ i j, oneC i j + zeroM i j = if i = j then 1 else 0) ∧
    (∀ i j, matMul oneC oneC i j = oneC i j) ∧
    (∀ i l, matMul zeroM zeroM i l = 0) ∧
    (∀ a : Fin 1 → Int, weightedL1 oneW (fun i => vec1 1 i - mulVec zeroM a i) = 1) ∧
    weightedL1 oneW (mulVec zeroM (vec1 1)) = 0 := by
  refine ⟨by decide, by decide, by decide, fun a => ?_, by decide⟩
  have : mulVec zeroM a = fun _ => 0 := by
    funext i; unfold mulVec zeroM
    exact (finSum_congr 1 _ _ (fun l => Int.zero_mul _)).trans (finSum_zero 1)
  rw [this]
  decide

/-! ## The diagonal line in `Q²`: the `H` family at scale `c`, `H = p / c` -/

/-- `c L_H = [[p, -p], [p - c, c - p]]` for `B = (1,1)ᵀ`, `N = e₂`, `S⁻¹ = [[1,0],[-1,1]]`. -/
def line2L (p c : Int) : Fin 2 → Fin 2 → Int := fun i j =>
  if i.val = 0 then (if j.val = 0 then p else -p) else (if j.val = 0 then p - c else c - p)

/-- `c C_H = [[c - p, p], [c - p, p]]`. -/
def line2C (p c : Int) : Fin 2 → Fin 2 → Int := fun _ j => if j.val = 0 then c - p else p

/-- `d₀ = B = (1, 1)ᵀ`. -/
def diagD0 : Fin 2 → Fin 1 → Int := fun _ _ => 1

/-- `P = (c - p, p)`, so that `c C_H = d₀ P`. -/
def line2P (p c : Int) : Fin 1 → Fin 2 → Int := fun _ j => if j.val = 0 then c - p else p

theorem line2_entry_aux (p c : Int) : (c - p) * (c - p) + p * (c - p) = c * (c - p) ∧
    (c - p) * p + p * p = c * p := by
  constructor
  · rw [← Int.add_mul]; congr 1; omega
  · rw [← Int.add_mul]; congr 1; omega

/-- The splitting identities of the `H` family at scale `c`: `C + L = c I`, `C C = c C`, `L d₀ = 0`
and `C = d₀ P`. -/
theorem line2_identities (p c : Int) :
    (∀ i j : Fin 2, line2C p c i j + line2L p c i j = if i = j then c else 0) ∧
    (∀ i j : Fin 2, matMul (line2C p c) (line2C p c) i j = c * line2C p c i j) ∧
    (∀ i l, matMul (line2L p c) diagD0 i l = 0) ∧
    (∀ i j, line2C p c i j = matMul diagD0 (line2P p c) i j) := by
  have ⟨a1, a2⟩ := line2_entry_aux p c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [line2C, line2L] <;> omega
    | ⟨0, _⟩, ⟨1, _⟩ => simp [line2C, line2L] <;> omega
    | ⟨1, _⟩, ⟨0, _⟩ => simp [line2C, line2L] <;> omega
    | ⟨1, _⟩, ⟨1, _⟩ => simp [line2C, line2L] <;> omega
  · intro i j
    match j with
    | ⟨0, _⟩ => simp [matMul, finSum, line2C]; omega
    | ⟨1, _⟩ => simp [matMul, finSum, line2C]; omega
  · intro i l
    match i with
    | ⟨0, _⟩ => simp [matMul, finSum, line2L, diagD0] <;> omega
    | ⟨1, _⟩ => simp [matMul, finSum, line2L, diagD0] <;> omega
  · intro i j
    match j with
    | ⟨0, _⟩ => simp [matMul, finSum, line2C, line2P, diagD0]
    | ⟨1, _⟩ => simp [matMul, finSum, line2C, line2P, diagD0]

/-- `c x - L x = d₀ (P x)` for the `H` family. -/
theorem line2_split (p c : Int) (x : Fin 2 → Int) (i : Fin 2) :
    c * x i - mulVec (line2L p c) x i = mulVec diagD0 (mulVec (line2P p c) x) i := by
  match i with
  | ⟨0, _⟩ =>
    simp only [mulVec, finSum, line2L, line2P, diagD0]
    simp [Int.sub_mul, Int.neg_mul]
    omega
  | ⟨1, _⟩ =>
    simp only [mulVec, finSum, line2L, line2P, diagD0]
    simp [Int.sub_mul]
    omega

/-- Both columns of `c L_H` have `ℓ¹` mass `|p| + |p - c|`, that is `‖L_H‖ = |H| + |H - 1|`. -/
theorem line2_colSum (p c : Int) (j : Fin 2) :
    colSumW (line2L p c) unitW j = qabs p + qabs (p - c) := by
  have q1 : qabs (-p) = qabs p := by unfold qabs; split <;> split <;> omega
  have q2 : qabs (c - p) = qabs (p - c) := by unfold qabs; split <;> split <;> omega
  match j with
  | ⟨0, _⟩ =>
    simp only [colSumW, finSum, line2L, unitW, ofNat_natAbs_eq_qabs]
    simp
  | ⟨1, _⟩ =>
    simp only [colSumW, finSum, line2L, unitW, ofNat_natAbs_eq_qabs]
    simp [q1, q2]

/-- `c ≤ |p| + |p - c|` with equality exactly when `0 ≤ p ≤ c`; at scale `c > 0` this is `‖L_H‖ ≥ 1`
for every `H`, with equality exactly when `0 ≤ H ≤ 1`. -/
theorem line2_contractive_iff (p c : Int) :
    c ≤ qabs p + qabs (p - c) ∧ (qabs p + qabs (p - c) = c ↔ 0 ≤ p ∧ p ≤ c) := by
  have q1 := le_qabs p
  have q2 := neg_le_qabs p
  have q3 := le_qabs (p - c)
  have q4 := neg_le_qabs (p - c)
  refine ⟨by omega, ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩⟩
  · omega
  · omega
  · have e1 : qabs p = p := by unfold qabs; split <;> omega
    have e2 : qabs (p - c) = c - p := by unfold qabs; split <;> omega
    omega

/-- `H = 1/2` (scale `2`): the sandwich `2 Φ₁(x) ≤ ‖2 L x‖ ≤ 2 ‖x - d₀ a‖`, so the distortion is `1`. -/
theorem line2_half_sandwich (x : Fin 2 → Int) :
    (∀ φ, (∀ a, φ ≤ weightedL1 unitW (fun i => 2 * x i - mulVec diagD0 a i)) →
      φ ≤ weightedL1 unitW (mulVec (line2L 1 2) x)) ∧
    (∀ a, weightedL1 unitW (mulVec (line2L 1 2) x) ≤ 2 * weightedL1 unitW (fun i => x i - mulVec diagD0 a i)) :=
  residual_sandwich diagD0 (line2L 1 2) (line2P 1 2) unitW 2 2 (line2_split 1 2)
    (line2_identities 1 2).2.2.1 (fun j => by rw [line2_colSum]; simp only [unitW]; decide) x

/-- `H = 2` (scale `1`): a splitting with distortion `3`; the bound is attained at `x = e₁`, where
`Φ₁(e₁) = 1` and `L e₁ = (2, 1)`. -/
theorem line2_two_distortion_three :
    (∀ x : Fin 2 → Int, ∀ a,
      weightedL1 unitW (mulVec (line2L 2 1) x) ≤ 3 * weightedL1 unitW (fun i => x i - mulVec diagD0 a i)) ∧
    weightedL1 unitW (mulVec (line2L 2 1) (vec2 1 0)) = 3 ∧
    IsMinValue (fun a : Fin 1 → Int => weightedL1 unitW (fun i => vec2 1 0 i - mulVec diagD0 a i)) 1 := by
  refine ⟨fun x a => (residual_sandwich diagD0 (line2L 2 1) (line2P 2 1) unitW 1 3 (line2_split 2 1)
    (line2_identities 2 1).2.2.1 (fun j => by rw [line2_colSum]; simp only [unitW]; decide) x).2 a, by decide,
    ⟨vec1 0, by decide⟩, fun a => ?_⟩
  simp only [weightedL1, finSum, mulVec, diagD0, vec2, unitW]
  simp only [ofNat_natAbs_eq_qabs]
  simp
  have h1 := le_qabs (1 - a 0)
  have h2 := neg_le_qabs (-a 0)
  omega

/-- The weighted operator norm `max_j Σ_i w_i |M_ij| / w_j` of `M = [[1,0],[2,1]]` with weights
`(1, 3)` is `7`: column `0` gives `7`, column `1` gives `1`. -/
theorem weighted_norm_seven :
    (∀ j, colSumW (fun i j => if i.val = 0 then (if j.val = 0 then 1 else 0) else (if j.val = 0 then 2 else 1))
      (fun i => if i.val = 0 then 1 else 3) j ≤ 7 * Int.ofNat ((fun (i : Fin 2) => if i.val = 0 then 1 else 3) j)) ∧
    colSumW (fun i j => if i.val = 0 then (if j.val = 0 then 1 else 0) else (if j.val = 0 then 2 else 1))
      (fun (i : Fin 2) => if i.val = 0 then 1 else 3) ⟨0, by decide⟩ = 7 := by
  decide

/-- Transport: the coordinate swap `T` carries `H = 0` to `H = 1` (`T C₀ = C₁ T`), and does not fix
`C₀` (`T C₀ ≠ C₀ T`). -/
theorem line2_transport :
    (∀ i j, matMul (fun i j : Fin 2 => if i = j then 0 else 1) (line2C 0 1) i j =
      matMul (line2C 1 1) (fun i j : Fin 2 => if i = j then 0 else 1) i j) ∧
    ¬ (∀ i j, matMul (fun i j : Fin 2 => if i = j then 0 else 1) (line2C 0 1) i j =
      matMul (line2C 0 1) (fun i j : Fin 2 => if i = j then 0 else 1) i j) := by
  decide

/-! ## No contractive complement of `span(1,1,1)`: the 13-row relaxation -/

/-- The 13-row system at scale `s` with bound `T` (`τ = T / s`) on unknowns `a_j` (the projection
`C = e aᵀ / s`) and `t_ij ≥ |L_ij|`: `s - a_j ≤ t_jj`, `a_j ≤ t_ij` for `i ≠ j`,
`Σ_i t_ij ≤ T`, `s ≤ Σ_j a_j`. Summing all 13 rows with multiplier `1` gives `4 s ≤ 3 T`. -/
theorem four_thirds_relaxation (s T : Int) (a : Fin 3 → Int) (t : Fin 3 → Fin 3 → Int)
    (hdiag : ∀ j, s - a j ≤ t j j) (hoff : ∀ i j, i ≠ j → a j ≤ t i j)
    (hcol : ∀ j, t 0 j + t 1 j + t 2 j ≤ T) (himg : s ≤ a 0 + a 1 + a 2) : 4 * s ≤ 3 * T := by
  have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2
  have o01 := hoff 0 1 (by decide); have o02 := hoff 0 2 (by decide)
  have o10 := hoff 1 0 (by decide); have o12 := hoff 1 2 (by decide)
  have o20 := hoff 2 0 (by decide); have o21 := hoff 2 1 (by decide)
  have c0 := hcol 0; have c1 := hcol 1; have c2 := hcol 2
  omega

/-- `τ = 1` is infeasible: no projection onto `span(1,1,1)` has a contractive residual. -/
theorem no_contractive_complement_line3 (s : Int) (hs : 0 < s) :
    ¬ ∃ (a : Fin 3 → Int) (t : Fin 3 → Fin 3 → Int), (∀ j, s - a j ≤ t j j) ∧
      (∀ i j, i ≠ j → a j ≤ t i j) ∧ (∀ j, t 0 j + t 1 j + t 2 j ≤ s) ∧ s ≤ a 0 + a 1 + a 2 := by
  rintro ⟨a, t, h1, h2, h3, h4⟩
  have := four_thirds_relaxation s s a t h1 h2 h3 h4
  omega

/-- The floor at every scale: for `a₀ + a₁ + a₂ = s`, if every column mass `|s - a_j| + 2|a_j|` of
`s (I - e aᵀ / s)` is at most `T`, then `4 s ≤ 3 T` (`‖L‖ ≥ 4/3`). At `s = 3` this is
`ComponentRepair.some_column_ge_four_thirds`. -/
theorem four_thirds_floor (s T : Int) (a : Fin 3 → Int) (hsum : a 0 + a 1 + a 2 = s)
    (hcol : ∀ j, qabs (s - a j) + 2 * qabs (a j) ≤ T) : 4 * s ≤ 3 * T := by
  refine four_thirds_relaxation s T a (fun i j => if i = j then qabs (s - a j) else qabs (a j))
    (fun j => by simp only [if_true]; exact le_qabs _)
    (fun i j h => by simp only [h, if_false]; exact le_qabs _) (fun j => ?_) (by omega)
  match j with
  | ⟨0, _⟩ => have := hcol 0; have q := qabs_nonneg (a 0); simp; omega
  | ⟨1, _⟩ => have := hcol 1; have q := qabs_nonneg (a 1); simp; omega
  | ⟨2, _⟩ => have := hcol 2; have q := qabs_nonneg (a 2); simp; omega

/-- The floor is attained: at `s = 3`, `a = (1, 1, 1)` every column mass is `4` (`4/3` unscaled). -/
theorem four_thirds_attained : (∀ j : Fin 3, qabs (3 - (fun _ => (1 : Int)) j) + 2 * qabs ((fun _ => (1 : Int)) j) = 4) ∧
    colNorm 1 = 4 := by
  decide

/-- Row `Σ_e c_e x_{k_e} ≤ rhs` on 12 unknowns (`a₀..a₂`, then `t_ij` at `3 + 3 i + j`). -/
def lpRow (entries : List (Nat × Int)) (rhs : Int) : List Int × Int :=
  ((List.range 12).map (fun l => (entries.filter (fun e => e.1 = l)).foldl (fun acc e => acc + e.2) 0), rhs)

/-- Index of `t_ij`. -/
def tIdx (i j : Nat) : Nat := 3 + 3 * i + j

/-- The 13 rows at `s = 1`, `τ = 1`, in the order of the source. -/
def farkasRows : List (List Int × Int) :=
  (List.range 3).flatMap (fun j =>
    [lpRow [(j, -1), (tIdx j j, -1)] (-1)] ++
    ((List.range 3).filter (fun i => i ≠ j)).map (fun i => lpRow [(j, 1), (tIdx i j, -1)] 0) ++
    [lpRow ((List.range 3).map (fun i => (tIdx i j, 1))) 1]) ++
  [lpRow [(0, -1), (1, -1), (2, -1)] (-1)]

/-- The combination `Σ_r y_r (row_r, rhs_r)`. -/
def combine (y : List Int) (rows : List (List Int × Int)) : List Int × Int :=
  (List.zip y rows).foldl
    (fun acc yr => (List.zipWith (fun p q => p + yr.1 * q) acc.1 yr.2.1, acc.2 + yr.1 * yr.2.2))
    (List.replicate 12 0, 0)

/-- The 13-row certificate replays: all multipliers `1`, the coefficient combination is `0` and the
right-hand side is `-1 < 0`. -/
theorem farkas13_replays : farkasRows.length = 13 ∧
    combine (List.replicate 13 1) farkasRows = (List.replicate 12 0, -1) := by
  decide

/-- A tampered certificate (image-row multiplier `0`) does not replay. -/
theorem farkas13_tampered : (combine (List.replicate 12 1 ++ [0]) farkasRows).1 ≠ List.replicate 12 0 := by
  decide

/-! ## The closure premium fixture: filled triangle with an expensive pendant cycle -/

/-- A vector of `Int⁵`. -/
def vec5 (a b c d e : Int) : Fin 5 → Int := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else if i.val = 3 then d else e

/-- Edge weights: `01, 12, 20` weight `1`; `03, 31` weight `5`. -/
def pW : Fin 5 → Nat := fun i => if i.val < 3 then 1 else 5

/-- `ω = (-1, 0, 0, 1, 1)` on edges `(01, 12, 20, 03, 31)`. -/
def pOmega : Fin 5 → Int := vec5 (-1) 0 0 1 1

/-- `[d₀ | ∂₂] γ`: `γ₀..γ₃` are vertex potentials (`(d₀ α)_e = α_head - α_tail`), `γ₄` is the
coefficient of the face `012`, whose boundary is `(1, 1, 1, 0, 0)`. -/
def pM (γ : Fin 5 → Int) : Fin 5 → Int :=
  vec5 (γ 1 - γ 0 + γ 4) (γ 2 - γ 1 + γ 4) (γ 0 - γ 2 + γ 4) (γ 3 - γ 0) (γ 1 - γ 3)

/-- The residual `c ω - [d₀ | ∂₂] γ` at scale `c`. -/
def pRes (c : Int) (γ : Fin 5 → Int) : Fin 5 → Int := fun i => c * pOmega i - pM γ i

/-- `d₁` of the face `012` on a 1-cochain. -/
def pCurl (r : Fin 5 → Int) : Int := r 0 + r 1 + r 2

/-- The span problem at scale `c` as a `DiscreteLinearSystem` with doubled weights. -/
def premiumSystem (c : Int) : DiscreteLinearSystem 5 5 where
  applyM := pM
  curvatureK := fun i => c * pOmega i
  weights := fun i => 2 * pW i

theorem weightedL1_double (r : Fin 5 → Int) :
    weightedL1 (fun i => 2 * pW i) r = 2 * weightedL1 pW r := by
  unfold weightedL1
  rw [← finSum_mul_left]
  exact finSum_congr 5 _ _ (fun i => by
    show Int.ofNat (2 * pW i) * _ = 2 * (Int.ofNat (pW i) * _)
    rw [← Int.mul_assoc]; rfl)

/-- `v* ≥ 4`: at every scale `c` and every gauge `γ`, `4 c ≤ ‖c ω - [d₀|∂₂] γ‖_{1,w}`, from
`weak_duality_of_box_cocycle` with the witness `Y = (-2, 1, 1, 3, 3)` against doubled weights. -/
theorem premium_span_lower (c : Int) (γ : Fin 5 → Int) : 4 * c ≤ weightedL1 pW (pRes c γ) := by
  have h := weak_duality_of_box_cocycle (premiumSystem c) (vec5 (-2) 1 1 3 3)
    (by simp only [premiumSystem]; decide)
    (fun g => by simp [premiumSystem, dotProduct, finSum, pM, vec5]; omega) γ
  have hd : (premiumSystem c).dualObjective (vec5 (-2) 1 1 3 3) = 8 * c := by
    unfold DiscreteLinearSystem.dualObjective
    rw [show (premiumSystem c).curvatureK = fun i => c * pOmega i from rfl, dotProduct_smul_right]
    rw [show dotProduct (vec5 (-2) 1 1 3 3) pOmega = 8 by decide, Int.mul_comm]
  have hp : (premiumSystem c).primalObjective γ = 2 * weightedL1 pW (pRes c γ) := by
    unfold DiscreteLinearSystem.primalObjective
    rw [show (premiumSystem c).weights = fun i => 2 * pW i from rfl, weightedL1_double]
    rfl
  omega

/-- `v_closed ≥ 16/3`: every gauge whose residual is closed (`d₁ r = 0`) has
`16 c ≤ 3 ‖r‖_{1,w}`; witness `Y = (-1, 1, 1, 2, 2)`, with `3 Y - ∂₂ = (-4, 2, 2, 6, 6)` annihilating
`[d₀ | ∂₂]`. Closedness forces `3 γ₄ = -c`. -/
theorem premium_closed_lower (c : Int) (γ : Fin 5 → Int) (h : pCurl (pRes c γ) = 0) :
    16 * c ≤ 3 * weightedL1 pW (pRes c γ) := by
  have hb := dotProduct_le_weightedL1 pW (vec5 (-1) 1 1 2 2) (pRes c γ) (by decide)
  have e : 3 * dotProduct (vec5 (-1) 1 1 2 2) (pRes c γ) = 16 * c := by
    simp [pCurl, pRes, pOmega, pM, vec5] at h
    simp [dotProduct, finSum, pRes, pOmega, pM, vec5]
    omega
  omega

/-- The closure premium at scale `3`: the unrestricted minimum is `12` (`v* = 4`), the closed minimum
is `16` (`v_closed = 16/3`), so the premium is `4` (`4/3` unscaled) and positive. -/
theorem closure_premium :
    IsMinValue (fun γ => weightedL1 pW (pRes 3 γ)) 12 ∧
    IsMinValue (fun γ : {γ : Fin 5 → Int // pCurl (pRes 3 γ) = 0} => weightedL1 pW (pRes 3 γ.1)) 16 ∧
    (12 : Int) < 16 := by
  refine ⟨⟨⟨vec5 0 6 3 3 3, by decide⟩, fun γ => ?_⟩, ⟨⟨⟨vec5 0 6 3 3 (-1), by decide⟩, by decide⟩,
    fun γ => ?_⟩, by decide⟩
  · have := premium_span_lower 3 γ; dsimp only; omega
  · have := premium_closed_lower 3 γ.1 γ.2; dsimp only; omega

/-- At scale `1` the unrestricted optimum `4` is attained (`α = (0, 2, 1, 1)`, face coefficient `1`,
residual `(-4, 0, 0, 0, 0)`), and that residual is not closed. -/
theorem premium_span_attained_unscaled :
    weightedL1 pW (pRes 1 (vec5 0 2 1 1 1)) = 4 ∧ pCurl (pRes 1 (vec5 0 2 1 1 1)) ≠ 0 := by
  decide

/-! ## Repair policy: strict decrease of `Φ₁` without termination -/

/-- On `Nat` a strictly decreasing sequence cannot be infinite. -/
theorem nat_strict_decrease_impossible (f : Nat → Nat) : ¬ ∀ n, f (n + 1) < f n := by
  intro h
  have key : ∀ n, f n + n ≤ f 0 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := h n; omega
  have := key (f 0 + 1)
  omega

theorem lt_two_pow_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- A run of rational values `num n / den n ≥ 0` whose value strictly decreases at every step. -/
def StrictRun (num den : Nat → Nat) : Prop :=
  (∀ n, 0 < den n) ∧ ∀ n, num (n + 1) * den n < num n * den (n + 1)

/-- The one-cell window (`C⁰ = 0`, `d₁ = id`, `J = |·|`): `Φ₁(h) = |h|`, and the run `h_n = 2^-n`
is accepted by the strict-decrease gate at every step. -/
theorem one_cell_run_strict : StrictRun (fun _ => 1) (fun n => 2 ^ n) := by
  refine ⟨fun n => Nat.two_pow_pos n, fun n => ?_⟩
  show 1 * 2 ^ n < 1 * 2 ^ (n + 1)
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos n
  omega

/-- No uniform positive decrement: no `ε = p / q > 0` bounds every drop `2^-n - 2^-(n+1) = 2^-(n+1)`
from below. -/
theorem one_cell_no_uniform_decrement :
    ¬ ∃ p q : Nat, 0 < p ∧ ∀ n, p * 2 ^ (n + 1) ≤ q := by
  rintro ⟨p, q, hp, h⟩
  have h1 := h q
  have h2 := lt_two_pow_self (q + 1)
  have h3 : 2 ^ (q + 1) ≤ p * 2 ^ (q + 1) := Nat.le_mul_of_pos_left _ hp
  omega

/-- A vector of `Int³` (edges `01, 12, 02` of the filled triangle). -/
def vec3 (a b c : Int) : Fin 3 → Int := fun i => if i.val = 0 then a else if i.val = 1 then b else c

/-- `d₀ f = (f₁ - f₀, f₂ - f₁, f₂ - f₀)`. -/
def triD0 (f : Fin 3 → Int) : Fin 3 → Int := vec3 (f 1 - f 0) (f 2 - f 1) (f 2 - f 0)

/-- `d₁ x = x₀₁ + x₁₂ - x₀₂`. -/
def triCurl (x : Fin 3 → Int) : Int := x 0 + x 1 - x 2

/-- Unit-weight `ℓ¹` norm on `Int³`. -/
def triL1 (x : Fin 3 → Int) : Int := qabs (x 0) + qabs (x 1) + qabs (x 2)

theorem qabs_curl_le (a b c : Int) : qabs (a + b - c) ≤ qabs a + qabs b + qabs c := by
  unfold qabs; split <;> split <;> split <;> split <;> omega

/-- On the filled triangle with gauge repairs only, `Φ₁(x) = min_f ‖x - d₀ f‖₁ = |d₁ x|`. -/
theorem tri_phi (x : Fin 3 → Int) :
    IsMinValue (fun f => triL1 (fun i => x i - triD0 f i)) (qabs (triCurl x)) := by
  refine ⟨⟨vec3 0 (x 0) (x 0 + x 1), ?_⟩, fun f => ?_⟩
  · simp [triL1, triD0, triCurl, vec3]
    have e : x 2 - (x 0 + x 1) = -(x 0 + x 1 - x 2) := by omega
    rw [e]
    unfold qabs; split <;> split <;> omega
  · have h := qabs_curl_le (x 0 - triD0 f 0) (x 1 - triD0 f 1) (x 2 - triD0 f 2)
    have e : x 0 - triD0 f 0 + (x 1 - triD0 f 1) - (x 2 - triD0 f 2) = triCurl x := by
      simp [triD0, triCurl, vec3]; omega
    rw [e] at h
    exact h

/-- The triangle run at scale `2^N`: the cochain `2^k (1, 1, 0)` (`δ_n` with `k = N - n`) has
`Φ₁ = 2^(k+1)`. -/
theorem tri_run_value (k : Nat) :
    qabs (triCurl (vec3 ((2 ^ k : Nat) : Int) ((2 ^ k : Nat) : Int) 0)) = ((2 ^ (k + 1) : Nat) : Int) := by
  have hp := Nat.two_pow_pos k
  have e : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
    rw [Nat.pow_succ]; omega
  show qabs (((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) - 0) = _
  unfold qabs
  split <;> omega

/-- The triangle run `δ_n = 2^-n (1, 1, 0)` has `Φ₁(δ_n) = 2 / 2^n` and is accepted at every step. -/
theorem tri_run_strict : StrictRun (fun _ => 2) (fun n => 2 ^ n) := by
  refine ⟨fun n => Nat.two_pow_pos n, fun n => ?_⟩
  show 2 * 2 ^ n < 2 * 2 ^ (n + 1)
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos n
  omega

/-- A coboundary edit is refused by the strict-decrease gate: `(1,1,0) + d₀(0,0,5) = (1,6,5)` keeps
`Φ₁ = |d₁| = 2` while the raw `ℓ¹` mass changes from `2` to `12`. -/
theorem tri_coboundary_edit_refused :
    (∀ i, vec3 1 6 5 i = vec3 1 1 0 i + triD0 (vec3 0 0 5) i) ∧
    qabs (triCurl (vec3 1 6 5)) = 2 ∧ qabs (triCurl (vec3 1 1 0)) = 2 ∧
    triL1 (vec3 1 1 0) = 2 ∧ triL1 (vec3 1 6 5) = 12 ∧
    ¬ (qabs (triCurl (vec3 1 6 5)) < qabs (triCurl (vec3 1 1 0))) := by
  decide

/-- The `n`-th iterate of the triangle run at scale `2^N`: `2^(N-n) (1, 1, 0)`, that is
`δ_n = 2^-n (1, 1, 0)` times `2^N`. -/
def triIter (N n : Nat) : Fin 3 → Int := vec3 ((2 ^ (N - n) : Nat) : Int) ((2 ^ (N - n) : Nat) : Int) 0

/-- Strict decrease of `Φ₁` does not terminate. The run `δ_n = 2^-n (1, 1, 0)` on the filled
triangle is accepted by the strict-decrease gate at every step (`StrictRun` with value `2 / 2^n`);
at scale `2^N` and `n ≤ N`, `Φ₁(δ_n)` is the attained minimum `v` with `v · 2^n = 2 · 2^N` (so
`Φ₁(δ_n) = 2 / 2^n`, the run value) and `v > 0`, so no iterate reaches `Φ₁ = 0`; and the values fall
below every `ε = p / q > 0` (`2 q < p 2^n` for some `n`). -/
theorem strict_decrease_does_not_terminate :
    StrictRun (fun _ => 2) (fun n => 2 ^ n) ∧
    (∀ N n, n ≤ N → ∃ v : Int,
      IsMinValue (fun f => triL1 (fun i => triIter N n i - triD0 f i)) v ∧
      v * ((2 ^ n : Nat) : Int) = 2 * ((2 ^ N : Nat) : Int) ∧ 0 < v) ∧
    (∀ p q : Nat, 0 < p → ∃ n, 2 * q < p * 2 ^ n) := by
  refine ⟨tri_run_strict, fun N n hn => ?_, fun p q hp => ⟨2 * q + 1, ?_⟩⟩
  · refine ⟨((2 ^ (N - n + 1) : Nat) : Int), ?_, ?_, ?_⟩
    · have h := tri_phi (triIter N n)
      rw [show triIter N n = vec3 ((2 ^ (N - n) : Nat) : Int) ((2 ^ (N - n) : Nat) : Int) 0 from rfl,
        tri_run_value] at h
      exact h
    · have e : 2 ^ (N - n + 1) * 2 ^ n = 2 * 2 ^ N := by
        rw [← Nat.pow_add, show N - n + 1 + n = N + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [← Int.natCast_mul, e, Int.natCast_mul]
      rfl
    · have := Nat.two_pow_pos (N - n + 1)
      omega
  · have h1 := lt_two_pow_self (2 * q + 1)
    have h2 : 2 ^ (2 * q + 1) ≤ p * 2 ^ (2 * q + 1) := Nat.le_mul_of_pos_left _ hp
    omega

end WitnessedDifference.GammaReconciliation
