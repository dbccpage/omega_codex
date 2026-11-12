import WitnessedDifference.ForwardDifferenceCertificates
import WitnessedDifference.CycleL1Minimum

/-!
# Trace norm and qubit channel geometry: rational Bloch decay, the commuting dual ball and
the repair-space gap

Sources (read-only, pinned revisions; statements reconstructed, no proof copied):
- TFQM at `127b1519ded2786543d727ecb666dcdf079c1795`: `lean4/QcEntropySink.lean`
  (`sqDist_runB`, `sqDist_runB_le`, `rot_dot`, `blochMat_sq`, `decay_le_inv`, `decay_below`,
  over Mathlib reals and complex matrices), the notes
  `dag/derivations/29_computation/tfq_1322_qcv_noisy_history_trace_distance_decay.md` and
  `tfq_1323_qcv_qubit_bloch_decay_exact.md`, and the exact replays
  `code/rust/src/qm/campaigns/qc_self_obstruction.rs` and
  `code/python/src/qm/qc_self_obstruction.py`.
- PFP at `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_quantum_physics/src/trace_norm_certificate.rs` (`sum_zero_dual_pair`,
  the north-west-corner plan and its `verify`) and
  `code/rust/core_quantum_physics/src/trace_distance_quotient.rs` with the test
  `code/rust/tests/core_quantum_physics/channels/cptp_trace_norm_geometry.rs`
  (`trace_zero_repairs_need_uncentred_witnesses_on_two_cycles_of_qutrit_defects`).

Layer: formal distinction and structural obstruction over rational data. It is not a
statement about any device, noise model or physical system, and the complex trace norm is
not defined here.

Content.
1. Rational Bloch decay (the rational half of OWE-61). Bloch vectors are `Fin 3 → Q` over the
   constructive rationals `Q` of FiniteHermitianization. `IsRot R` is the hypothesis
   `RᵀR = I`, entry by entry (orthogonal, reflections included). `rot_dot`: an orthogonal `R`
   keeps the dot product. A noisy step is `r ↦ (1 - p) R r`; `sqDist_step` and `sqDist_run`
   state that the squared Bloch distance of two histories is multiplied by exactly
   `∏ (1 - p_i)^2`; `sqDist_run_le` bounds it by `((1 - p)^2)^t` when every rate is in
   `[p, 1]`. `rot_fixture_isRot` decides `IsRot` for the rotation with cosine `-7/25` and sine
   `24/25` used by the TFQM replay.
2. Pauli part over `GaussianRat`: `blochMat v = v · σ` and `blochMat_sq`:
   `(v · σ)^2 = (v · v) I`. `bloch_sign_certificate`: if `v · v = q^2` with `q ≠ 0`, then
   `S = (v · σ) / q` and `X = (v · σ) / 2 = ρ(r) - ρ(s)` (for `v = r - s`) satisfy `S^2 = I`,
   `SX = XS`, `SX = (q / 2) I` and `Tr(SX) = q`. These are the four sign-certificate identities
   that the Python check turns into `‖ρ(r) - ρ(s)‖₁ = |r - s|` for rational `|r - s|` (with the
   PSD test and weak duality there, not here).
3. Scalar decay over `Q`, cleared of division: `bernoulli` (`1 + p t ≤ (1 + p)^t` for
   `0 ≤ p`), `decay_le_inv` (`(1 - p)^t (1 + p t) ≤ 1` for every `p ≤ 1`, by the decreasing
   sequence `(1 - p)^t (1 + p t)`) and `decay_below` (for `0 ≤ p ≤ 1`, `1 ≤ δ (1 + p t)` gives
   `(1 - p)^t ≤ δ`; this is `t ≥ (1/δ - 1)/p` without division).
4. The commuting case of the trace-zero dual ball, over `Int` (rational data by clearing
   denominators). A transport plan is a list of entries `(i, j, y)` moving mass `y` from
   coordinate `i` to `j`. `plan_pairing`: when every index is below `n`,
   `⟨m, outflow⟩ = Σ y (m_i - m_j)`. `spread_bound`: if the plan reproduces `x`, every `y ≥ 0`
   and `m_i - m_j ≤ s` for all coordinates, then `⟨m, x⟩ ≤ s · mass`. `sign_pairing`:
   `⟨sign x, x⟩ = Σ |x_i|`, and `sign x` has spread at most `2` (`sign_spread`).
   `sum_zero_abs`: for `Σ x = 0`, `Σ |x| = 2 Σ max(x, 0)`. `valid_plan_sum_zero`: a vector
   reproduced by a plan has coordinate sum zero. `sum_zero_dual`: for a plan of mass
   `Σ max(x, 0)`, `m = sign(x) / 2` (cleared: `2m = sign x`) attains `‖x‖₁ / 2`
   and every `m` of spread at most `1` (cleared: spread `s`, value scaled by `s`) is bounded by
   the plan mass. `nw_fixture`: the plan `(0,1,1), (0,2,1)` for `x = (2, -1, -1, 0)`.
5. The K_{2,3} repair-space gap on the diagonal qutrit instance, over `Int` with the scale
   `K` (potentials `a / K`). Vertices `u = 0`, `v = 1`, `w_k = 2 + k`; legs `u → w_k` carry
   `D_k = 3 E_kk - I`, the returns `w_k → v` carry `0`, unit weights. `cost2 K a` is twice the
   weighted cost `Σ_e (1/2) ‖r_e‖₁` of diagonal residuals. `k23_trace_zero_lower`: every
   diagonal trace-zero repair costs at least `6` (`12 K ≤ cost2`), by the uncentred
   divergence-free dual `M_k = D_k / 3` with centre `1/6`; `k23_no_repair_value` attains it.
   `k23_all_hermitian_lower` and `k23_all_hermitian_value`: with scalar parts allowed the
   diagonal value is `9/2`. `k23_divergence_free_bound`: every exactly divergence-free family
   whose diagonal entries lie in `[-1/2, 1/2]` pairs with the defects to at most `9/2`; the
   pairing sees only diagonal entries, and the diagonal entries of an `M` with
   `‖M‖_op ≤ 1/2` lie in that interval, so centred divergence-free witnesses (the dual of the
   TFQM qm_080 note) certify at most `9/2` against the trace-zero value `6`.

Admissions: `S0_lean_core_host`; the chosen carriers (`Q` and `GaussianRat` of
FiniteHermitianization, with `0⁻¹ = 0`; `Int` with cleared denominators for sections 4 and 5);
`RᵀR = I` as a hypothesis, not derived from a unitary; the noise model `r ↦ (1 - p) R r`
(global depolarizing after a rotation) as declared data; the reading of a matrix-ball
condition through its diagonal entries (section 5). Rational data only; no real-valued
version is claimed.

Bounds. `sqDist_run_le`: task, bound the squared Bloch distance after `t` declared noisy steps;
comparison class, histories with every rate in `[p, 1]` and orthogonal steps; cost measure,
the squared Euclidean distance in `Q`. `k23_trace_zero_lower`: task, repair the K_{2,3}
qutrit defects; comparison class, diagonal trace-zero rational potentials; cost measure,
`Σ_e w_e (1/2) ‖r_e‖₁` on diagonal residuals; the minimum `6` is attained
(`k23_no_repair_value`). `k23_all_hermitian_lower`: the same task with all diagonal rational
potentials, minimum `9/2` attained (`k23_all_hermitian_value`).

Restated: the source `decay_le_inv` and `decay_below` are carried without division; in the
cleared form `decay_le_inv` needs only `p ≤ 1` (the source also asks `0 ≤ p`) and
`decay_below` needs neither `0 < p` nor `0 < δ` (it keeps `0 ≤ p`, which cannot be
dropped). The source trace norm is the supremum over unitaries; here only the qubit sign-certificate identities are carried, and the
trace norm of a Bloch difference is the Python check's. The general sum-zero lemma is carried
for any plan; the existence of the north-west-corner plan is the Python builder's, with one
decided fixture here. The K_{2,3} lower bounds are carried for diagonal repairs; non-diagonal
repairs are covered by the matrix certificates of the Python check.

Not carried: the complex trace norm and its unitary invariance (the complex half of OWE-61
stays owed); matrix PSD decisions; the CPTP difference-transport channel, the Bloch map and
its Fujiwara-Algoet test, the Heisenberg contraction certificate (all in
`scripts/check_trace_norm_bloch.py`).
-/

namespace WitnessedDifference.TraceNormBloch

open WitnessedDifference
open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.Obstruction
open WitnessedDifference.CycleL1Minimum

set_option linter.unusedSimpArgs false

instance : Std.Associative (α := Q) (· + ·) := ⟨Q.add_assoc⟩
instance : Std.Commutative (α := Q) (· + ·) := ⟨Q.add_comm⟩
instance : Std.Associative (α := Q) (· * ·) := ⟨Q.mul_assoc⟩
instance : Std.Commutative (α := Q) (· * ·) := ⟨Q.mul_comm⟩

/-! ## Order helpers on `Q` -/

theorem qmul_le_mul {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have hd : 0 ≤ d := ForwardDifferenceCertificates.le_trans hc hcd
  have h1 := (Q.le_iff_sub_nonneg a b).mp hab
  have h2 := (Q.le_iff_sub_nonneg c d).mp hcd
  apply (Q.le_iff_sub_nonneg _ _).mpr
  have e : b * d - a * c = (b - a) * d + a * (d - c) := by rat_ring
  rw [e]
  exact Q.add_nonneg (Q.mul_nonneg h1 hd) (Q.mul_nonneg ha h2)

theorem qpow_nonneg {x : Q} (hx : 0 ≤ x) :
    ∀ n : Nat, 0 ≤ ForwardDifferenceCertificates.qpow x n
  | 0 => by show (0 : Q) ≤ 1; decide
  | n + 1 => Q.mul_nonneg (qpow_nonneg hx n) hx

/-! ## Rational Bloch vectors and orthogonal steps -/

abbrev Vec3 := Fin 3 → Q
abbrev Mat3 := Fin 3 → Fin 3 → Q

def dot (u v : Vec3) : Q := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def vsub (u v : Vec3) : Vec3 := fun i => u i - v i
def vscale (c : Q) (u : Vec3) : Vec3 := fun i => c * u i
def sqDist (r s : Vec3) : Q := dot (vsub r s) (vsub r s)
def mulVec (R : Mat3) (v : Vec3) : Vec3 := fun i => R i 0 * v 0 + R i 1 * v 1 + R i 2 * v 2

/-- The entry `(RᵀR)_jk`. -/
def gram (R : Mat3) (j k : Fin 3) : Q := R 0 j * R 0 k + R 1 j * R 1 k + R 2 j * R 2 k

/-- `RᵀR = I`, entry by entry. -/
def IsRot (R : Mat3) : Prop := ∀ j k : Fin 3, gram R j k = if j = k then 1 else 0

instance (R : Mat3) : Decidable (IsRot R) := by unfold IsRot; infer_instance

theorem dot_mulVec_gram (R : Mat3) (u v : Vec3) :
    dot (mulVec R u) (mulVec R v) =
      gram R 0 0 * (u 0 * v 0) + gram R 0 1 * (u 0 * v 1) + gram R 0 2 * (u 0 * v 2) +
      (gram R 1 0 * (u 1 * v 0) + gram R 1 1 * (u 1 * v 1) + gram R 1 2 * (u 1 * v 2)) +
      (gram R 2 0 * (u 2 * v 0) + gram R 2 1 * (u 2 * v 1) + gram R 2 2 * (u 2 * v 2)) := by
  simp only [dot, mulVec, gram, Q.mul_add, Q.add_mul]
  ac_rfl

theorem rot_dot {R : Mat3} (h : IsRot R) (u v : Vec3) :
    dot (mulVec R u) (mulVec R v) = dot u v := by
  rw [dot_mulVec_gram, h 0 0, h 0 1, h 0 2, h 1 0, h 1 1, h 1 2, h 2 0, h 2 1, h 2 2]
  simp only [dot]
  simp (config := { decide := true }) only [ite_true, ite_false, Q.one_mul, Q.zero_mul,
    Q.add_zero, Q.zero_add]

theorem sqDist_nonneg (r s : Vec3) : 0 ≤ sqDist r s := by
  unfold sqDist dot
  exact Q.add_nonneg (Q.add_nonneg (rat_square_nonnegative _) (rat_square_nonnegative _))
    (rat_square_nonnegative _)

/-- One noisy step: rotate, then contract by `1 - p`. -/
def step (p : Q) (R : Mat3) (r : Vec3) : Vec3 := vscale (1 - p) (mulVec R r)

theorem step_sub (p : Q) (R : Mat3) (r s : Vec3) :
    vsub (step p R r) (step p R s) = vscale (1 - p) (mulVec R (vsub r s)) := by
  funext i
  simp only [vsub, step, vscale, mulVec]
  rw [← Q.mul_sub]
  congr 1
  simp only [Q.sub_eq_add_neg, Q.mul_add, Q.mul_neg, Q.neg_add]
  ac_rfl

theorem dot_vscale (c : Q) (u : Vec3) :
    dot (vscale c u) (vscale c u) = c * c * dot u u := by
  simp only [dot, vscale, Q.mul_add]
  ac_rfl

theorem sqDist_step {R : Mat3} (h : IsRot R) (p : Q) (r s : Vec3) :
    sqDist (step p R r) (step p R s) = (1 - p) * (1 - p) * sqDist r s := by
  unfold sqDist
  rw [step_sub, dot_vscale, rot_dot h]

/-- An orthogonal step matrix with its certificate. -/
structure RatRot where
  R : Mat3
  orth : IsRot R

/-- A noisy history, applied left to right. -/
def run : List (Q × RatRot) → Vec3 → Vec3
  | [], r => r
  | (p, Q) :: L, r => run L (step p Q.R r)

/-- `∏ (1 - p_i)^2`. -/
def contraction : List (Q × RatRot) → Q
  | [] => 1
  | (p, _) :: L => (1 - p) * (1 - p) * contraction L

theorem sqDist_run (L : List (Q × RatRot)) (r s : Vec3) :
    sqDist (run L r) (run L s) = contraction L * sqDist r s := by
  induction L generalizing r s with
  | nil => simp only [run, contraction, Q.one_mul]
  | cons x L ih =>
      obtain ⟨p, Rq⟩ := x
      simp only [run, contraction]
      rw [ih, sqDist_step Rq.orth]
      ac_rfl

theorem contraction_bounds {p : Q} :
    ∀ L : List (Q × RatRot), (∀ x ∈ L, p ≤ x.1 ∧ x.1 ≤ 1) →
      0 ≤ contraction L ∧
        contraction L ≤ ForwardDifferenceCertificates.qpow ((1 - p) * (1 - p)) L.length
  | [], _ => ⟨by decide, ForwardDifferenceCertificates.le_refl 1⟩
  | (q, Rq) :: L, h => by
      have hx := h (q, Rq) List.mem_cons_self
      have ih := contraction_bounds L (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have h0 : 0 ≤ 1 - q := (Q.le_iff_sub_nonneg q 1).mp hx.2
      have hle : 1 - q ≤ 1 - p := by
        apply (Q.le_iff_sub_nonneg _ _).mpr
        have e : 1 - p - (1 - q) = q - p := by rat_ring
        rw [e]
        exact (Q.le_iff_sub_nonneg p q).mp hx.1
      have hsq := qmul_le_mul hle hle h0 h0
      have hf0 : 0 ≤ (1 - q) * (1 - q) := Q.mul_nonneg h0 h0
      refine ⟨Q.mul_nonneg hf0 ih.1, ?_⟩
      show (1 - q) * (1 - q) * contraction L ≤
        ForwardDifferenceCertificates.qpow ((1 - p) * (1 - p)) L.length * ((1 - p) * (1 - p))
      rw [Q.mul_comm (ForwardDifferenceCertificates.qpow _ _)]
      exact qmul_le_mul hsq ih.2 hf0 ih.1

theorem sqDist_run_le {p : Q} (L : List (Q × RatRot)) (hrate : ∀ x ∈ L, p ≤ x.1 ∧ x.1 ≤ 1)
    (r s : Vec3) :
    sqDist (run L r) (run L s) ≤
      ForwardDifferenceCertificates.qpow ((1 - p) * (1 - p)) L.length * sqDist r s := by
  rw [sqDist_run]
  have hb := contraction_bounds L hrate
  exact qmul_le_mul hb.2 (ForwardDifferenceCertificates.le_refl _) hb.1 (sqDist_nonneg r s)

/-- Rotation about `z` with cosine `-7/25` and sine `24/25` (the TFQM replay rotation). -/
def rotFixture : Mat3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => -7 / 25 | 0, 1 => -24 / 25
  | 1, 0 => 24 / 25 | 1, 1 => -7 / 25
  | 2, 2 => 1
  | _, _ => 0

theorem rot_fixture_isRot : IsRot rotFixture := by decide

/-! ## The Pauli part over `GaussianRat` -/

/-- A `2 × 2` matrix over `GaussianRat`. -/
structure M2 where
  a : GaussianRat
  b : GaussianRat
  c : GaussianRat
  d : GaussianRat
  deriving DecidableEq

namespace M2
def mul (x y : M2) : M2 :=
  ⟨gadd (gmul x.a y.a) (gmul x.b y.c), gadd (gmul x.a y.b) (gmul x.b y.d),
   gadd (gmul x.c y.a) (gmul x.d y.c), gadd (gmul x.c y.b) (gmul x.d y.d)⟩
def smul (q : Q) (x : M2) : M2 :=
  ⟨⟨q * x.a.re, q * x.a.im⟩, ⟨q * x.b.re, q * x.b.im⟩, ⟨q * x.c.re, q * x.c.im⟩,
   ⟨q * x.d.re, q * x.d.im⟩⟩
def scalar (q : Q) : M2 := ⟨⟨q, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨q, 0⟩⟩
def trace (x : M2) : GaussianRat := gadd x.a x.d
end M2

theorem m2_ext {x y : M2} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp only [M2.mk.injEq]; exact ⟨ha, hb, hc, hd⟩

/-- `v · σ = [[v₂, v₀ - i v₁], [v₀ + i v₁, -v₂]]`. -/
def blochMat (v : Vec3) : M2 := ⟨⟨v 2, 0⟩, ⟨v 0, -v 1⟩, ⟨v 0, v 1⟩, ⟨-v 2, 0⟩⟩

theorem blochMat_sq (v : Vec3) : M2.mul (blochMat v) (blochMat v) = M2.scalar (dot v v) := by
  apply m2_ext <;> apply gaussian_ext <;>
    simp only [M2.mul, M2.scalar, blochMat, gadd, gmul, dot] <;> rat_ring

theorem bloch_sign_certificate (v : Vec3) (q : Q) (hq : q ≠ 0) (hv : dot v v = q * q) :
    M2.mul (M2.smul q⁻¹ (blochMat v)) (M2.smul q⁻¹ (blochMat v)) = M2.scalar 1 ∧
    M2.mul (M2.smul q⁻¹ (blochMat v)) (M2.smul (1 / 2) (blochMat v)) =
      M2.mul (M2.smul (1 / 2) (blochMat v)) (M2.smul q⁻¹ (blochMat v)) ∧
    M2.mul (M2.smul q⁻¹ (blochMat v)) (M2.smul (1 / 2) (blochMat v)) =
      M2.scalar (q * (1 / 2)) ∧
    (M2.trace (M2.mul (M2.smul q⁻¹ (blochMat v)) (M2.smul (1 / 2) (blochMat v)))).re = q := by
  have hsq := blochMat_sq v
  rw [hv] at hsq
  have hinv : q⁻¹ * q = 1 := Q.inv_mul_cancel q hq
  have key : ∀ s t : Q, M2.mul (M2.smul s (blochMat v)) (M2.smul t (blochMat v)) =
      M2.scalar (s * t * (q * q)) := by
    intro s t
    have e : M2.mul (M2.smul s (blochMat v)) (M2.smul t (blochMat v)) =
        M2.smul (s * t) (M2.mul (blochMat v) (blochMat v)) := by
      apply m2_ext <;> apply gaussian_ext <;>
        simp only [M2.mul, M2.smul, blochMat, gadd, gmul] <;> rat_ring
    rw [e, hsq]
    apply m2_ext <;> apply gaussian_ext <;> simp only [M2.smul, M2.scalar] <;> rat_ring
  have h1 : q⁻¹ * q⁻¹ * (q * q) = 1 := by
    have e : q⁻¹ * q⁻¹ * (q * q) = (q⁻¹ * q) * (q⁻¹ * q) := by ac_rfl
    rw [e, hinv, Q.one_mul]
  have h2 : q⁻¹ * (1 / 2) * (q * q) = q * (1 / 2) := by
    have e : q⁻¹ * (1 / 2) * (q * q) = (q⁻¹ * q) * (q * (1 / 2)) := by ac_rfl
    rw [e, hinv, Q.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key, h1]
  · rw [key, key, Q.mul_comm q⁻¹ (1 / 2)]
  · rw [key, h2]
  · rw [key, h2]
    simp only [M2.trace, M2.scalar, gadd]
    have e : q * (1 / 2) + q * (1 / 2) = q * ((1 / 2) + (1 / 2)) := (Q.mul_add _ _ _).symm
    have half : (1 / 2 : Q) + 1 / 2 = 1 := by decide
    rw [e, half, Q.mul_one]

/-! ## Scalar decay without division -/

theorem bernoulli {p : Q} (hp : 0 ≤ p) :
    ∀ t : Nat, 1 + p * ForwardDifferenceCertificates.natQ t ≤
      ForwardDifferenceCertificates.qpow (1 + p) t
  | 0 => by
      show 1 + p * 0 ≤ 1
      rw [Q.mul_zero, Q.add_zero]
      exact ForwardDifferenceCertificates.le_refl 1
  | t + 1 => by
      show 1 + p * (ForwardDifferenceCertificates.natQ t + 1) ≤
        ForwardDifferenceCertificates.qpow (1 + p) t * (1 + p)
      have ih := bernoulli hp t
      have hn := ForwardDifferenceCertificates.natQ_nonneg t
      have hA : 0 ≤ 1 + p * ForwardDifferenceCertificates.natQ t :=
        Q.add_nonneg (by decide) (Q.mul_nonneg hp hn)
      have h1p : 0 ≤ 1 + p := Q.add_nonneg (by decide) hp
      have step1 := qmul_le_mul ih (ForwardDifferenceCertificates.le_refl (1 + p)) hA h1p
      refine ForwardDifferenceCertificates.le_trans ?_ step1
      apply (Q.le_iff_sub_nonneg _ _).mpr
      have e : (1 + p * ForwardDifferenceCertificates.natQ t) * (1 + p) -
          (1 + p * (ForwardDifferenceCertificates.natQ t + 1)) =
          p * p * ForwardDifferenceCertificates.natQ t := by rat_ring
      rw [e]
      exact Q.mul_nonneg (Q.mul_nonneg hp hp) hn

theorem decay_le_inv {p : Q} (hp1 : p ≤ 1) :
    ∀ t : Nat, ForwardDifferenceCertificates.qpow (1 - p) t *
      (1 + p * ForwardDifferenceCertificates.natQ t) ≤ 1
  | 0 => by
      show 1 * (1 + p * 0) ≤ 1
      rw [Q.mul_zero, Q.add_zero, Q.mul_one]
      exact ForwardDifferenceCertificates.le_refl 1
  | t + 1 => by
      show ForwardDifferenceCertificates.qpow (1 - p) t * (1 - p) *
          (1 + p * (ForwardDifferenceCertificates.natQ t + 1)) ≤ 1
      have h0 : 0 ≤ 1 - p := (Q.le_iff_sub_nonneg p 1).mp hp1
      have e : ForwardDifferenceCertificates.qpow (1 - p) t * (1 - p) *
          (1 + p * (ForwardDifferenceCertificates.natQ t + 1)) =
          ForwardDifferenceCertificates.qpow (1 - p) t *
            (1 + p * ForwardDifferenceCertificates.natQ t) -
          ForwardDifferenceCertificates.qpow (1 - p) t *
            (p * p * (ForwardDifferenceCertificates.natQ t + 1)) := by rat_ring
      rw [e]
      have hY : 0 ≤ ForwardDifferenceCertificates.qpow (1 - p) t *
          (p * p * (ForwardDifferenceCertificates.natQ t + 1)) :=
        Q.mul_nonneg (qpow_nonneg h0 t) (Q.mul_nonneg (rat_square_nonnegative p)
          (Q.add_nonneg (ForwardDifferenceCertificates.natQ_nonneg t) (by decide)))
      refine ForwardDifferenceCertificates.le_trans ?_ (decay_le_inv hp1 t)
      apply (Q.le_iff_sub_nonneg _ _).mpr
      have e2 : ForwardDifferenceCertificates.qpow (1 - p) t *
            (1 + p * ForwardDifferenceCertificates.natQ t) -
          (ForwardDifferenceCertificates.qpow (1 - p) t *
            (1 + p * ForwardDifferenceCertificates.natQ t) -
          ForwardDifferenceCertificates.qpow (1 - p) t *
            (p * p * (ForwardDifferenceCertificates.natQ t + 1))) =
          ForwardDifferenceCertificates.qpow (1 - p) t *
            (p * p * (ForwardDifferenceCertificates.natQ t + 1)) := by rat_ring
      rw [e2]; exact hY

theorem decay_below {p δ : Q} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : Nat}
    (ht : 1 ≤ δ * (1 + p * ForwardDifferenceCertificates.natQ t)) :
    ForwardDifferenceCertificates.qpow (1 - p) t ≤ δ := by
  have hpos : 0 < 1 + p * ForwardDifferenceCertificates.natQ t :=
    ForwardDifferenceCertificates.pos_add_nonneg ForwardDifferenceCertificates.zero_lt_one
      (Q.mul_nonneg hp0 (ForwardDifferenceCertificates.natQ_nonneg t))
  exact Q.le_of_mul_le_mul_right
    (ForwardDifferenceCertificates.le_trans (decay_le_inv hp1 t) ht) hpos

/-! ## The commuting dual ball: sum-zero vectors and transport plans (over `Int`) -/

/-- A plan entry `(i, j, y)` moves mass `y` from coordinate `i` to coordinate `j`. -/
abbrev Plan := List (Nat × Nat × Int)

def pairing (n : Nat) (m x : Nat → Int) : Int := sumOver (List.range n) (fun k => m k * x k)

/-- Net outflow of the plan at coordinate `k`. -/
def outflow (plan : Plan) (k : Nat) : Int :=
  sumOver plan (fun e => (if e.1 = k then e.2.2 else 0) - (if e.2.1 = k then e.2.2 else 0))

def planValue (m : Nat → Int) (plan : Plan) : Int :=
  sumOver plan (fun e => e.2.2 * (m e.1 - m e.2.1))

def mass (plan : Plan) : Int := sumOver plan (fun e => e.2.2)

theorem indicator_mul (n i : Nat) (m : Nat → Int) (y : Int) (hi : i < n) :
    sumOver (List.range n) (fun k => m k * (if i = k then y else 0)) = m i * y := by
  have h : ∀ k ∈ List.range n, (fun k => m k * (if i = k then y else 0)) k =
      (fun k => if k = i then m i * y else 0) k := by
    intro k _
    by_cases hk : k = i
    · subst hk; simp
    · have hk' : ¬ i = k := fun h => hk h.symm
      simp only [hk, hk', ite_false, Int.mul_zero]
  rw [sumOver_congr _ _ _ h]
  exact sumOver_indicator i (m i * y) n hi

theorem plan_pairing (n : Nat) (m : Nat → Int) :
    ∀ plan : Plan, (∀ e ∈ plan, e.1 < n ∧ e.2.1 < n) →
      pairing n m (outflow plan) = planValue m plan
  | [], _ => by
      simp only [pairing, outflow, planValue, sumOver_nil, Int.mul_zero]
      generalize List.range n = l
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [sumOver_cons, ih]; omega
  | e :: plan, h => by
      have he := h e List.mem_cons_self
      have ih := plan_pairing n m plan (fun f hf => h f (List.mem_cons_of_mem _ hf))
      simp only [pairing, outflow, planValue, sumOver_cons] at ih ⊢
      have split : ∀ k, m k * ((if e.1 = k then e.2.2 else 0) - (if e.2.1 = k then e.2.2 else 0) +
          sumOver plan (fun e => (if e.1 = k then e.2.2 else 0) -
            (if e.2.1 = k then e.2.2 else 0))) =
          m k * (if e.1 = k then e.2.2 else 0) - m k * (if e.2.1 = k then e.2.2 else 0) +
            m k * sumOver plan (fun e => (if e.1 = k then e.2.2 else 0) -
              (if e.2.1 = k then e.2.2 else 0)) := by
        intro k; rw [Int.mul_add, Int.mul_sub]
      simp only [split]
      rw [sumOver_add, sumOver_sub, indicator_mul n _ m _ he.1, indicator_mul n _ m _ he.2, ih,
        Int.mul_sub, Int.mul_comm (m e.1), Int.mul_comm (m e.2.1)]

theorem plan_bound (m : Nat → Int) (s : Int) :
    ∀ plan : Plan, (∀ e ∈ plan, 0 ≤ e.2.2 ∧ m e.1 - m e.2.1 ≤ s) →
      planValue m plan ≤ s * mass plan
  | [], _ => by simp [planValue, mass]
  | e :: plan, h => by
      have he := h e List.mem_cons_self
      have ih := plan_bound m s plan (fun f hf => h f (List.mem_cons_of_mem _ hf))
      simp only [planValue, mass, sumOver_cons] at ih ⊢
      have t : e.2.2 * (m e.1 - m e.2.1) ≤ e.2.2 * s := Int.mul_le_mul_of_nonneg_left he.2 he.1
      rw [Int.mul_add, Int.mul_comm s e.2.2]
      omega

/-- A valid plan for `x` on coordinates `0..n-1`. -/
def ValidPlan (n : Nat) (x : Nat → Int) (plan : Plan) : Prop :=
  (∀ e ∈ plan, e.1 < n ∧ e.2.1 < n ∧ 0 ≤ e.2.2) ∧ ∀ k, k < n → x k = outflow plan k

theorem pairing_congr (n : Nat) (m x z : Nat → Int) (h : ∀ k, k < n → x k = z k) :
    pairing n m x = pairing n m z := by
  unfold pairing
  apply sumOver_congr
  intro k hk
  rw [h k (List.mem_range.mp hk)]

theorem spread_bound (n : Nat) (x m : Nat → Int) (s : Int) (plan : Plan) (hp : ValidPlan n x plan)
    (hm : ∀ i j, i < n → j < n → m i - m j ≤ s) : pairing n m x ≤ s * mass plan := by
  rw [pairing_congr n m x (outflow plan) hp.2,
    plan_pairing n m plan (fun e he => ⟨(hp.1 e he).1, (hp.1 e he).2.1⟩)]
  exact plan_bound m s plan (fun e he =>
    ⟨(hp.1 e he).2.2, hm _ _ (hp.1 e he).1 (hp.1 e he).2.1⟩)

def sgn (a : Int) : Int := if 0 < a then 1 else if a < 0 then -1 else 0
def pos (a : Int) : Int := if 0 < a then a else 0

theorem sign_spread (x : Nat → Int) (i j : Nat) : sgn (x i) - sgn (x j) ≤ 2 := by
  unfold sgn; split <;> split <;> (try split) <;> (try split) <;> omega

theorem sign_pairing (n : Nat) (x : Nat → Int) :
    pairing n (fun k => sgn (x k)) x = sumOver (List.range n) (fun k => qabs (x k)) := by
  unfold pairing
  apply sumOver_congr
  intro k _
  show sgn (x k) * x k = qabs (x k)
  unfold sgn qabs
  split <;> (try split) <;> (try split) <;> omega

theorem sum_zero_abs (n : Nat) (x : Nat → Int) (h : sumOver (List.range n) x = 0) :
    sumOver (List.range n) (fun k => qabs (x k)) = 2 * sumOver (List.range n) (fun k => pos (x k)) := by
  have e : ∀ k ∈ List.range n, (fun k => qabs (x k)) k = (fun k => 2 * pos (x k) - x k) k := by
    intro k _
    show qabs (x k) = 2 * pos (x k) - x k
    unfold qabs pos; split <;> split <;> omega
  rw [sumOver_congr _ _ _ e, sumOver_sub, sumOver_const_mul]
  have hx : sumOver (List.range n) (fun k => x k) = 0 := h
  omega

/-- Cleared form of the commuting dual ball: `2m = sign x` attains `2 · mass = ‖x‖₁`, and every
`m` of spread at most `s` pairs to at most `s · mass`, when the plan mass is `Σ max(x, 0)`. -/
theorem valid_plan_sum_zero (n : Nat) (x : Nat → Int) (plan : Plan) (hp : ValidPlan n x plan) :
    sumOver (List.range n) x = 0 := by
  have h1 := pairing_congr n (fun _ => 1) x (outflow plan) hp.2
  rw [plan_pairing n (fun _ => 1) plan (fun e he => ⟨(hp.1 e he).1, (hp.1 e he).2.1⟩)] at h1
  have h2 : planValue (fun _ => 1) plan = 0 := by
    unfold planValue
    have : ∀ e ∈ plan, (fun e : Nat × Nat × Int => e.2.2 * ((1 : Int) - 1)) e = (fun _ => (0 : Int)) e := by
      intro e _; simp
    rw [sumOver_congr _ _ _ this]
    generalize plan = l
    induction l with
    | nil => rfl
    | cons y ys ih => simp only [sumOver_cons, ih]; omega
  have h3 : pairing n (fun _ => 1) x = sumOver (List.range n) x := by
    unfold pairing
    apply sumOver_congr
    intro k _
    simp
  omega

theorem sum_zero_dual (n : Nat) (x : Nat → Int) (plan : Plan) (hp : ValidPlan n x plan)
    (hmass : mass plan = sumOver (List.range n) (fun k => pos (x k))) :
    pairing n (fun k => sgn (x k)) x = 2 * mass plan ∧
    pairing n (fun k => sgn (x k)) x = sumOver (List.range n) (fun k => qabs (x k)) ∧
    ∀ (m : Nat → Int) (s : Int), (∀ i j, i < n → j < n → m i - m j ≤ s) →
      pairing n m x ≤ s * mass plan := by
  refine ⟨?_, sign_pairing n x, fun m s hm => spread_bound n x m s plan hp hm⟩
  rw [sign_pairing, sum_zero_abs n x (valid_plan_sum_zero n x plan hp), hmass]

def nwX : Nat → Int
  | 0 => 2 | 1 => -1 | 2 => -1 | _ => 0

def nwPlan : Plan := [(0, 1, 1), (0, 2, 1)]

theorem nw_fixture : ValidPlan 4 nwX nwPlan ∧
    mass nwPlan = sumOver (List.range 4) (fun k => pos (nwX k)) := by
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · decide
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

/-! ## The K_{2,3} repair-space gap (diagonal qutrit defects, scale `K`) -/

/-- Defect `D_k = 3 E_kk - I`, coordinate `i`. -/
def dK (k i : Nat) : Int := if k = i then 2 else -1

/-- Leg residual `K D_k - (α_{w_k} - α_u)`, coordinate `i` (`u = 0`, `w_k = 2 + k`). -/
def legR (K : Int) (a : Nat → Nat → Int) (k i : Nat) : Int := K * dK k i - (a (2 + k) i - a 0 i)

/-- Return residual `0 - (α_v - α_{w_k})`, coordinate `i` (`v = 1`). -/
def retR (a : Nat → Nat → Int) (k i : Nat) : Int := 0 - (a 1 i - a (2 + k) i)

/-- Twice the weighted cost `Σ_e (1/2) ‖r_e‖₁` of the diagonal residuals at scale `K`. -/
def cost2 (K : Int) (a : Nat → Nat → Int) : Int :=
  sumOver [0, 1, 2] (fun k => sumOver [0, 1, 2] (fun i => qabs (legR K a k i) + qabs (retR a k i)))

theorem le_qabs (t : Int) : t ≤ qabs t := by unfold qabs; split <;> omega
theorem neg_le_qabs (t : Int) : -t ≤ qabs t := by unfold qabs; split <;> omega

theorem legR_diag (K : Int) (a : Nat → Nat → Int) (k : Nat) :
    legR K a k k = 2 * K - (a (2 + k) k - a 0 k) := by
  simp only [legR, dK, ite_true]; omega

theorem legR_off (K : Int) (a : Nat → Nat → Int) {k i : Nat} (h : k ≠ i) :
    legR K a k i = -K - (a (2 + k) i - a 0 i) := by
  simp only [legR, dK, h, ite_false]; omega

theorem k23_trace_zero_lower (K : Int) (a : Nat → Nat → Int)
    (htz : ∀ v, a v 0 + a v 1 + a v 2 = 0) : 12 * K ≤ cost2 K a := by
  have h0 := htz 0
  have h1 := htz 1
  simp only [cost2, sumOver_cons, sumOver_nil]
  have := legR_diag K a 0; have := legR_diag K a 1; have := legR_diag K a 2
  have := legR_off K a (k := 0) (i := 1) (by decide); have := legR_off K a (k := 0) (i := 2) (by decide)
  have := legR_off K a (k := 1) (i := 0) (by decide); have := legR_off K a (k := 1) (i := 2) (by decide)
  have := legR_off K a (k := 2) (i := 0) (by decide); have := legR_off K a (k := 2) (i := 1) (by decide)
  simp only [retR]
  have := le_qabs (legR K a 0 0); have := le_qabs (legR K a 1 1); have := le_qabs (legR K a 2 2)
  have := neg_le_qabs (legR K a 0 1); have := neg_le_qabs (legR K a 0 2)
  have := neg_le_qabs (legR K a 1 0); have := neg_le_qabs (legR K a 1 2)
  have := neg_le_qabs (legR K a 2 0); have := neg_le_qabs (legR K a 2 1)
  have := le_qabs (0 - (a 1 0 - a (2 + 0) 0)); have := le_qabs (0 - (a 1 1 - a (2 + 1) 1))
  have := le_qabs (0 - (a 1 2 - a (2 + 2) 2))
  have := neg_le_qabs (0 - (a 1 1 - a (2 + 0) 1)); have := neg_le_qabs (0 - (a 1 2 - a (2 + 0) 2))
  have := neg_le_qabs (0 - (a 1 0 - a (2 + 1) 0)); have := neg_le_qabs (0 - (a 1 2 - a (2 + 1) 2))
  have := neg_le_qabs (0 - (a 1 0 - a (2 + 2) 0)); have := neg_le_qabs (0 - (a 1 1 - a (2 + 2) 1))
  omega

theorem qabs_of_nonneg {t : Int} (h : 0 ≤ t) : qabs t = t := by unfold qabs; split <;> omega
theorem qabs_of_nonpos {t : Int} (h : t ≤ 0) : qabs t = -t := by unfold qabs; split <;> omega

theorem k23_no_repair_value (K : Int) (hK : 0 ≤ K) : cost2 K (fun _ _ => 0) = 12 * K := by
  simp only [cost2, sumOver_cons, sumOver_nil, legR, retR, dK]
  simp (config := { decide := true }) only [ite_true, ite_false]
  rw [qabs_of_nonneg (by omega : (0 : Int) ≤ K * 2 - (0 - 0)),
    qabs_of_nonpos (by omega : K * -1 - (0 - 0) ≤ 0), qabs_of_nonneg (by omega : (0 : Int) ≤ 0 - (0 - 0))]
  omega

theorem k23_all_hermitian_lower (K : Int) (a : Nat → Nat → Int) : 9 * K ≤ cost2 K a := by
  simp only [cost2, sumOver_cons, sumOver_nil]
  have := legR_diag K a 0; have := legR_diag K a 1; have := legR_diag K a 2
  have := legR_off K a (k := 0) (i := 1) (by decide); have := legR_off K a (k := 0) (i := 2) (by decide)
  have := legR_off K a (k := 1) (i := 0) (by decide); have := legR_off K a (k := 1) (i := 2) (by decide)
  have := legR_off K a (k := 2) (i := 0) (by decide); have := legR_off K a (k := 2) (i := 1) (by decide)
  simp only [retR]
  have := le_qabs (legR K a 0 0); have := le_qabs (legR K a 1 1); have := le_qabs (legR K a 2 2)
  have := neg_le_qabs (legR K a 0 1); have := neg_le_qabs (legR K a 0 2)
  have := neg_le_qabs (legR K a 1 0); have := neg_le_qabs (legR K a 1 2)
  have := neg_le_qabs (legR K a 2 0); have := neg_le_qabs (legR K a 2 1)
  have := le_qabs (legR K a 0 1); have := le_qabs (legR K a 0 2)
  have := le_qabs (legR K a 1 0); have := le_qabs (legR K a 1 2)
  have := le_qabs (legR K a 2 0); have := le_qabs (legR K a 2 1)
  have := le_qabs (0 - (a 1 0 - a (2 + 0) 0)); have := le_qabs (0 - (a 1 1 - a (2 + 1) 1))
  have := le_qabs (0 - (a 1 2 - a (2 + 2) 2))
  have := neg_le_qabs (0 - (a 1 1 - a (2 + 0) 1)); have := neg_le_qabs (0 - (a 1 2 - a (2 + 0) 2))
  have := neg_le_qabs (0 - (a 1 0 - a (2 + 1) 0)); have := neg_le_qabs (0 - (a 1 2 - a (2 + 1) 2))
  have := neg_le_qabs (0 - (a 1 0 - a (2 + 2) 0)); have := neg_le_qabs (0 - (a 1 1 - a (2 + 2) 1))
  have := le_qabs (0 - (a 1 1 - a (2 + 0) 1)); have := le_qabs (0 - (a 1 2 - a (2 + 0) 2))
  have := le_qabs (0 - (a 1 0 - a (2 + 1) 0)); have := le_qabs (0 - (a 1 2 - a (2 + 1) 2))
  have := le_qabs (0 - (a 1 0 - a (2 + 2) 0)); have := le_qabs (0 - (a 1 1 - a (2 + 2) 1))
  omega

/-- The all-Hermitian optimum: `α_u = 0`, `α_v = α_{w_k} = -I` (scaled by `K`). -/
def hermRepair (K : Int) : Nat → Nat → Int := fun v _ => if v = 0 then 0 else -K

theorem k23_all_hermitian_value (K : Int) (hK : 0 ≤ K) : cost2 K (hermRepair K) = 9 * K := by
  simp only [cost2, sumOver_cons, sumOver_nil, legR, retR, dK, hermRepair]
  simp (config := { decide := true }) only [ite_true, ite_false]
  rw [qabs_of_nonneg (by omega : (0 : Int) ≤ K * 2 - (-K - 0)),
    qabs_of_nonneg (by omega : (0 : Int) ≤ K * -1 - (-K - 0)),
    qabs_of_nonneg (by omega : (0 : Int) ≤ 0 - (-K - -K))]
  omega

/-- Diagonal dual entries `m e i` at scale `L` (`M = m / L`) on the legs `e = k`. With entries
in `[-1/2, 1/2]` and zero divergence at the hub `u` (`Σ_k M_k = 0` there), the pairing with the
defects is at most `9/2` (`2 Σ ≤ 9 L`). The returns carry zero defects, so the divergence
conditions at `v` and `w_k` do not enter. -/
theorem k23_divergence_free_bound (L : Int) (m : Nat → Nat → Int)
    (hbox : ∀ e i, 2 * m e i ≤ L ∧ -(2 * m e i) ≤ L)
    (hu : ∀ i, m 0 i + m 1 i + m 2 i = 0) :
    2 * sumOver [0, 1, 2] (fun k => sumOver [0, 1, 2] (fun i => m k i * dK k i)) ≤ 9 * L := by
  simp only [sumOver_cons, sumOver_nil, dK]
  simp (config := { decide := true }) only [ite_true, ite_false]
  have := hu 0; have := hu 1; have := hu 2
  have := (hbox 0 0).1; have := (hbox 1 1).1; have := (hbox 2 2).1
  omega

end WitnessedDifference.TraceNormBloch
