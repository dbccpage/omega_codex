import WitnessedDifference.ObserverVisibility

/-!
# PO-000 projection countermodels: the 24 g^2 family window, transfer, retraction defects

Sources (read-only references, reconstructed from their statements; no proof is copied):
* TFQM (the_finite_quantum_mechanics) at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
  `code/rust/src/wdp/po000_24g2.rs` (`counting_constants`, `strong_field_pair`,
  `zz_product_pair`, the negative tests at lines 882 and 902) and `po000_24g2.md`
  (coverage table, rows "Wrong constant 23" and "Lindblad");
  `code/rust/src/functional/finite_family_bound.rs` (`certify_uniform_family`);
  `code/rust/src/functional/projection_transfer.rs` (`reverse_triangle_certificate`);
  `code/rust/src/local_green_global_red_lggr/lggr_v.rs` (`check_soundness`,
  `verify_unsoundness_witness`).
* PFP (proposal_fidelity_protocol_pfp) at revision
  `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_ooutwire_primitives/src/alpha_projection_obstruction/` files
  `family_bound.rs` (`receipt_family`), `projection_factor.rs` (`paper_semigroup`,
  `residual_triple`), `retraction_geometry.rs` (`affine_nonlinearity_instance`,
  `semigroup_defect_instance`), `observer_carriers.rs` (`coupled_carrier_certificate`,
  `quotient_witness`); their twins under
  `papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/code/native_genesis_g07/pinned_primitives/src/alpha_projection_obstruction/`
  (`family_bound.rs`, `retraction_geometry.rs`, `observer_carriers.rs`, `transfer.rs`);
  `code/rust/core_functional/src/loss_curvature.rs` (`verify_path_separation`) and
  `code/rust/tests/core_functional/loss_curvature.rs`.
The transcendental replays of the same chain (the missing-field and raw-rate wrong
variants, the counting constants and the 24 g^2 sharpness probe) are the exact Python check
`scripts/check_po000_replays.py`, not Lean.

Layer: structural obstruction, with formal distinction on decided fixtures. Nothing here is a
measurement, a dynamics or a performed witnessing; matrices and vectors are integer data
(rational data after clearing denominators), never real-valued.

Content.
* Family window of PO-000 Corollary 5.1.A, with denominators cleared over a common
  denominator `s` (`nu = V/s`, `g = G/s`, `t = T/s`, polynomial `polyC = s^4 (nu t - 24 g^2 t^2)`):
  `polyC_mono` (the polynomial only decreases when `g` grows or `nu` shrinks, `t >= 0`),
  `half_slope` (for `48 g^2 t <= nu`, `nu t - 24 g^2 t^2 >= nu t / 2`), `member_floor`
  (a supplied list of active edges whose defects meet the per-edge bound has total defect at
  least `|active| (nu* t - 24 g*^2 t^2)`; the per-edge bound is the hypothesis `hD`, the
  cited Theorem 5.1, not derived), `family_edge_floor` and `family_site_floor` (density
  premises `|active|/|E| >= eta*` and `|E|/|V| >= a*` turn it into the edge and site floors
  when the polynomial is nonnegative). Receipt family N4, N6 with `(g*, eta*, nu*, a*) =
  (2, 1/2, 3, 1)`: `receipt_premises` (both members meet the premises), `receipt_window`
  (`3/(48*4) = 1/64`), `receipt_floors` (polynomial `3/128`, edge, site and half-slope floors
  `3/256`, the N6 member site bound `3/128`), `receipt_window_edge_zero` (`t = 1/32`,
  twice the window, is the root of the polynomial, and it is negative at `t = 1/16`: the edge
  and site floors carry content up to the root, the half-slope floor needs the window). The
  receipt theorems evaluate these values as numerals; `member_floor` and the family floors are
  not instantiated on the receipt members, whose per-edge defects are not data here.
* Counting constants of PO-000 Lemma 5.2 / Appendix B / section 5.4.1 (`countC`):
  `counting_hamiltonian` (unit 2: `2, 8, 24, 48`, coefficient `24`), `counting_lindblad`
  (unit 1: `1, 2, 6, 12`, coefficient `6`), `lindblad_recovers_hamiltonian`
  (`6 (2g)^2 = 24 g^2` for every integer `g`).
* Transfer step of PO-000 section 5.6 (`transfer_lower_bound`): for quadruples
  `(rho_i, sigma_i, (P rho)_i, (P sigma)_i)` and `L = Lnum/Lden`, the pairwise premise
  `Lden ||P rho - P sigma||_1 <= Lnum ||rho - sigma||_1` gives
  `Lden C_P(sigma) <= Lden C_P(rho) + (Lden + Lnum) ||rho - sigma||_1`, that is
  `C_P(rho) >= C_P(sigma) - (1 + L) ||rho - sigma||_1`. `reverse_triangle_quad` is the
  premise-free coordinate step. Fixtures: receipt E8 (`transfer_receipt_e8`, lower bound `-3`),
  a failed premise with a true conclusion (`transfer_refused_premise_true_conclusion`), and a
  failed premise with a false conclusion (`transfer_needs_premise`).
* Projection factor of PO-000 Proposition 3.B on integer data (`tMat`):
  `tMat_eq_one_add` (`T(q) = I + (1 - q) A` with `A = [[0,0],[a,-1]]`), `gen_sq` (`A^2 = -A`),
  `t_semigroup` (`T(q1) T(q2) = T(q1 q2)`), `orbit_leaves_slice` (`T(q)(x, 0)` has second
  coordinate `a x (1 - q)`, nonzero when `a, x != 0` and `q != 1`), `projected_identity`
  (`Pi T(q) (x, 0) = (x, 0)`), `projected_semigroup_defect_zero` (the projected family is the
  identity, so its semigroup defect is computed to be zero) and `normal_leak` (`(I - DPi) A (x, 0) = (0, a x)`).
* Graph retraction of PO-000 sections 2.3 and 3 on `Int^3` (`retract (x, y, z) = (x, y, x^2)`):
  `retract_fixed_iff`, `retract_idem`, `tangent_proj_idem` (`DPi(x)^2 = DPi(x)` for every x),
  `gen_skew` (`A^T = -A`), `rodrigues_quarter_turns` (`A^3 = -A`, `R1 = I + A + A^2`,
  `R2 = I + 2 A^2`), `projected_generator` (`DPi(p) A p = (x^2, 0, 2 x^3)` at `p = (x, y, x^2)`,
  chart field `B(x, y) = (x^2, 0)`), `chart_first_difference` (`B(x+h) - B(x) = h (2x + h)`),
  `chart_second_difference` (`B(x+h) + B(x-h) - 2 B(x) = 2 h^2`), `chart_not_affine`
  (no `a, b` with `B(x) = a x + b` for all x), `midpoint_defect` (the defect `-1/4` at
  `0, 1/2, 1`, cleared), `quarter_turn_defect_formula` (on `M`, the first coordinate of
  `S_pi(p) - S_{pi/2} S_{pi/2}(p)` is `-x - x^4`) and `semigroup_defect_instance`
  (`S_pi(1,0,1) = (-1,0,1)`, `S_{pi/2} S_{pi/2}(1,0,1) = (1,0,1)`, defect `(-2,0,0)`).
* Observer soundness (`Sound`): over edge-indexed defects with per-edge watcher lists
  (ObserverVisibility's `Gauge`, `LinCon`, `sumNu`), `sound_iff_meet_trivial` (All-Green forces
  mass 0 iff the image of `D` meets the product of the joint kernels only in 0),
  `sound_of_trivial_kernels` (trivial joint kernels suffice), `unsound_of_witness`,
  `sound_iff_separating` (with additive `D` and additive watchers: sound iff the watchers
  separate any two sections whose defects differ). Countermodels: the coupled carrier of
  Proposition 7.4.7-B (`coupled_full_coverage`, `coupled_kernels_nontrivial`, `coupled_sound`,
  `coupled_red_instance`), so trivial joint kernels are sufficient and not necessary; the
  three-patch section of ObserverVisibility is unsound (`three_patch_unsound`); the quotient
  witness of section 7.4.12 (`quotient_not_exact`, `quotient_mass_ge_two`,
  `quotient_mass_attained`).
* Path separation floor (`pairC`, matrices as lists of columns): if `l^T R d = 0` and
  `eta <= |l^T B d|` then, for `K = B - R`, `eta <= ||l||_inf ||d||_1 max_j ||K_j||_1` and
  `eta <= ||l||_inf ||d||_inf sum_j ||K_j||_1` (`path_separation_floor`, from
  `pair_induced_bound`, `pair_entry_bound`, `pair_colSub`). Fixtures: `separation_2x3`
  (margin 13), `separation_sharp` (equality on a scalar path), `entry_max_floor_fails` (the
  entrywise maximum does not carry the floor), `zero_curvature_question_loss` (the 3 x 3
  projection `P` scaled by 2: `P P = P`, so `P P - P = 0`, while `P (e1 - e2) = 0` and the
  question `e1` separates `e1` from `e2`).

Admissions, by name: `S0_lean_core_host` (Lean 4 core); `cleared_denominators` (every
rational quantity is carried as integers over a stated common denominator, so only rational
data are covered); `per_edge_bound_supplied` (`member_floor` takes the Theorem 5.1 bound per
edge as hypothesis `hD`); `chosen_carriers` (`Int`, `Int^2`, `Int^3`, lists of integer
columns, ObserverVisibility's `Int x Int` with the l1 gauge and the coordinate watchers);
`quarter_turn_rotations` (`exp(t A)` enters only at `t = pi/2, pi` as the integer matrices
`R1`, `R2`; the identification with the exponential is the Rodrigues form, cited and checked
on the matrices, not derived); `formal_parameter_q` (in Proposition 3.B, `q` stands for
`e^{-t}` and is an integer parameter).

Restated against the sources. (1) The slice specification reads "entrywise max >=
eta/(||l||_inf ||d||_inf)"; that is false (`entry_max_floor_fails`); the legacy source states
and computes the entrywise l1 floor, and that is what is carried. (2) The premise `R d = 0` is
weakened to `l^T R d = 0`, which `R d = 0` implies. (3) The legacy `semigroup_defect` of the
projection-factor fixture is hard-coded to zero; here the ambient law `T(q1) T(q2) = T(q1 q2)`
and the projected defect are computed. (4) The retraction defect is carried for every point
of `M`, not only `(1, 0, 1)`. (5) The observer criterion is carried as the iff over edge
lists that DER-110 lists as OPEN; the rank form `rank(QD) = rank(D)` and its exhaustive grid
are the Python check. (6) Corollary 5.1.A is cited: `member_floor` takes the per-edge bound
as a hypothesis.

Not carried: the real-valued theorem `D_e(t) >= nu_e t - 24 g^2 t^2` itself (TFQ-0609 holds the
integer envelope form, cited and not imported); any value of `sin`, `exp` or a trace norm (the
Python check); the derivative of the chart field as a derivative (its exact first and second
differences are carried); the Lindblad operator bound `||L^dag A_S|| <= |S| Lambda*`; that 24
is sharp (it is not shown sharp: the sharpness probe of the source stays below 2).

Minimum or bound: `path_separation_floor` is a lower bound. Task: the size of the curvature
`K = B - R` of a path pair when `R` kills `d` and `B` separates it by `eta` on the question
`l`. Comparison class: integer matrices `B`, `R` with matching column shapes, any `l`, `d`.
Cost measures: the induced l1 norm `max_j ||K_j||_1` and the entrywise l1 sum. The scalar
fixture `separation_sharp` attains both. `quotient_mass_ge_two` is a lower bound with task
"repair `omega = (1,-1)` by a coboundary `d0 alpha`", class all rational `alpha`, cost the l1
mass; it is attained at `alpha = 0`. The family floors are lower bounds on the summed edge
defect under the stated premises, with the per-edge bound supplied.
-/

namespace WitnessedDifference.Po000ProjectionCountermodels

open WitnessedDifference.ObserverVisibility

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| ((try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add, Int.reduceMul, Int.reduceAdd, Int.reduceNeg]); try omega))

/-! ## Family window of Corollary 5.1.A (cleared denominators) -/

/-- `s^4 (nu t - 24 g^2 t^2)` for `nu = V/s`, `g = G/s`, `t = T/s`. -/
def polyC (V G T s : Int) : Int := V * T * (s * s) - 24 * (G * G) * (T * T)

/-- The per-edge polynomial is monotone in the premises: larger `g`, smaller `nu`, lower value. -/
theorem polyC_mono {V V' G G' T s : Int} (hG : 0 ≤ G) (hGG : G ≤ G') (hV : V' ≤ V)
    (hT : 0 ≤ T) : polyC V' G' T s ≤ polyC V G T s := by
  unfold polyC
  have hss : 0 ≤ s * s := by
    rcases Int.le_total 0 s with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
      simpa [Int.neg_mul, Int.mul_neg] using this
  have h1 : V' * T * (s * s) ≤ V * T * (s * s) :=
    Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hV hT) hss
  have h2 : G * G ≤ G' * G' := Int.mul_le_mul hGG hGG hG (Int.le_trans hG hGG)
  have h3 : 24 * (G * G) * (T * T) ≤ 24 * (G' * G') * (T * T) :=
    Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h2 (by decide))
      (Int.mul_nonneg hT hT)
  omega

/-- Half-slope window: `48 g^2 t <= nu` gives `nu t - 24 g^2 t^2 >= nu t / 2` (cleared). -/
theorem half_slope {V G T s : Int} (hT : 0 ≤ T) (hw : 48 * (G * G) * T ≤ V * (s * s)) :
    V * T * (s * s) ≤ 2 * polyC V G T s := by
  unfold polyC
  have h := Int.mul_le_mul_of_nonneg_right hw hT
  have e1 : 48 * (G * G) * T * T = 2 * (24 * (G * G) * (T * T)) := by int_ring
  have e2 : V * (s * s) * T = V * T * (s * s) := by int_ring
  omega

/-- Total defect of a list of active edges `(D_e, V_e)`. -/
def sumD : List (Int × Int) → Int
  | [] => 0
  | e :: es => e.1 + sumD es

/-- Member floor: if every active edge meets the per-edge bound (hypothesis `hD`, the cited
Theorem 5.1) and the member meets `g <= g*`, `nu_e >= nu*`, the total active defect is at
least `|active| (nu* t - 24 g*^2 t^2)`. -/
theorem member_floor {G Gs Vs T s : Int} (hG : 0 ≤ G) (hGG : G ≤ Gs) (hT : 0 ≤ T) :
    ∀ es : List (Int × Int), (∀ e ∈ es, polyC e.2 G T s ≤ e.1) → (∀ e ∈ es, Vs ≤ e.2) →
      (es.length : Int) * polyC Vs Gs T s ≤ sumD es
  | [], _, _ => by simp [sumD]
  | e :: es, hD, hV => by
    have ih := member_floor hG hGG hT es (fun x hx => hD x (List.Mem.tail _ hx))
      (fun x hx => hV x (List.Mem.tail _ hx))
    have he := hD e (List.Mem.head _)
    have hm := polyC_mono (s := s) hG hGG (hV e (List.Mem.head _)) hT
    have hlen : ((e :: es).length : Int) = (es.length : Int) + 1 := by simp
    rw [hlen, Int.add_mul, Int.one_mul]
    show _ ≤ e.1 + sumD es
    omega

/-- Edge floor: with `|active| / |E| >= eta* = en/ed` and a nonnegative polynomial, the total
defect over the `E` edges is at least `eta* E (nu* t - 24 g*^2 t^2)` (cleared by `ed`). -/
theorem family_edge_floor {G Gs Vs T s en ed E : Int} (hG : 0 ≤ G) (hGG : G ≤ Gs)
    (hT : 0 ≤ T) (hP : 0 ≤ polyC Vs Gs T s) (hed : 0 ≤ ed) (es : List (Int × Int))
    (hD : ∀ e ∈ es, polyC e.2 G T s ≤ e.1) (hV : ∀ e ∈ es, Vs ≤ e.2)
    (hdens : en * E ≤ ed * es.length) :
    en * E * polyC Vs Gs T s ≤ ed * sumD es := by
  have hm := member_floor hG hGG hT es hD hV
  have h1 : en * E * polyC Vs Gs T s ≤ ed * es.length * polyC Vs Gs T s :=
    Int.mul_le_mul_of_nonneg_right hdens hP
  have h2 : ed * ((es.length : Int) * polyC Vs Gs T s) ≤ ed * sumD es :=
    Int.mul_le_mul_of_nonneg_left hm hed
  have e : ed * (es.length : Int) * polyC Vs Gs T s =
      ed * ((es.length : Int) * polyC Vs Gs T s) := Int.mul_assoc _ _ _
  omega

/-- Site floor: adding `|E| / |V| >= a* = an/ad` gives
`a* eta* |V| (nu* t - 24 g*^2 t^2) <= total defect` (cleared by `ad ed`). -/
theorem family_site_floor {G Gs Vs T s en ed an ad E Vn : Int} (hG : 0 ≤ G) (hGG : G ≤ Gs)
    (hT : 0 ≤ T) (hP : 0 ≤ polyC Vs Gs T s) (hed : 0 ≤ ed) (hen : 0 ≤ en) (had : 0 ≤ ad)
    (es : List (Int × Int))
    (hD : ∀ e ∈ es, polyC e.2 G T s ≤ e.1) (hV : ∀ e ∈ es, Vs ≤ e.2)
    (hdens : en * E ≤ ed * es.length) (hsite : an * Vn ≤ ad * E) :
    an * en * Vn * polyC Vs Gs T s ≤ ad * ed * sumD es := by
  have hedge := family_edge_floor hG hGG hT hP hed es hD hV hdens
  have hep : 0 ≤ en * polyC Vs Gs T s := Int.mul_nonneg hen hP
  have h1 : an * Vn * (en * polyC Vs Gs T s) ≤ ad * E * (en * polyC Vs Gs T s) :=
    Int.mul_le_mul_of_nonneg_right hsite hep
  have h2 : ad * (en * E * polyC Vs Gs T s) ≤ ad * (ed * sumD es) :=
    Int.mul_le_mul_of_nonneg_left hedge had
  have e1 : an * en * Vn * polyC Vs Gs T s = an * Vn * (en * polyC Vs Gs T s) := by int_ring
  have e2 : ad * E * (en * polyC Vs Gs T s) = ad * (en * E * polyC Vs Gs T s) := by int_ring
  have e3 : ad * ed * sumD es = ad * (ed * sumD es) := Int.mul_assoc _ _ _
  omega

/-- The receipt members meet the premises `(g*, eta*, nu*, a*) = (2, 1/2, 3, 1)`, cleared:
N4 (4 sites, 4 edges, `g = 2`, rates 3, 4) and N6 (6 sites, 9 edges, `g = 3/2`, rates
3, 3, 4, 4, 5, 5): `g <= 2`, `2 * active >= edges`, every rate `>= 3`, `edges >= sites`. -/
theorem receipt_premises :
    (2 ≤ 2 ∧ 1 * 4 ≤ 2 * 2 ∧ (∀ r ∈ [3, 4], (3 : Int) ≤ r) ∧ 1 * 4 ≤ 1 * 4) ∧
    (3 ≤ 2 * 2 ∧ 1 * 9 ≤ 2 * 6 ∧ (∀ r ∈ [3, 3, 4, 4, 5, 5], (3 : Int) ≤ r) ∧ 1 * 6 ≤ 1 * 9) := by
  decide

/-- Window `nu*/(48 g*^2) = 3/(48 * 4) = 1/64`. -/
theorem receipt_window : (3 : Int) * 64 = 48 * (2 * 2) * 1 := by decide

/-- At `t = 1/64` (common denominator `s = 64`, `nu = 192/64`, `g = 128/64`): the polynomial is
`3/128`; the edge floor `eta* poly`, the site floor `a* eta* poly` and the half-slope floor
`a* eta* nu* t / 2` are `3/256`; the N6 member site bound `6 poly / 6` is `3/128`. -/
theorem receipt_floors :
    polyC 192 128 1 64 * 128 = 3 * 64 ^ 4 ∧
    1 * polyC 192 128 1 64 * 256 = 2 * 3 * 64 ^ 4 ∧
    1 * 1 * polyC 192 128 1 64 * 256 = 1 * 2 * 3 * 64 ^ 4 ∧
    (1 * 1 * 3 * 1) * 256 = (1 * 2 * 64 * 2) * 3 ∧
    6 * polyC 192 128 1 64 * 128 = 6 * 3 * 64 ^ 4 := by
  decide

/-- At `t = 1/32`, twice the window `1/64`, the polynomial `nu* t - 24 g*^2 t^2` has its root
`0`, and at `t = 1/16` it is negative: the edge and site floors (hypothesis `hP`) carry content
up to the root, and the half-slope floor needs `t <= 1/64`. -/
theorem receipt_window_edge_zero :
    polyC 96 64 1 32 = 0 ∧ polyC 48 32 1 16 < 0 := by decide

/-! ## Counting constants of Lemma 5.2, Appendix B and section 5.4.1 -/

/-- Counting constants with unit `u` and largest support `k`: first commutator `u`, second
on one site `u (u k)`, on two sites `(2u)(u (k + 1))`, the residual `F''` constant
`c2(ab) + c2(a) + 2 c1^2 + c2(b)`, and the Taylor coefficient `residual / 2`. -/
def countC (u k : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let c1 := u * 1
  let c21 := (u * 1) * (u * (1 + k - 1))
  let c22 := (u * 2) * (u * (2 + k - 1))
  let res := c22 + c21 + 2 * c1 * c1 + c21
  (c1, c21, c22, res, res / 2)

/-- Hamiltonian counting (unit 2, `k_max = 2`): `2, 8, 24, 48` and coefficient `24`. -/
theorem counting_hamiltonian : countC 2 2 = (2, 8, 24, 48, 24) := by decide

/-- Lindblad counting (unit 1, `k_max = 2`): `1, 2, 6, 12` and coefficient `6`. -/
theorem counting_lindblad : countC 1 2 = (1, 2, 6, 12, 6) := by decide

/-- Without jumps `Lambda* = 2 g`, and `6 Lambda*^2 = 24 g^2`. -/
theorem lindblad_recovers_hamiltonian (g : Int) : 6 * ((2 * g) * (2 * g)) = 24 * (g * g) := by
  int_ring

/-! ## Transfer step of section 5.6 (reverse triangle with a pairwise premise) -/

/-- One coordinate `(rho_i, sigma_i, (P rho)_i, (P sigma)_i)`. -/
abbrev Quad := Int × Int × Int × Int

/-- `||rho - sigma||_1`. -/
def srcDist : List Quad → Nat
  | [] => 0
  | q :: qs => (q.1 - q.2.1).natAbs + srcDist qs

/-- `||P rho - P sigma||_1`. -/
def projDist : List Quad → Nat
  | [] => 0
  | q :: qs => (q.2.2.1 - q.2.2.2).natAbs + projDist qs

/-- `C_P(rho) = ||rho - P rho||_1`. -/
def defRho : List Quad → Nat
  | [] => 0
  | q :: qs => (q.1 - q.2.2.1).natAbs + defRho qs

/-- `C_P(sigma) = ||sigma - P sigma||_1`. -/
def defSigma : List Quad → Nat
  | [] => 0
  | q :: qs => (q.2.1 - q.2.2.2).natAbs + defSigma qs

/-- Premise-free reverse triangle: `C_P(sigma) <= C_P(rho) + ||rho - sigma||_1 + ||P rho - P sigma||_1`. -/
theorem reverse_triangle_quad :
    ∀ qs : List Quad, defSigma qs ≤ defRho qs + srcDist qs + projDist qs
  | [] => Nat.le_refl 0
  | q :: qs => by
    have ih := reverse_triangle_quad qs
    simp only [defSigma, defRho, srcDist, projDist]
    omega

/-- Transfer bound with `L = Lnum / Lden`: the pairwise premise
`Lden ||P rho - P sigma||_1 <= Lnum ||rho - sigma||_1` gives
`Lden C_P(sigma) <= Lden C_P(rho) + (Lden + Lnum) ||rho - sigma||_1`. -/
theorem transfer_lower_bound (Lnum Lden : Nat) (qs : List Quad)
    (hL : Lden * projDist qs ≤ Lnum * srcDist qs) :
    Lden * defSigma qs ≤ Lden * defRho qs + (Lden + Lnum) * srcDist qs := by
  have h := Nat.mul_le_mul_left Lden (reverse_triangle_quad qs)
  rw [Nat.mul_add, Nat.mul_add] at h
  rw [Nat.add_mul]
  omega

/-- Receipt E8: `rho = (1, 2)`, `sigma = (1, 0)`, `P = diag(1, 0)`, `L = 1/2`: source distance 2,
projection distance 0, `C_P(rho) = 2`, `C_P(sigma) = 0`, so the bound
`C_P(sigma) - (1 + L) ||rho - sigma||_1` is `-3` (cleared by `Lden = 2`: `0 - 3 * 2 = 2 * (-3)`). -/
theorem transfer_receipt_e8 :
    srcDist [(1, 1, 1, 1), (2, 0, 0, 0)] = 2 ∧ projDist [(1, 1, 1, 1), (2, 0, 0, 0)] = 0 ∧
    defRho [(1, 1, 1, 1), (2, 0, 0, 0)] = 2 ∧ defSigma [(1, 1, 1, 1), (2, 0, 0, 0)] = 0 ∧
    2 * projDist [(1, 1, 1, 1), (2, 0, 0, 0)] ≤ 1 * srcDist [(1, 1, 1, 1), (2, 0, 0, 0)] ∧
    (2 * (defSigma [(1, 1, 1, 1), (2, 0, 0, 0)] : Int) -
      (2 + 1) * (srcDist [(1, 1, 1, 1), (2, 0, 0, 0)] : Int)) = 2 * (-3) := by
  decide

/-- A failed premise with a true conclusion: `P = I` is not `1/2`-Lipschitz on E8's pair,
yet the inequality holds; the certificate is refused on the premise, not the conclusion. -/
theorem transfer_refused_premise_true_conclusion :
    ¬ (2 * projDist [(1, 1, 1, 1), (2, 0, 2, 0)] ≤ 1 * srcDist [(1, 1, 1, 1), (2, 0, 2, 0)]) ∧
    2 * defSigma [(1, 1, 1, 1), (2, 0, 2, 0)] ≤
      2 * defRho [(1, 1, 1, 1), (2, 0, 2, 0)] + (2 + 1) * srcDist [(1, 1, 1, 1), (2, 0, 2, 0)] := by
  decide

/-- The premise is needed: the linear map `P x = 5 x` on `rho = 0`, `sigma = 1` with `L = 0`
fails the premise and the conclusion (`C_P(sigma) = 4 > 0 + 1`). -/
theorem transfer_needs_premise :
    ¬ (1 * projDist [(0, 1, 0, 5)] ≤ 0 * srcDist [(0, 1, 0, 5)]) ∧
    ¬ (1 * defSigma [(0, 1, 0, 5)] ≤ 1 * defRho [(0, 1, 0, 5)] + (1 + 0) * srcDist [(0, 1, 0, 5)]) := by
  decide

/-! ## Projection factor of Proposition 3.B on integer data -/

/-- A 2 x 2 integer matrix `((m00, m01), (m10, m11))`. -/
abbrev M2 := (Int × Int) × (Int × Int)

def m2mul (A B : M2) : M2 :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

def m2app (A : M2) (v : Int × Int) : Int × Int :=
  (A.1.1 * v.1 + A.1.2 * v.2, A.2.1 * v.1 + A.2.2 * v.2)

/-- `T(q) = [[1, 0], [a (1 - q), q]]` with `q` standing for `e^{-t}`. -/
def tMat (a q : Int) : M2 := ((1, 0), (a * (1 - q), q))

/-- The generator `A = [[0, 0], [a, -1]]` (`d/dt T` at `t = 0`, where `dq/dt = -1`). -/
def gen2 (a : Int) : M2 := ((0, 0), (a, -1))

/-- `Pi(x, y) = (x, 0)`. -/
def proj2 (v : Int × Int) : Int × Int := (v.1, 0)

/-- `T(q) = I + (1 - q) A`. -/
theorem tMat_eq_one_add (a q : Int) :
    tMat a q = ((1 + (1 - q) * (gen2 a).1.1, (1 - q) * (gen2 a).1.2),
      ((1 - q) * (gen2 a).2.1, 1 + (1 - q) * (gen2 a).2.2)) := by
  simp only [tMat, gen2, Prod.mk.injEq]
  refine ⟨⟨by int_ring, by int_ring⟩, by int_ring, by int_ring⟩

/-- `A^2 = -A`. -/
theorem gen_sq (a : Int) : m2mul (gen2 a) (gen2 a) = ((0, 0), (-a, 1)) := by
  simp only [m2mul, gen2, Prod.mk.injEq]
  refine ⟨⟨by int_ring, by int_ring⟩, by int_ring, by int_ring⟩

/-- The ambient family is a semigroup in `q`: `T(q1) T(q2) = T(q1 q2)`. -/
theorem t_semigroup (a q1 q2 : Int) : m2mul (tMat a q1) (tMat a q2) = tMat a (q1 * q2) := by
  simp only [m2mul, tMat, Prod.mk.injEq]
  refine ⟨⟨by int_ring, by int_ring⟩, by int_ring, by int_ring⟩

/-- The orbit leaves the slice `y = 0`: `T(q)(x, 0) = (x, a x (1 - q))`, nonzero second
coordinate when `a != 0`, `x != 0` and `q != 1`. -/
theorem orbit_leaves_slice (a q x : Int) (ha : a ≠ 0) (hx : x ≠ 0) (hq : q ≠ 1) :
    m2app (tMat a q) (x, 0) = (x, a * x * (1 - q)) ∧ a * x * (1 - q) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp only [m2app, tMat, Prod.mk.injEq]
    exact ⟨by int_ring, by int_ring⟩
  · exact Int.mul_ne_zero (Int.mul_ne_zero ha hx) (by omega)

/-- The projected family `S(q) = Pi T(q)` restricted to the slice is the identity. -/
theorem projected_identity (a q x : Int) : proj2 (m2app (tMat a q) (x, 0)) = (x, 0) := by
  simp only [proj2, m2app, tMat, Prod.mk.injEq]
  exact ⟨by int_ring, trivial⟩

/-- The projected semigroup defect `S(q1) S(q2) - S(q1 q2)` is computed to be zero on the slice. -/
theorem projected_semigroup_defect_zero (a q1 q2 x : Int) :
    proj2 (m2app (tMat a q1) (proj2 (m2app (tMat a q2) (x, 0)))) =
      proj2 (m2app (tMat a (q1 * q2)) (x, 0)) := by
  rw [projected_identity, projected_identity, projected_identity]

/-- Normal leak `(I - DPi) A (x, 0) = (0, a x)`: nonzero when `a x != 0`. -/
theorem normal_leak (a x : Int) :
    (m2app (gen2 a) (x, 0)).1 - (proj2 (m2app (gen2 a) (x, 0))).1 = 0 ∧
    (m2app (gen2 a) (x, 0)).2 - (proj2 (m2app (gen2 a) (x, 0))).2 = a * x := by
  simp only [m2app, gen2, proj2]
  exact ⟨by int_ring, by int_ring⟩

/-! ## Graph retraction of sections 2.3 and 3 on `Int^3` -/

abbrev P3 := Int × Int × Int

/-- `Pi(x, y, z) = (x, y, x^2)` onto `M = {z = x^2}`. -/
def retract (p : P3) : P3 := (p.1, p.2.1, p.1 * p.1)

/-- A fixed point of the retraction is exactly a point of `M`. -/
theorem retract_fixed_iff (p : P3) : retract p = p ↔ p.2.2 = p.1 * p.1 := by
  obtain ⟨x, y, z⟩ := p
  simp only [retract, Prod.mk.injEq, true_and]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Idempotence, from `retract_fixed_iff` and `retract p ∈ M`. -/
theorem retract_idem (p : P3) : retract (retract p) = retract p :=
  (retract_fixed_iff (retract p)).2 rfl

/-- A 3 x 3 integer matrix as a function on indices `0, 1, 2`. -/
abbrev M3 := Nat → Nat → Int

def m3mul (A B : M3) : M3 := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def m3app (A : M3) (p : P3) : P3 :=
  (A 0 0 * p.1 + A 0 1 * p.2.1 + A 0 2 * p.2.2,
   A 1 0 * p.1 + A 1 1 * p.2.1 + A 1 2 * p.2.2,
   A 2 0 * p.1 + A 2 1 * p.2.1 + A 2 2 * p.2.2)

/-- `DPi` at a point with first coordinate `x`: `[[1,0,0],[0,1,0],[2x,0,0]]`. -/
def dPi (x : Int) : M3
  | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 2 * x | _, _ => 0

/-- The skew generator `A = [[0,0,1],[0,0,0],[-1,0,0]]`. -/
def gen3 : M3
  | 0, 2 => 1 | 2, 0 => -1 | _, _ => 0

def id3 : M3 := fun i j => if i = j then 1 else 0

/-- Quarter turn `R1 = exp((pi/2) A)` and half turn `R2 = exp(pi A)` as integer matrices. -/
def rot1 : M3
  | 0, 2 => 1 | 1, 1 => 1 | 2, 0 => -1 | _, _ => 0

def rot2 : M3
  | 0, 0 => -1 | 1, 1 => 1 | 2, 2 => -1 | _, _ => 0

/-- `DPi(x)` is idempotent for every `x`. -/
theorem tangent_proj_idem (x : Int) : ∀ i < 3, ∀ j < 3, m3mul (dPi x) (dPi x) i j = dPi x i j := by
  intro i hi j hj
  match i, j, hi, hj with
  | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _ | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _
  | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ => simp only [m3mul, dPi] <;> int_ring

/-- `A^T = -A`. -/
theorem gen_skew : ∀ i < 3, ∀ j < 3, gen3 j i = - gen3 i j := by decide

/-- Rodrigues form at quarter turns: `A^3 = -A`, `R1 = I + A + A^2`, `R2 = I + 2 A^2`. -/
theorem rodrigues_quarter_turns :
    (∀ i < 3, ∀ j < 3, m3mul gen3 (m3mul gen3 gen3) i j = - gen3 i j) ∧
    (∀ i < 3, ∀ j < 3, rot1 i j = id3 i j + gen3 i j + m3mul gen3 gen3 i j) ∧
    (∀ i < 3, ∀ j < 3, rot2 i j = id3 i j + 2 * m3mul gen3 gen3 i j) := by
  decide

/-- Projected generator on `M`: `DPi(p) A p = (x^2, 0, 2 x^3)` at `p = (x, y, x^2)`; its chart
part is `B(x, y) = (x^2, 0)`. -/
theorem projected_generator (x y : Int) :
    m3app (dPi x) (m3app gen3 (x, y, x * x)) = (x * x, 0, 2 * x * x * x) := by
  simp only [m3app, dPi, gen3, Prod.mk.injEq]
  exact ⟨by int_ring, by int_ring, by int_ring⟩

/-- First chart component of the projected generator. -/
def chartB (x : Int) : Int := (m3app (dPi x) (m3app gen3 (x, 0, x * x))).1

/-- Exact first difference: `B(x + h) - B(x) = h (2x + h)`; its linear coefficient `2x`
depends on `x` (it is `0` at `x = 0` and `2` at `x = 1`). -/
theorem chart_first_difference (x h : Int) : chartB (x + h) - chartB x = h * (2 * x + h) := by
  simp only [chartB, m3app, dPi, gen3, Int.two_mul]
  int_ring

/-- Exact second difference: `B(x + h) + B(x - h) - 2 B(x) = 2 h^2`. -/
theorem chart_second_difference (x h : Int) :
    chartB (x + h) + chartB (x - h) - 2 * chartB x = 2 * (h * h) := by
  simp only [chartB, m3app, dPi, gen3, Int.two_mul]
  int_ring

/-- The chart field is not affine: no `a, b` give `B(x) = a x + b` for every `x`. -/
theorem chart_not_affine : ¬ ∃ a b : Int, ∀ x, chartB x = a * x + b := by
  intro ⟨a, b, h⟩
  have h2 := chart_second_difference 0 1
  rw [h (0 + 1), h (0 - 1), h 0] at h2
  omega

/-- Midpoint non-affinity defect at `0, 1/2, 1`: `B(1/2) - (B(0) + B(1))/2 = -1/4`. Cleared
with `x = X/2` (`B` is homogeneous of degree 2, so `4 B(X/2) = B(X)`):
`(2 B(1) - (B(0) + B(2))) / 8 = -1/4`. -/
theorem midpoint_defect : (2 * chartB 1 - (chartB 0 + chartB 2)) * 4 = -1 * 8 := by
  decide

/-- `S_{pi/2} = Pi R1` and `S_pi = Pi R2` on `M`. -/
def sQuarter (p : P3) : P3 := retract (m3app rot1 p)
def sHalf (p : P3) : P3 := retract (m3app rot2 p)

/-- On every point `(x, y, x^2)` of `M`, the first coordinate of `S_pi(p) - S_{pi/2} S_{pi/2}(p)`
is `-x - x^4`. -/
theorem quarter_turn_defect_formula (x y : Int) :
    (sHalf (x, y, x * x)).1 - (sQuarter (sQuarter (x, y, x * x))).1 = -x - x * x * (x * x) := by
  simp only [sHalf, sQuarter, retract, m3app, rot1, rot2]
  int_ring

/-- `S_pi(1,0,1) = (-1,0,1)`, `S_{pi/2} S_{pi/2}(1,0,1) = (1,0,1)`: defect `(-2, 0, 0)`. -/
theorem semigroup_defect_instance :
    sHalf (1, 0, 1) = (-1, 0, 1) ∧ sQuarter (sQuarter (1, 0, 1)) = (1, 0, 1) ∧
    (sHalf (1, 0, 1)).1 - (sQuarter (sQuarter (1, 0, 1))).1 = -2 := by
  decide

/-! ## Observer soundness over edge lists (the OPEN item of DER-110) -/

section Soundness

variable {X G H ι : Type}

/-- All-Green on an edge list: every watcher of every listed edge reads zero on that edge's
defect. -/
def EdgeGreen {NG : Gauge G} {NH : Gauge H} (W : ι → List (LinCon NG NH)) (es : List ι)
    (c : ι → G) : Prop :=
  ∀ e ∈ es, ∀ w ∈ W e, w.toFun (c e) = NH.zero

/-- Soundness of a difference map `D` for the watchers `W` on the edges `es`: All-Green
forces the defect mass `I = sum over es of nu (D x e)` to be zero. -/
def Sound (NG : Gauge G) {NH : Gauge H} (W : ι → List (LinCon NG NH)) (es : List ι)
    (D : X → ι → G) : Prop :=
  ∀ x, EdgeGreen W es (D x) → sumNu NG (es.map (D x)) = 0

/-- Soundness criterion: All-Green forces zero mass iff the image of `D` meets the product of
the per-edge joint kernels only in zero. -/
theorem sound_iff_meet_trivial (NG : Gauge G) {NH : Gauge H} (W : ι → List (LinCon NG NH))
    (es : List ι) (D : X → ι → G) :
    Sound NG W es D ↔
      ∀ x, (∀ e ∈ es, inJointKer (W e) (D x e)) → ∀ e ∈ es, D x e = NG.zero := by
  constructor
  · intro hs x hk e he
    have hm := hs x (fun e' he' w hw => hk e' he' w hw)
    exact (sumNu_zero_iff NG _).1 hm (D x e) (List.mem_map.2 ⟨e, he, rfl⟩)
  · intro hm x hg
    refine (sumNu_zero_iff NG _).2 ?_
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact hm x (fun e' he' w hw => hg e' he' w hw) e he

/-- Trivial joint kernels on every listed edge suffice for soundness. -/
theorem sound_of_trivial_kernels (NG : Gauge G) {NH : Gauge H} (W : ι → List (LinCon NG NH))
    (es : List ι) (D : X → ι → G)
    (htriv : ∀ e ∈ es, ∀ y, inJointKer (W e) y → y = NG.zero) : Sound NG W es D :=
  (sound_iff_meet_trivial NG W es D).2 fun x hk e he => htriv e he (D x e) (hk e he)

/-- An unsoundness witness: an All-Green section with a nonzero defect on a listed edge. -/
theorem unsound_of_witness (NG : Gauge G) {NH : Gauge H} (W : ι → List (LinCon NG NH))
    (es : List ι) (D : X → ι → G) (x : X) (hg : EdgeGreen W es (D x)) (e : ι) (he : e ∈ es)
    (hne : D x e ≠ NG.zero) : ¬ Sound NG W es D := fun hs =>
  hne ((sound_iff_meet_trivial NG W es D).1 hs x (fun e' he' w hw => hg e' he' w hw) e he)

/-- A difference operation with a zero: `a - a = 0` and `a - b = 0 -> a = b`. -/
structure DiffOps (A : Type) (z : A) where
  sub : A → A → A
  sub_self : ∀ a, sub a a = z
  eq_of_sub : ∀ a b, sub a b = z → a = b

/-- With an additive `D` and additive watchers, soundness is the statement that the
watchers separate any two sections whose listed defects differ. -/
theorem sound_iff_separating (NG : Gauge G) {NH : Gauge H} (W : ι → List (LinCon NG NH))
    (es : List ι) (D : X → ι → G) (subX : X → X → X) (SG : DiffOps G NG.zero)
    (SH : DiffOps H NH.zero)
    (hD : ∀ x x' e, D (subX x x') e = SG.sub (D x e) (D x' e))
    (hW : ∀ e ∈ es, ∀ w ∈ W e, ∀ a b, w.toFun (SG.sub a b) = SH.sub (w.toFun a) (w.toFun b)) :
    Sound NG W es D ↔
      ∀ x x', (∀ e ∈ es, ∀ w ∈ W e, w.toFun (D x e) = w.toFun (D x' e)) →
        ∀ e ∈ es, D x e = D x' e := by
  have hz : ∀ e ∈ es, ∀ w ∈ W e, w.toFun NG.zero = NH.zero := by
    intro e he w hw
    have h := hW e he w hw NG.zero NG.zero
    rw [SG.sub_self, SH.sub_self] at h
    exact h
  rw [sound_iff_meet_trivial]
  constructor
  · intro hs x x' hsep e he
    apply SG.eq_of_sub
    rw [← hD]
    apply hs (subX x x') _ e he
    intro e' he' w hw
    rw [hD, hW e' he' w hw, hsep e' he' w hw, SH.sub_self]
  · intro hsep x hk e he
    have hxx : ∀ e', D (subX x x) e' = NG.zero := fun e' => by rw [hD, SG.sub_self]
    have := hsep x (subX x x) (fun e' he' w hw => by rw [hxx, hz e' he' w hw]; exact hk e' he' w hw)
      e he
    rw [this, hxx]

end Soundness

/-! ### The coupled carrier of Proposition 7.4.7-B on `Int x Int` -/

/-- Sections: values at the node `x` and at `u1`, `u2`. -/
abbrev CSec := V × V × V

/-- Both restrictions are zero, so the defect on either edge `x -> u_i` is `-s(x)`. -/
def coupledD (s : CSec) (_e : Nat) : V := vneg s.1

/-- Edge 0 is read by the second-coordinate watcher, edge 1 by the first-coordinate watcher. -/
def coupledW : Nat → List (LinCon vGauge zGauge)
  | 0 => [coord2]
  | 1 => [coord]
  | _ => []

def coupledEdges : List Nat := [0, 1]

/-- Every listed edge has a watcher. -/
theorem coupled_full_coverage : ∀ e ∈ coupledEdges, coupledW e ≠ [] := by decide

/-- Every listed edge has a nonzero element in its joint kernel. -/
theorem coupled_kernels_nontrivial :
    ∀ e ∈ coupledEdges, ∃ y : V, y ≠ vzero ∧ inJointKer (coupledW e) y := by
  intro e he
  have h : e = 0 ∨ e = 1 := by simpa [coupledEdges] using he
  rcases h with rfl | rfl
  · refine ⟨(1, 0), by decide, ?_⟩
    intro w hw
    have : w = coord2 := by simpa [coupledW] using hw
    subst this; rfl
  · refine ⟨(0, 1), by decide, ?_⟩
    intro w hw
    have : w = coord := by simpa [coupledW] using hw
    subst this; rfl

/-- Yet All-Green forces zero mass for every section: the coupled carrier is sound. -/
theorem coupled_sound : Sound vGauge coupledW coupledEdges coupledD := by
  rw [sound_iff_meet_trivial]
  intro s hk e _
  have h0 := hk 0 (by decide) coord2 (List.Mem.head _)
  have h1 := hk 1 (by decide) coord (List.Mem.head _)
  obtain ⟨⟨a, b⟩, _, _⟩ := s
  simp only [coupledD, vneg, coord, coord2, zGauge] at h0 h1
  show vneg (a, b) = vzero
  simp only [vneg, vzero, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

/-- The red instance `s(x) = (1, 2)`: mass 6 and not All-Green. -/
theorem coupled_red_instance :
    sumNu vGauge (coupledEdges.map (coupledD (((1 : Int), (2 : Int)), vzero, vzero))) = 6 ∧
    ¬ EdgeGreen coupledW coupledEdges (coupledD (((1 : Int), (2 : Int)), vzero, vzero)) := by
  refine ⟨by decide, fun h => ?_⟩
  have := h 1 (by decide) coord (List.Mem.head _)
  revert this; decide

/-- The three-patch section of ObserverVisibility is an unsoundness witness for the
first-coordinate watcher on every edge. -/
theorem three_patch_unsound :
    ¬ Sound vGauge (fun _ : Nat × Nat => [coord]) patch3_edges (fun s e => cob s e) := by
  apply unsound_of_witness vGauge _ patch3_edges _ patch3_s
  · intro e he w hw
    have : w = coord := by simpa using hw
    subst this
    show coord.toFun (cob patch3_s e) = zGauge.zero
    rw [three_patch_cob e he]; rfl
  · exact (List.Mem.head _ : ((3 : Nat), (0 : Nat)) ∈ patch3_edges)
  · rw [three_patch_cob (3, 0) (List.Mem.head _)]; decide

/-! ### Quotient witness of section 7.4.12 -/

/-- `d0 alpha` for `d0 = [[0,0,-1],[0,0,-1]]` on the node basis `(u1, u2, x)`. -/
def d0app (a : Int × Int × Int) : Int × Int := (-a.2.2, -a.2.2)

/-- `omega = (1, -1)` is not in the image of `d0` over the rationals (cleared: `q omega` is not
`d0 a` for any integer `a` and `q > 0`). -/
theorem quotient_not_exact (q : Int) (hq : 0 < q) (a : Int × Int × Int) : d0app a ≠ (q, -q) := by
  simp only [d0app, ne_eq, Prod.mk.injEq]
  omega

/-- Repair mass at least 2: for rational `alpha = a / q` with `q > 0`, `||omega - d0 alpha||_1 >= 2`
(cleared by `q`; the integer inequality holds for every `q`). -/
theorem quotient_mass_ge_two (q : Int) (a : Int × Int × Int) :
    2 * q ≤ ((q - (d0app a).1).natAbs : Int) + ((-q - (d0app a).2).natAbs : Int) := by
  simp only [d0app]
  omega

/-- Attained at `alpha = 0`. -/
theorem quotient_mass_attained :
    ((1 - (d0app (0, 0, 0)).1).natAbs : Int) + ((-1 - (d0app (0, 0, 0)).2).natAbs : Int) = 2 := by
  decide

/-! ## Path separation floor (matrices as lists of integer columns) -/

/-- `l . c`, truncated to the shorter list. -/
def dotL : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

/-- `||v||_1`. -/
def l1 : List Int → Nat
  | [] => 0
  | a :: as => a.natAbs + l1 as

/-- `||v||_inf`. -/
def maxAbs : List Int → Nat
  | [] => 0
  | a :: as => max a.natAbs (maxAbs as)

/-- `l^T K d = sum_j d_j (l . K_j)` for `K` given by its columns. -/
def pairC (l : List Int) : List (List Int) → List Int → Int
  | c :: cs, x :: xs => x * dotL l c + pairC l cs xs
  | _, _ => 0

/-- Induced l1 norm: the largest column l1 norm. -/
def colMax : List (List Int) → Nat
  | [] => 0
  | c :: cs => max (l1 c) (colMax cs)

/-- Entrywise l1 norm: the sum of the column l1 norms. -/
def entryL1 : List (List Int) → Nat
  | [] => 0
  | c :: cs => l1 c + entryL1 cs

/-- Entrywise maximum absolute value. -/
def entryMax : List (List Int) → Nat
  | [] => 0
  | c :: cs => max (maxAbs c) (entryMax cs)

/-- Columnwise `B - R`. -/
def colSub (B R : List (List Int)) : List (List Int) :=
  List.zipWith (List.zipWith (· - ·)) B R

theorem le_maxAbs_of_mem : ∀ {l : List Int} {a : Int}, a ∈ l → a.natAbs ≤ maxAbs l
  | _ :: _, _, List.Mem.head _ => Nat.le_max_left _ _
  | _ :: _, _, List.Mem.tail _ h => Nat.le_trans (le_maxAbs_of_mem h) (Nat.le_max_right _ _)

theorem dot_bound (M : Nat) : ∀ (l c : List Int), (∀ a ∈ l, a.natAbs ≤ M) →
    (dotL l c).natAbs ≤ M * l1 c
  | [], _, _ => by simp [dotL]
  | _ :: _, [], _ => by simp [dotL]
  | a :: as, b :: bs, h => by
    have ih := dot_bound M as bs (fun x hx => h x (List.Mem.tail _ hx))
    have ha := h a (List.Mem.head _)
    have hab : (a * b).natAbs ≤ M * b.natAbs := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ ha
    have hle : l1 bs ≤ l1 (b :: bs) := by simp only [l1]; omega
    simp only [dotL, l1, Nat.mul_add]
    omega

/-- `|l^T K d| <= ||l||_inf ||d||_1 max_j ||K_j||_1`. -/
theorem pair_induced_bound (l : List Int) : ∀ (K : List (List Int)) (d : List Int),
    (pairC l K d).natAbs ≤ maxAbs l * (l1 d * colMax K)
  | [], _ => by simp [pairC]
  | _ :: _, [] => by simp [pairC]
  | c :: cs, x :: xs => by
    have ih := pair_induced_bound l cs xs
    have hc := dot_bound (maxAbs l) l c (fun a ha => le_maxAbs_of_mem ha)
    have h1 : (x * dotL l c).natAbs ≤ x.natAbs * (maxAbs l * colMax (c :: cs)) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_trans hc
        (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))
    have h2 : maxAbs l * (l1 xs * colMax cs) ≤ maxAbs l * (l1 xs * colMax (c :: cs)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
    have e : maxAbs l * (l1 (x :: xs) * colMax (c :: cs)) =
        x.natAbs * (maxAbs l * colMax (c :: cs)) + maxAbs l * (l1 xs * colMax (c :: cs)) := by
      simp only [l1, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]
    rw [e]
    simp only [pairC]
    omega

/-- `|l^T K d| <= ||l||_inf ||d||_inf sum_j ||K_j||_1`. -/
theorem pair_entry_bound (l : List Int) : ∀ (K : List (List Int)) (d : List Int),
    (pairC l K d).natAbs ≤ maxAbs l * (maxAbs d * entryL1 K)
  | [], _ => by simp [pairC]
  | _ :: _, [] => by simp [pairC]
  | c :: cs, x :: xs => by
    have ih := pair_entry_bound l cs xs
    have hc := dot_bound (maxAbs l) l c (fun a ha => le_maxAbs_of_mem ha)
    have h1 : (x * dotL l c).natAbs ≤ maxAbs (x :: xs) * (maxAbs l * l1 c) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (Nat.le_max_left _ _) hc
    have h2 : maxAbs l * (maxAbs xs * entryL1 cs) ≤ maxAbs l * (maxAbs (x :: xs) * entryL1 cs) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    have e : maxAbs l * (maxAbs (x :: xs) * entryL1 (c :: cs)) =
        maxAbs (x :: xs) * (maxAbs l * l1 c) + maxAbs l * (maxAbs (x :: xs) * entryL1 cs) := by
      simp only [entryL1, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]
    rw [e]
    simp only [pairC]
    omega

theorem dot_sub : ∀ (l b r : List Int), b.length = r.length →
    dotL l (List.zipWith (· - ·) b r) = dotL l b - dotL l r
  | [], _, _, _ => by simp [dotL]
  | _ :: _, [], [], _ => by simp [dotL]
  | _ :: _, [], _ :: _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h
  | a :: as, b :: bs, r :: rs, h => by
    have ih := dot_sub as bs rs (Nat.succ.inj h)
    simp only [List.zipWith_cons_cons, dotL, ih]
    int_ring

/-- `B` and `R` have the same number of columns and matching column lengths. -/
def ShapeMatch : List (List Int) → List (List Int) → Prop
  | [], [] => True
  | b :: bs, r :: rs => b.length = r.length ∧ ShapeMatch bs rs
  | _, _ => False

/-- `l^T (B - R) d = l^T B d - l^T R d` when the columns of `B` and `R` match in shape. -/
theorem pair_colSub (l : List Int) : ∀ (B R : List (List Int)) (d : List Int),
    ShapeMatch B R → pairC l (colSub B R) d = pairC l B d - pairC l R d
  | [], [], _, _ => by simp [colSub, pairC]
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, [], _ => by simp [colSub, pairC]
  | b :: bs, r :: rs, x :: xs, ⟨hbr, hrest⟩ => by
    have ih := pair_colSub l bs rs xs hrest
    simp only [colSub, List.zipWith_cons_cons, pairC] at ih ⊢
    rw [ih, dot_sub l b r hbr]
    int_ring

/-- Path separation floor: if `l^T R d = 0` (implied by `R d = 0`) and `eta <= |l^T B d|`, the
curvature `K = B - R` has induced l1 norm with `eta <= ||l||_inf ||d||_1 ||K||` and entrywise
l1 norm with `eta <= ||l||_inf ||d||_inf ||K||_entry` (the floors `eta / (...)`, cleared). -/
theorem path_separation_floor (l d : List Int) (B R : List (List Int)) (eta : Nat)
    (hshape : ShapeMatch B R)
    (hR : pairC l R d = 0) (hsep : eta ≤ (pairC l B d).natAbs) :
    eta ≤ maxAbs l * (l1 d * colMax (colSub B R)) ∧
      eta ≤ maxAbs l * (maxAbs d * entryL1 (colSub B R)) := by
  have hK : pairC l (colSub B R) d = pairC l B d := by
    rw [pair_colSub l B R d hshape, hR, Int.sub_zero]
  exact ⟨Nat.le_trans hsep (hK ▸ pair_induced_bound l _ d),
    Nat.le_trans hsep (hK ▸ pair_entry_bound l _ d)⟩

/-- The 2 x 3 fixture of the source: `B = [[2,-1,0],[0,3,1]]` (columns `(2,0), (-1,3), (0,1)`),
`R = 0`, `d = (1,-2,1)`, `l = (2,-1)`: margin `l^T B d = 13`, `||l||_inf = 2`, `||d||_1 = 4`,
`||d||_inf = 2`, induced norm 4, entrywise l1 norm 7, so `13 <= 32` and `13 <= 28`. -/
theorem separation_2x3 :
    pairC [2, -1] [[2, 0], [-1, 3], [0, 1]] [1, -2, 1] = 13 ∧
    pairC [2, -1] [[0, 0], [0, 0], [0, 0]] [1, -2, 1] = 0 ∧
    colMax (colSub [[2, 0], [-1, 3], [0, 1]] [[0, 0], [0, 0], [0, 0]]) = 4 ∧
    entryL1 (colSub [[2, 0], [-1, 3], [0, 1]] [[0, 0], [0, 0], [0, 0]]) = 7 ∧
    maxAbs [2, -1] * (l1 [1, -2, 1] * 4) = 32 ∧ maxAbs [2, -1] * (maxAbs [1, -2, 1] * 7) = 28 := by
  decide

/-- Sharpness on the scalar path `B = [7]`, `R = [0]`, `d = 2`, `l = 3`: the margin `42` equals
both floors' cleared form `||l||_inf ||d|| ||K|| = 3 * 2 * 7`. -/
theorem separation_sharp :
    (pairC [3] [[7]] [2]).natAbs = 42 ∧
    maxAbs [3] * (l1 [2] * colMax (colSub [[7]] [[0]])) = 42 ∧
    maxAbs [3] * (maxAbs [2] * entryL1 (colSub [[7]] [[0]])) = 42 := by
  decide

/-- The entrywise maximum does not carry the floor: `K = [1, 1]` (one row), `d = (1, 1)`,
`l = (1)` give `l^T K d = 2 > 1 = ||l||_inf ||d||_inf max |K_ij|`. -/
theorem entry_max_floor_fails :
    (pairC [1] [[1], [1]] [1, 1]).natAbs = 2 ∧
    maxAbs [1] * (maxAbs [1, 1] * entryMax [[1], [1]]) = 1 := by
  decide

/-- The projection `P = [[1/2,1/2,0],[1/2,1/2,0],[0,0,1]]`, scaled by 2. -/
def p2 : M3
  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 2 => 2 | _, _ => 0

/-- Zero curvature, lost question: `(2P)(2P) = 2 (2P)`, so `P P - P = 0`; `P` has nonnegative
columns summing to 1 (`2` after scaling); `P (e1 - e2) = 0` while the question `e1` reads
`1` on `e1 - e2`. -/
theorem zero_curvature_question_loss :
    (∀ i < 3, ∀ j < 3, m3mul p2 p2 i j = 2 * p2 i j) ∧
    (∀ i < 3, ∀ j < 3, 0 ≤ p2 i j) ∧ (∀ j < 3, p2 0 j + p2 1 j + p2 2 j = 2) ∧
    m3app p2 (1 - 0, 0 - 1, 0 - 0) = (0, 0, 0) ∧ dotL [1, 0, 0] [1 - 0, 0 - 1, 0 - 0] = 1 := by
  decide

end WitnessedDifference.Po000ProjectionCountermodels
