import WitnessedDifference.ProposalAdmissionBridge
import WitnessedDifference.PhaseMultiplicity
import WitnessedDifference.CycleL1Minimum

/-!
# Relative phase as a witness: three readouts decode it, one L1 quotient cost does not

Source: new statements, written for the slice "P1" of the research package
"Three action principles, one witness?" (2026-11-11). Nothing is copied from a legacy
repository. The statements are built on existing declarations of this repository:
`ProposalAdmissionBridge.FactorsOnImage` and
`ProposalAdmissionBridge.equal_report_opposite_decision_no_decoder`,
`PhaseMultiplicity.weights`, `PhaseMultiplicity.mix`, `PhaseMultiplicity.sign_pair`,
the carrier `GaussianIntQuantumReadout.GaussianInt` with `gmul`, `gconj`, `gi`, and
`CycleL1Minimum.hol`, `cost`, `pot`, `cycle_unit_minimum` with `Obstruction.qabs`.
Prior statements of two of the facts, cited and not imported:
theory_of_finite_quantum_mechanics at revision
fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d, file `lean4/DerivationDagQMClosure.lean`,
`ds_qm063_holonomy_coherent_intensity_and_gauge_invariance` (an interference law) and
`ds_qm060_061_phase_fiber_and_interference_non_descent` (two-path non-descent).

Layer: the two-path statements are formal distinctions (identities over `Int` and missing
or existing decoders). The three-edge bounds are a structural obstruction over a stated
comparison class. Nothing here is an operational specification or a performed witnessing,
and nothing is a statement about a physical system, a continuum equation or an experiment.
The quotient cost is not called an action.

Content.

Two alternatives with Gaussian-integer amplitudes `z1`, `z2` (a pair `p`). Three integer
readouts: the existing sector `weights p = (|z1|^2, |z2|^2)`, the existing
`mix p = |z1 + z2|^2`, and the new `quad p = |z1 + i z2|^2` (`mix` after a quarter turn of
the second amplitude). The relative phase data are the two components of `conj z1 * z2`,
`relCos` and `relSin`.
* `weights_do_not_determine_mix`: no decoder from the weights to `mix` (data: the existing
  `sign_pair`).
* `weights_and_mix_do_not_determine_quad`: no decoder from weights and `mix` to `quad`
  (data: `(3 + 4i, 5)` and `(3 - 4i, 5)`, equal weights `(25, 25)`, equal `mix` `80`,
  `quad` `90` and `10`).
* `interference_law`, `quadrature_law`: `mix = w1 + w2 + 2 relCos` and
  `quad = w1 + w2 - 2 relSin`, for every pair.
* `three_readouts_decode_relative_phase`: a decoder from `(weights, mix, quad)` to
  `(2 relCos, 2 relSin)` exists. It returns twice each component and uses no division.
  With the two laws, `(weights, mix, quad)` and `(weights, 2 relCos, 2 relSin)` determine
  each other. Nothing is stated about what the three readouts leave open about the pair
  itself.

One cycle. Two parallel edges with claims `x1`, `x2` are the 2-cycle with claims
`x1`, `-x2` (the second edge is traversed backwards).
* `two_cycle_hol`: its holonomy is `x1 - x2`.
* `two_edge_minimum`: the unit-weight repair cost has minimum `|x1 - x2|`, an instance of
  the existing `cycle_unit_minimum` at `k = 2`. The minimum is even in `x1 - x2`. Read
  with `x1 - x2` as a relative phase, an even function does not carry the sign that
  `relSin` carries; that comparison is a reading, because the module has no map from
  claims to amplitudes.

Two independent cycles. Three parallel edges between two vertices, with phases in units
of a sixth of a turn. A repair is one integer `a` (the potential difference of the two
vertices); a lift adds a whole number of turns (`6 * n`) to an edge.
* `three_edge_phi_A`, `three_edge_phi_B`: for the phase triples `(0, 0, 2)` and
  `(0, 1, 2)`, every repair of every lift costs at least `2`, and `2` is attained.
* `sixthRoot_table`: the table `sixthRoot` has period `6`, is the list of powers of its
  entry `1` under `eMul`, has `sixthRoot 3 = -1`, and every entry has norm `1`. So the
  intensity below depends on a phase only through its residue modulo a whole turn, which
  is why lifts do not enter it.
* `three_path_intensities`: the unnormalised intensities `|u1 + u2 + u3|^2` of the two
  triples are `3` and `4`.
* `equal_cost_different_intensity`: the two triples have the same minimum cost `2` and
  different intensities. The minimum is taken over all whole-turn lifts and all repairs
  together. The statement does not compare the triples lift by lift, and lift by lift
  the minima over `a` can differ: with the first phase lifted by one turn the labels are
  `(6, 0, 2)` and `(6, 1, 2)`, with minima `6` and `5` (finite check, not a theorem
  here).

Task, comparison class and cost measure of the lower bounds. Task: minimise the sum of
the absolute edge residuals over the admitted repairs and lifts. The residuals all reach
zero only when the claims agree (equal labels on two edges, equal phases modulo `6` on
three); otherwise the minimum is positive. Comparison class: every `Int` potential
difference `a` and every lift of each phase by a multiple of `6` (three parallel edges),
or every `Int` potential on the 2-cycle (two parallel edges). Cost measure: the
unweighted sum of the absolute residuals.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `S5_additive_cost_target`: the cost measure is the additive sum of absolute residuals.
* Chosen carriers: `GaussianInt` pairs for two alternatives; Eisenstein integers
  `a + b w` with `w` a primitive cube root of unity, as pairs `Int × Int` with norm
  `a^2 - a b + b^2`, for three alternatives at sixth roots of unity.
* Chosen readouts: `weights` and `mix` (existing), `quad` (defined here).
* Supplied data: the pairs `(1, 1)`, `(1, -1)` (existing `sign_pair`), `(3 + 4i, 5)`,
  `(3 - 4i, 5)`, and the phase triples `(0, 0, 2)`, `(0, 1, 2)`. They are given, not
  derived.
* Imported reading, not derived here: that amplitudes of alternatives add and that a
  readout is a squared modulus. The module states integer identities; the reading is in
  `docs/wdp_relative_phase_witness.md`.

Not carried: any statement for angles outside the finite grids; that rational or real
potentials do no better than `Int` potentials (the minimum of a sum of absolute values of
integers is attained at an integer median; stated here, not formalised); that the cost
together with one orientation bit determines the class on one cycle (a written argument
in the research package); graphs other than two or three parallel edges; a map between
the amplitude carriers and the integer claims of the cycle statements, and a common
relative-holonomy space through which the readouts and the cost both factor (the study
reads cycle holonomy as that common datum; this module does not construct it); the closed
form `N` minus the largest cyclic gap for the three-edge minimum (finite check at orders
6 and 12 only); a decoder to `(relCos, relSin)` without the factor 2; what the three
readouts leave open about the pair.
-/

namespace WitnessedDifference.RelativePhaseWitness

open WitnessedDifference.ProposalAdmissionBridge
open WitnessedDifference.GaussianIntQuantumReadout
open WitnessedDifference.PhaseMultiplicity
open WitnessedDifference.Obstruction
open WitnessedDifference.CycleL1Minimum

/-! ## Two alternatives on the existing Gaussian-integer carrier -/

/-- The existing pair `sign_pair` read as a missing decoder: equal sector weights,
different `mix`. -/
theorem weights_do_not_determine_mix : ¬ FactorsOnImage weights mix :=
  equal_report_opposite_decision_no_decoder weights mix (gone, gone) (gone, gneg gone)
    sign_pair.1 (by decide)

/-- Quadrature readout: the existing `mix` after a quarter turn of the second amplitude. -/
def quad (p : GaussianInt × GaussianInt) : Int := mix (p.1, gmul gi p.2)

/-- Sector weights together with `mix` do not determine the quadrature readout. -/
theorem weights_and_mix_do_not_determine_quad :
    ¬ FactorsOnImage (fun p => (weights p, mix p)) quad :=
  equal_report_opposite_decision_no_decoder _ quad
    (⟨3, 4⟩, ⟨5, 0⟩) (⟨3, -4⟩, ⟨5, 0⟩) (by decide) (by decide)

/-- Integer polynomial normalisation used by the two laws below. -/
macro "rpw_poly" : tactic =>
  `(tactic| ((try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]); try omega))

/-- First component of `conj z1 * z2`. -/
def relCos (p : GaussianInt × GaussianInt) : Int := (gmul (gconj p.1) p.2).re

/-- Second component of `conj z1 * z2`. -/
def relSin (p : GaussianInt × GaussianInt) : Int := (gmul (gconj p.1) p.2).im

/-- `|z1 + z2|^2 = |z1|^2 + |z2|^2 + 2 Re(conj z1 * z2)`. -/
theorem interference_law (p : GaussianInt × GaussianInt) :
    mix p = (weights p).1 + (weights p).2 + 2 * relCos p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [mix, weights, relCos, gnorm, gadd, gmul, gconj]
  have h1 : (a + c) * (a + c) = a * a + (a * c + a * c) + c * c := by rpw_poly
  have h2 : (b + d) * (b + d) = b * b + (b * d + b * d) + d * d := by rpw_poly
  have h3 : -b * d = -(b * d) := Int.neg_mul b d
  omega

/-- `|z1 + i z2|^2 = |z1|^2 + |z2|^2 - 2 Im(conj z1 * z2)`. -/
theorem quadrature_law (p : GaussianInt × GaussianInt) :
    quad p = (weights p).1 + (weights p).2 - 2 * relSin p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [quad, mix, weights, relSin, gnorm, gadd, gmul, gconj, gi,
    Int.zero_mul, Int.one_mul, Int.zero_sub, Int.zero_add]
  have h1 : (a + -d) * (a + -d) = a * a - (a * d + a * d) + d * d := by rpw_poly
  have h2 : (b + c) * (b + c) = b * b + (b * c + b * c) + c * c := by rpw_poly
  have h3 : -b * c = -(b * c) := Int.neg_mul b c
  omega

/-- Sector weights, `mix` and `quad` together decode twice each relative phase component
(the decoder uses no division). -/
theorem three_readouts_decode_relative_phase :
    FactorsOnImage (fun p => (weights p, mix p, quad p))
      (fun p => (2 * relCos p, 2 * relSin p)) := by
  refine ⟨fun r => (r.val.2.1 - r.val.1.1 - r.val.1.2, r.val.1.1 + r.val.1.2 - r.val.2.2), ?_⟩
  intro p
  have h1 := interference_law p
  have h2 := quadrature_law p
  show ((mix p - (weights p).1 - (weights p).2,
         (weights p).1 + (weights p).2 - quad p) : Int × Int) =
       (2 * relCos p, 2 * relSin p)
  apply Prod.ext <;> simp only <;> omega

/-! ## One cycle: two parallel edges as the 2-cycle of `CycleL1Minimum` -/

/-- Holonomy of the 2-cycle with claims `x1`, `-x2`. -/
theorem two_cycle_hol (x1 x2 : Int) : hol 2 (pot [x1, -x2]) = x1 - x2 := by
  show x1 + (-x2 + 0) = x1 - x2
  omega

/-- The unit-weight repair cost of two parallel edges with claims `x1`, `x2` has minimum
`|x1 - x2|` over all `Int` potentials: the existing `cycle_unit_minimum` at `k = 2`. -/
theorem two_edge_minimum (x1 x2 : Int) :
    (∀ u, qabs (x1 - x2) ≤ cost 2 (fun _ => 1) (pot [x1, -x2]) u) ∧
      ∃ u, cost 2 (fun _ => 1) (pot [x1, -x2]) u = qabs (x1 - x2) :=
  two_cycle_hol x1 x2 ▸ cycle_unit_minimum 2 (pot [x1, -x2])

/-! ## Two independent cycles: three parallel edges -/

/-- Unweighted repair cost of three parallel edges with claims `x1`, `x2`, `x3` under the
potential difference `a`. -/
def threeEdgeCost (x1 x2 x3 a : Int) : Int := qabs (x1 - a) + qabs (x2 - a) + qabs (x3 - a)

/-- Phases `(0, 0, 2)` in sixths of a turn: every repair of every lift costs at least `2`,
and `2` is attained. -/
theorem three_edge_phi_A :
    (∀ n1 n2 n3 a : Int, 2 ≤ threeEdgeCost (0 + 6 * n1) (0 + 6 * n2) (2 + 6 * n3) a) ∧
    threeEdgeCost 0 0 2 0 = 2 := by
  refine ⟨?_, by decide⟩
  intro n1 n2 n3 a
  unfold threeEdgeCost qabs
  split <;> split <;> split <;> omega

/-- Phases `(0, 1, 2)` in sixths of a turn: every repair of every lift costs at least `2`,
and `2` is attained. -/
theorem three_edge_phi_B :
    (∀ n1 n2 n3 a : Int, 2 ≤ threeEdgeCost (0 + 6 * n1) (1 + 6 * n2) (2 + 6 * n3) a) ∧
    threeEdgeCost 0 1 2 1 = 2 := by
  refine ⟨?_, by decide⟩
  intro n1 n2 n3 a
  unfold threeEdgeCost qabs
  split <;> split <;> split <;> omega

/-- Eisenstein integers `a + b w`, `w` a primitive cube root of unity, as integer pairs. -/
abbrev Eis := Int × Int

/-- Norm `a^2 - a b + b^2`. -/
def eNorm (z : Eis) : Int := z.1 * z.1 - z.1 * z.2 + z.2 * z.2

/-- Sum. -/
def eAdd (z w : Eis) : Eis := (z.1 + w.1, z.2 + w.2)

/-- Product, with `w^2 = -1 - w`. -/
def eMul (z w : Eis) : Eis := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)

/-- The sixth roots of unity, indexed by sixths of a turn. -/
def sixthRoot (k : Nat) : Eis :=
  match k % 6 with
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (-1, 0)
  | 4 => (-1, -1)
  | _ => (0, -1)

/-- The table has period `6`, lists the powers of its entry `1`, reaches `-1` at `3`, and
every entry has norm `1`. -/
theorem sixthRoot_table :
    (∀ k, sixthRoot (k + 6) = sixthRoot k) ∧
    (∀ k, k < 6 → sixthRoot (k + 1) = eMul (sixthRoot 1) (sixthRoot k)) ∧
    sixthRoot 3 = (-1, 0) ∧
    (∀ k, k < 6 → eNorm (sixthRoot k) = 1) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro k
  unfold sixthRoot
  rw [Nat.add_mod_right]

/-- Unnormalised intensity of three unit amplitudes with phases `k` sixths of a turn. -/
def intensity3 (k : Nat × Nat × Nat) : Int :=
  eNorm (eAdd (eAdd (sixthRoot k.1) (sixthRoot k.2.1)) (sixthRoot k.2.2))

/-- The two phase triples have intensities `3` and `4`. -/
theorem three_path_intensities : intensity3 (0, 0, 2) = 3 ∧ intensity3 (0, 1, 2) = 4 := by
  decide

/-- Two phase triples on three parallel edges with the same minimum repair cost and
different intensities. The minimum is over all lifts by whole turns and all repairs
together (`2` for both); the statement does not compare the triples lift by lift. -/
theorem equal_cost_different_intensity :
    (∀ n1 n2 n3 a : Int,
        2 ≤ threeEdgeCost (0 + 6 * n1) (0 + 6 * n2) (2 + 6 * n3) a ∧
        2 ≤ threeEdgeCost (0 + 6 * n1) (1 + 6 * n2) (2 + 6 * n3) a) ∧
    threeEdgeCost 0 0 2 0 = 2 ∧ threeEdgeCost 0 1 2 1 = 2 ∧
    intensity3 (0, 0, 2) ≠ intensity3 (0, 1, 2) :=
  ⟨fun n1 n2 n3 a => ⟨three_edge_phi_A.1 n1 n2 n3 a, three_edge_phi_B.1 n1 n2 n3 a⟩,
   three_edge_phi_A.2, three_edge_phi_B.2, by decide⟩

end WitnessedDifference.RelativePhaseWitness
