import projection_obstruction.dual_witness.GeneralCertificate

/-!
# Countermodels to weakened dual-witness certificate checks

Sources (read-only legacy). PFP (github.com/dbccpage/proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`:
* `ops/research_papers/domain/coda/dual_witness.py` (`ExactDualWitnessValidator.verify`) and
  `ops/research_papers/infrastructure/rust_bridge/fallback_evaluator.py`
  (`ExactRationalFallbackEvaluator.solve_l1_dual_witness`): a validator that checks only the box bound
  and a zero gap, and accepts any gauge-0 sign witness. The filled triangle `t = (1,2,3)`, certified at 6 with
  minimum 0, is a fixture constructed here; it is not in the cited legacy files;
* `papers/pfp/008_pfp_mssn_tower_challenges_and_retraction_benchmarks/lean4/FlowCertificate.lean`
  (`own_neg_balanced`, `own_neg_zero_gap`, `own_neg_within_capacity`, `near_*`);
* `pfp/documentation/oepfp_v1_1_rc_specification.md` section 8 (integer gauges, `D = [2]`, `omega = [1]`);
* `papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/mechanism_recreation_design.md`
  (C004 triangle with claims `(1,1,1)`, C005 exact claims `(1,1,-2)`);
* `workflows/tasks/certified_challenges/c011_cycle_rank_ladder_coboundary_repair/CHALLENGE.md`
  (the diamond with a shared edge, worked public example);
* `papers/non_pfp/002_l1_obstruction_framework/code/tests/test_004_l1_obstruction_framework.py`
  (`test_primal_residual_divergence_non_equivalence_counterexample`,
  `test_overlapping_cycle_holonomy_counterexample`).
This module is a Lean 4.33 core-only reconstruction from the statements, not a copy of any legacy file.

Layer: structural obstruction (decided countermodels to weakened certificate checks), plus two positive
certificates built through `DualWitnessCertificateCore.ofBoxCocycle`. It is NOT a solver, NOT a statement
that a certificate exists for a given system, and NOT a statement about real-valued or rational gauges.

Content, by Lean name.
* `box_and_zero_gap_do_not_certify`: on the filled triangle (edges 0->1, 1->2, 0->2, claims `K = (1,2,3)`,
  unit weights) the sign witness `Y = (1,1,1)` is box feasible and has primal value 6 at gauge 0 equal to its
  dual value 6, yet the gauge `(-3,-2,0)` has primal value 0, `Y` is not a cocycle, and the weak-duality
  field fails for `Y`. Omega's certificate has a `weak_duality` field, which alone rules this out; the point is
  that the legacy validator checks neither that field nor the cocycle field.
* `zero_gap_without_balance`: on ZeroGap's `triangleSystem` (`K = (1,0,0)`), `Y = (1,0,0)` and gauge 0 satisfy
  residual consistency, box feasibility, weak duality for every gauge and zero gap, but not `is_cocycle`.
  So `is_cocycle` is independent of the other four fields.
* `only_zero_gap_fails` and `only_box_fails`: one-clause-failure fixtures for the other two clauses
  (the cocycle-only failure is `zero_gap_without_balance`). No fixture can fail weak duality alone while the
  box and cocycle clauses hold, because `weak_duality_of_box_cocycle` (GeneralCertificate) derives it.
* `cocycle_forces_zero_witness`, `integrality_no_certificate`, `integrality_primal_ge_one`,
  `integrality_primal_at_zero`, `doubled_defect_exact`: the system `applyM g = 2 g`, `K = 1`, `w = 1` on `Int`
  gauges has no `DualWitnessCertificateCore`, because the cocycle clause forces `Y = 0` and the zero-gap clause
  would then need `|1 - 2 g| = 0`; the primal value is at least 1 for every `Int` gauge and equal to 1 at
  gauge 0; the doubled defect `K = 2` is exact at gauge 1.
* `triSys_lower_bound`: for every `Int` `a b c` the cyclic triangle with `K = (a,b,c)` and unit weights has
  primal value at least `a + b + c` at every gauge (no sign hypothesis). `triCert`, `triSys_value_at_zero`:
  for non-negative `a b c` there is a certificate at gauge 0 with `Y = (1,1,1)`, value `a + b + c`, the minimum. `triangle_111_optimum` is the instance `(1,1,1)` with value 3; `triangle_coboundary_0_1_2`
  decides `(1,1,-2) = triangleCoboundary (0,1,2)`; `triangle_exact_claims_zero` and
  `triangle_111_repair_attained` give the objective 0 on `(1,1,-2)` at gauge `(0,1,2)` and the objective 3 on
  `(1,1,1)` at the same gauge. A verdict of INCONSISTENT on `(1,1,-2)` is therefore wrong: the claims are exact.
* `diamond_dual_is_cocycle`, `diamond_optimum`, `diamond_chord_only`: the diamond with 4 vertices and edges
  a->b, b->c, c->a, b->d, d->a, claims and weights `(1,2,3,1,2)`, potential `(0,-3,-3,-2)`, dual
  `(1,2,2,-1,-1)`: optimum 8 over all `Int` potentials; the chord-only gauge `(0,1,3,2)` has value 26.
* `triangle_211_optimum_not_divergence_free`, `triangle_300_same_witness`: the optimum at gauge 0 for
  `K = (2,1,1)` (value 4) has a residual that does not annihilate coboundaries; `K = (3,0,0)` is certified by
  the same `Y`, which is nonzero off the support of the residual.
* `overlap_c1_is_cocycle`, `overlap_c2_is_cocycle`, `overlap_holonomies`, `overlap_optimum`,
  `overlap_normalised_bound`: the 5-edge overlapping-cycle fixture, summed `|holonomy|` equal to 2 exceeds the
  `L1` optimum 1, with a certificate for the optimum and the single-cycle bound `|holonomy| <= optimum`.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core only.
* Int scaling of rational data: all data are on `Int` after clearing denominators; the legacy statements are
  over the rationals. Nothing here is a statement over `Q` or over the reals.
* Chosen carrier: vectors are `Fin m -> Int`, weights are `Nat`, the coboundary maps are the explicit
  edge-vertex maps written in this file (`filledCoboundary`, `diamondCoboundary`, `overlapCoboundary`) and
  `triangleCoboundary` from ZeroGap.
* Chosen readout: the objective is `primalObjective` of `DiscreteLinearSystem` (weighted L1 of `K - M gamma`).
* Weights equal the claims in the diamond fixture, and are all 1 elsewhere, as in the legacy fixtures.

Restated.
* The legacy `ExactDualWitnessValidator` takes caller-supplied costs; here the primal and dual values are
  recomputed from gauge and witness by `primalObjective` and `dualObjective`.
* The legacy `own_neg` fixture also asserts a price match, and `mut` fails two clauses; Omega's certificate has
  no price field, so `priceMatches` is replaced by the `weak_duality` and `residual_consistent` fields and `mut`
  is dropped.
* The legacy integrality statement is prose over `D = [2]`; here it is a decided statement over `Int` gauges.
  Over rational gauges the primal value would reach 0 (gauge 1/2); that is prose here, not a Lean statement.
* The legacy holonomy overcount test uses `d0*` of the cycles; here the cycle condition is
  `dotProduct c (M gamma) = 0` for all gauges, which is what `is_cocycle` states.
* "KKT optimal" in the legacy test is carried as: a certificate with box, cocycle and zero gap at gauge 0.

Left out: `mut` fixture (two failed clauses); `priceMatches` (no field); the `ExactSimplexSolver` duality
statement of the c011 challenge (LP strong duality is not derived here, only the explicit certificate for the
diamond); the Python validator and Rust bridge themselves.

Negative fixtures. `box_and_zero_gap_do_not_certify` shows that a check of the box and zero-gap clauses alone
(without the cocycle and weak-duality clauses) accepts a non-minimal gauge; `zero_gap_without_balance` shows the
`is_cocycle` field is independent of the other four (it does not show optimality fails: box, zero gap and weak
duality already give optimality through `certificate_optimality`); `only_zero_gap_fails` and `only_box_fails` show the zero-gap and box clauses are each independent of the
rest on one instance; `integrality_no_certificate` shows the structure can be uninhabited although the
primal minimum is 1; `triSys_needs_nonneg` shows that attainment at gauge 0 (`triSys_value_at_zero`, `triSys_gap_at_zero`)
needs non-negative claims: for `K = (1,-1,0)` the value at gauge 0 is 2, not `a + b + c = 0`. The lower bound
`triSys_lower_bound` itself needs no sign hypothesis.

Minima and bounds (task, comparison class, cost measure).
* Integrality fixture: task repair the claim `K = 1`; class `Int` gauges `Fin 1 -> Int`; cost `1 * |.|` on
  one edge; minimum 1 (`integrality_primal_ge_one`, `integrality_primal_at_zero`).
* Triangle with `K = (a,b,c)`: task repair the claims; class `Int` gauges on 3 vertices; cost unit-weight L1;
  lower bound `a + b + c` for every `Int` `a b c` (`triSys_lower_bound`); minimum `a + b + c`, attained at gauge 0,
  for non-negative claims (`triSys_value_at_zero`).
* Diamond: task repair the claims `(1,2,3,1,2)`; class all `Int` potentials on 4 vertices; cost weighted L1 with
  weights `(1,2,3,1,2)`; minimum 8 (`diamond_optimum`).
* Overlapping cycles: task repair the claim `e(0,2)`; class `Int` potentials on 4 vertices; cost unit-weight
  L1; minimum 1 (`overlap_optimum`).
-/

namespace ProjectionObstruction.DualWitness.CertificateCountermodels

open ProjectionObstruction.DualWitness

/-- Vector on `Fin 3` from three integers. -/
def vec3 (a b c : Int) : Fin 3 -> Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨_, _⟩ => c

/-- Vector on `Fin 5` from five integers. -/
def vec5 (a b c d e : Int) : Fin 5 -> Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨_, _⟩ => e

/-- Vector on `Fin 4` from four integers. -/
def vec4 (a b c d : Int) : Fin 4 -> Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨_, _⟩ => d

/-! ### Part 1: box feasibility and zero gap alone certify nothing -/

/-- Coboundary of the filled triangle with edges 0->1, 1->2, 0->2: `(g1-g0, g2-g1, g2-g0)`. -/
def filledCoboundary (g : Fin 3 -> Int) : Fin 3 -> Int
  | ⟨0, _⟩ => g ⟨1, by decide⟩ - g ⟨0, by decide⟩
  | ⟨1, _⟩ => g ⟨2, by decide⟩ - g ⟨1, by decide⟩
  | ⟨_, _⟩ => g ⟨2, by decide⟩ - g ⟨0, by decide⟩

/-- Filled triangle system: claims `K = (1,2,3)`, unit weights. -/
def filledSystem : DiscreteLinearSystem 3 3 where
  applyM := filledCoboundary
  curvatureK := vec3 1 2 3
  weights := fun _ => 1

/-- The sign witness `Y = (1,1,1)` passes a box check and a zero-gap check on the filled triangle (6 = 6 at
    gauge 0), yet the gauge `(-3,-2,0)` has primal value 0, `Y` is not a cocycle, and the weak-duality
    field fails for `Y`. -/
theorem box_and_zero_gap_do_not_certify :
    (∀ i : Fin 3, Int.natAbs (triangleWitnessY i) ≤ filledSystem.weights i) ∧
    filledSystem.primalObjective triangleGammaStar = 6 ∧
    filledSystem.dualObjective triangleWitnessY = 6 ∧
    filledSystem.primalObjective (vec3 (-3) (-2) 0) = 0 ∧
    ¬ (∀ g : Fin 3 -> Int, dotProduct triangleWitnessY (filledSystem.applyM g) = 0) ∧
    ¬ (∀ g : Fin 3 -> Int, filledSystem.dualObjective triangleWitnessY ≤ filledSystem.primalObjective g) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro h
    have := h (vec3 0 0 1)
    revert this
    decide
  · intro h
    have := h (vec3 (-3) (-2) 0)
    revert this
    decide

/-! ### Part 2: zero gap without balance, and one-clause-failure fixtures -/

/-- `Y = (1,0,0)` on `triangleSystem` (`K = (1,0,0)`) at gauge 0 satisfies residual consistency (with
    `residualStar = K`), box feasibility, weak duality for every gauge and zero gap, but is not a cocycle. -/
theorem zero_gap_without_balance :
    (∀ i : Fin 3, triangleSystem.curvatureK i = triangleSystem.residual triangleGammaStar i) ∧
    (∀ i : Fin 3, Int.natAbs (vec3 1 0 0 i) ≤ triangleSystem.weights i) ∧
    (∀ g : Fin 3 -> Int, triangleSystem.dualObjective (vec3 1 0 0) ≤ triangleSystem.primalObjective g) ∧
    triangleSystem.primalObjective triangleGammaStar = triangleSystem.dualObjective (vec3 1 0 0) ∧
    ¬ (∀ g : Fin 3 -> Int, dotProduct (vec3 1 0 0) (triangleSystem.applyM g) = 0) := by
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · intro g
    have h : triangleSystem.dualObjective (vec3 1 0 0) = triangleSystem.dualObjective triangleWitnessY := by
      decide
    rw [h]
    exact triangle_weak_duality g
  · intro h
    have := h (vec3 0 1 0)
    revert this
    decide

/-- Fixture failing only the zero-gap clause: `Y = 0` on `triangleSystem` is box feasible, a cocycle and
    satisfies weak duality, but the primal value 1 at gauge 0 differs from the dual value 0. -/
theorem only_zero_gap_fails :
    (∀ i : Fin 3, Int.natAbs (vec3 0 0 0 i) ≤ triangleSystem.weights i) ∧
    (∀ g : Fin 3 -> Int, dotProduct (vec3 0 0 0) (triangleSystem.applyM g) = 0) ∧
    (∀ g : Fin 3 -> Int, triangleSystem.dualObjective (vec3 0 0 0) ≤ triangleSystem.primalObjective g) ∧
    triangleSystem.primalObjective triangleGammaStar ≠ triangleSystem.dualObjective (vec3 0 0 0) := by
  have hbox : ∀ i : Fin 3, Int.natAbs (vec3 0 0 0 i) ≤ triangleSystem.weights i := by decide
  have hcoc : ∀ g : Fin 3 -> Int, dotProduct (vec3 0 0 0) (triangleSystem.applyM g) = 0 := by
    intro g
    simp only [dotProduct, finSum, vec3, triangleSystem, triangleCoboundary]
    omega
  exact ⟨hbox, hcoc, weak_duality_of_box_cocycle triangleSystem (vec3 0 0 0) hbox hcoc, by decide⟩

/-- Triangle with zero claims and zero weights. -/
def zeroWeightZeroK : DiscreteLinearSystem 3 3 where
  applyM := triangleCoboundary
  curvatureK := vec3 0 0 0
  weights := fun _ => 0

/-- Fixture failing only the box clause: on `zeroWeightZeroK`, `Y = (1,1,1)` is a cocycle, satisfies weak
    duality and zero gap at gauge 0 (both values 0), but `|Y_i| <= 0` fails. -/
theorem only_box_fails :
    ¬ (∀ i : Fin 3, Int.natAbs (triangleWitnessY i) ≤ zeroWeightZeroK.weights i) ∧
    (∀ g : Fin 3 -> Int, dotProduct triangleWitnessY (zeroWeightZeroK.applyM g) = 0) ∧
    (∀ g : Fin 3 -> Int, zeroWeightZeroK.dualObjective triangleWitnessY ≤ zeroWeightZeroK.primalObjective g) ∧
    zeroWeightZeroK.primalObjective triangleGammaStar = zeroWeightZeroK.dualObjective triangleWitnessY := by
  refine ⟨by decide, triangle_witness_is_cocycle, ?_, by decide⟩
  intro g
  simp only [DiscreteLinearSystem.dualObjective, DiscreteLinearSystem.primalObjective,
    DiscreteLinearSystem.residual, weightedL1, dotProduct, finSum, zeroWeightZeroK, triangleWitnessY, vec3,
    Int.ofNat_eq_natCast]
  omega

/-! ### Part 3: integrality gap -/

/-- One edge, one vertex gauge with `applyM g = 2 g`, claim `K = 1`, weight 1, on `Int` gauges. -/
def intSys : DiscreteLinearSystem 1 1 where
  applyM := fun g _ => 2 * g 0
  curvatureK := fun _ => 1
  weights := fun _ => 1

/-- The same system with the doubled defect `K = 2`. -/
def intSys2 : DiscreteLinearSystem 1 1 where
  applyM := fun g _ => 2 * g 0
  curvatureK := fun _ => 2
  weights := fun _ => 1

/-- On `intSys` the cocycle clause forces the witness to be zero. -/
theorem cocycle_forces_zero_witness (Y : Fin 1 -> Int)
    (h : ∀ g : Fin 1 -> Int, dotProduct Y (intSys.applyM g) = 0) : Y ⟨0, by decide⟩ = 0 := by
  have h1 := h (fun _ => 1)
  simp only [dotProduct, finSum, intSys] at h1
  omega

/-- No `DualWitnessCertificateCore` exists for `intSys`: the cocycle clause at gauge 1 forces `Y = 0`, the
    zero-gap clause then needs `|1 - 2 g| = 0` for some `Int` gauge `g`, which fails by parity. -/
theorem integrality_no_certificate : DualWitnessCertificateCore intSys -> False := by
  intro c
  have h1 := cocycle_forces_zero_witness c.witnessY c.is_cocycle
  have h2 := c.zero_gap
  unfold DiscreteLinearSystem.primalObjective DiscreteLinearSystem.dualObjective weightedL1
    DiscreteLinearSystem.residual dotProduct at h2
  simp only [finSum, intSys, Int.ofNat_eq_natCast] at h2
  omega

/-- The primal value of `intSys` is at least 1 at every `Int` gauge. -/
theorem integrality_primal_ge_one (g : Fin 1 -> Int) : 1 ≤ intSys.primalObjective g := by
  unfold DiscreteLinearSystem.primalObjective weightedL1 DiscreteLinearSystem.residual
  simp only [finSum, intSys, Int.ofNat_eq_natCast]
  omega

/-- The primal value of `intSys` at gauge 0 is 1. With `integrality_primal_ge_one`: minimum 1. -/
theorem integrality_primal_at_zero : intSys.primalObjective (fun _ => 0) = 1 := by
  decide

/-- With the doubled defect `K = 2` the repair is exact at gauge 1 (primal value 0). -/
theorem doubled_defect_exact : intSys2.primalObjective (fun _ => 1) = 0 := by
  decide

/-! ### Part 4: the cyclic triangle with claims (a,b,c) -/

/-- Cyclic triangle (ZeroGap's coboundary) with claims `(a,b,c)` and unit weights. -/
def triSys (a b c : Int) : DiscreteLinearSystem 3 3 where
  applyM := triangleCoboundary
  curvatureK := vec3 a b c
  weights := fun _ => 1

/-- For non-negative claims, the value at gauge 0 equals the dual value of `Y = (1,1,1)`. -/
theorem triSys_gap_at_zero (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (triSys a b c).primalObjective triangleGammaStar = (triSys a b c).dualObjective triangleWitnessY := by
  simp only [DiscreteLinearSystem.dualObjective, DiscreteLinearSystem.primalObjective,
    DiscreteLinearSystem.residual, weightedL1, dotProduct, finSum, triSys, triangleGammaStar,
    triangleWitnessY, vec3, triangleCoboundary, Int.ofNat_eq_natCast]
  omega

/-- The certificate for `triSys a b c` at gauge 0 with `Y = (1,1,1)`, built through `ofBoxCocycle`. -/
def triCert (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    DualWitnessCertificateCore (triSys a b c) :=
  DualWitnessCertificateCore.ofBoxCocycle (triSys a b c) triangleGammaStar triangleWitnessY
    (fun _ => Nat.le_refl 1) triangle_witness_is_cocycle (triSys_gap_at_zero a b c ha hb hc)

/-- Value of the dual witness: `<Y, K> = a + b + c`. -/
theorem triSys_dual_value (a b c : Int) :
    (triSys a b c).dualObjective triangleWitnessY = a + b + c := by
  simp only [DiscreteLinearSystem.dualObjective, dotProduct, finSum, triSys, triangleWitnessY, vec3]
  omega

/-- Lower bound for every `Int` claims `(a,b,c)` (no sign hypothesis): `a + b + c <= primal value` at every
    `Int` gauge, by weak duality with `Y = (1,1,1)`, which is box feasible and a cocycle whatever `K` is.
    TASK repair the claims; COMPARISON CLASS all `Int` gauges on 3 vertices; COST unit-weight L1. This is a
    lower bound only; attainment is `triSys_value_at_zero`. -/
theorem triSys_lower_bound (a b c : Int) (g : Fin 3 -> Int) :
    a + b + c ≤ (triSys a b c).primalObjective g := by
  have h1 := weak_duality_of_box_cocycle (triSys a b c) triangleWitnessY (fun _ => Nat.le_refl 1)
    triangle_witness_is_cocycle g
  have h3 := triSys_dual_value a b c
  omega

/-- For non-negative claims the primal value at gauge 0 is `a + b + c`, so with `triSys_lower_bound` it is the
    minimum. TASK repair the claims; COMPARISON CLASS all `Int` gauges on 3 vertices; COST unit-weight L1. -/
theorem triSys_value_at_zero (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (triSys a b c).primalObjective triangleGammaStar = a + b + c := by
  have h2 := triSys_gap_at_zero a b c ha hb hc
  have h3 := triSys_dual_value a b c
  omega

/-- Non-negativity is needed for attainment at gauge 0 (not for the bound): for `K = (1,-1,0)` the primal
    value at gauge 0 is 2, not `a + b + c = 0`. -/
theorem triSys_needs_nonneg : (triSys 1 (-1) 0).primalObjective triangleGammaStar ≠ 1 + (-1) + 0 := by
  decide

/-- Claims `(1,1,1)`: optimum 3 over all `Int` gauges, value 3 at gauge 0. -/
theorem triangle_111_optimum :
    (∀ g : Fin 3 -> Int, 3 ≤ (triSys 1 1 1).primalObjective g) ∧
    (triSys 1 1 1).primalObjective triangleGammaStar = 3 := by
  refine ⟨fun g => ?_, by decide⟩
  have := triSys_lower_bound 1 1 1 g
  omega

/-- `(1,1,-2) = triangleCoboundary (0,1,2)`, pointwise. -/
theorem triangle_coboundary_0_1_2 :
    ∀ i : Fin 3, vec3 1 1 (-2) i = triangleCoboundary (vec3 0 1 2) i := by
  decide

/-- The claims `(1,1,-2)` are exact: the objective is 0 at gauge `(0,1,2)`. A verdict of INCONSISTENT on these
    claims is wrong. -/
theorem triangle_exact_claims_zero : (triSys 1 1 (-2)).primalObjective (vec3 0 1 2) = 0 := by
  decide

/-- The repair of claims `(1,1,1)` to the coboundary `(1,1,-2)` costs 3, the optimum. -/
theorem triangle_111_repair_attained : (triSys 1 1 1).primalObjective (vec3 0 1 2) = 3 := by
  decide

/-! ### Part 5: the diamond with a shared edge -/

/-- Edges a->b, b->c, c->a, b->d, d->a on vertices `0..3`: `(g1-g0, g2-g1, g0-g2, g3-g1, g0-g3)`. -/
def diamondCoboundary (g : Fin 4 -> Int) : Fin 5 -> Int
  | ⟨0, _⟩ => g ⟨1, by decide⟩ - g ⟨0, by decide⟩
  | ⟨1, _⟩ => g ⟨2, by decide⟩ - g ⟨1, by decide⟩
  | ⟨2, _⟩ => g ⟨0, by decide⟩ - g ⟨2, by decide⟩
  | ⟨3, _⟩ => g ⟨3, by decide⟩ - g ⟨1, by decide⟩
  | ⟨_, _⟩ => g ⟨0, by decide⟩ - g ⟨3, by decide⟩

/-- Claims of the diamond. -/
def diamondClaims : Fin 5 -> Int := vec5 1 2 3 1 2

/-- The diamond system: claims `(1,2,3,1,2)`, weights equal to the claims. -/
def diamondSystem : DiscreteLinearSystem 5 4 where
  applyM := diamondCoboundary
  curvatureK := diamondClaims
  weights := fun i => Int.natAbs (diamondClaims i)

/-- The dual `(1,2,2,-1,-1)`. -/
def diamondY : Fin 5 -> Int := vec5 1 2 2 (-1) (-1)

/-- The optimal potential `(0,-3,-3,-2)`. -/
def diamondGammaStar : Fin 4 -> Int := vec4 0 (-3) (-3) (-2)

/-- The chord-only potential `(0,1,3,2)`: exact on a->b, b->c and b->d. -/
def diamondChordGauge : Fin 4 -> Int := vec4 0 1 3 2

/-- The dual `(1,2,2,-1,-1)` is a circulation: it annihilates every coboundary of the diamond. -/
theorem diamond_dual_is_cocycle (g : Fin 4 -> Int) :
    dotProduct diamondY (diamondSystem.applyM g) = 0 := by
  simp only [dotProduct, finSum, diamondY, vec5, diamondSystem, diamondCoboundary]
  omega

/-- The diamond certificate through `ofBoxCocycle`. -/
def diamondCertificate : DualWitnessCertificateCore diamondSystem :=
  DualWitnessCertificateCore.ofBoxCocycle diamondSystem diamondGammaStar diamondY
    (by decide) diamond_dual_is_cocycle (by decide)

/-- Optimum 8: the value at the potential `(0,-3,-3,-2)` is 8 and no `Int` potential on 4 vertices does
    better. -/
theorem diamond_optimum :
    diamondSystem.primalObjective diamondGammaStar = 8 ∧
    ∀ g : Fin 4 -> Int, diamondSystem.primalObjective diamondGammaStar ≤ diamondSystem.primalObjective g :=
  ⟨by decide, fun g => certificate_optimality diamondCertificate g⟩

/-- The chord-only potential is exact on edges 0, 1 and 3 and has value 26, more than the optimum 8. -/
theorem diamond_chord_only :
    diamondSystem.residual diamondChordGauge ⟨0, by decide⟩ = 0 ∧
    diamondSystem.residual diamondChordGauge ⟨1, by decide⟩ = 0 ∧
    diamondSystem.residual diamondChordGauge ⟨3, by decide⟩ = 0 ∧
    diamondSystem.primalObjective diamondChordGauge = 26 ∧
    diamondSystem.primalObjective diamondGammaStar < diamondSystem.primalObjective diamondChordGauge := by
  decide

/-! ### Part 6: optimum that is not divergence-free, and holonomy overcount -/

/-- Claims `(2,1,1)`: optimum 4 at gauge 0, and the residual (equal to `K` there) does not annihilate the
    coboundary of gauge `(1,0,0)`. -/
theorem triangle_211_optimum_not_divergence_free :
    (triSys 2 1 1).primalObjective triangleGammaStar = 4 ∧
    (∀ g : Fin 3 -> Int, 4 ≤ (triSys 2 1 1).primalObjective g) ∧
    dotProduct ((triSys 2 1 1).residual triangleGammaStar) ((triSys 2 1 1).applyM (vec3 1 0 0)) ≠ 0 := by
  refine ⟨by decide, fun g => ?_, by decide⟩
  have := triSys_lower_bound 2 1 1 g
  omega

/-- Claims `(3,0,0)`: the same witness `Y = (1,1,1)` certifies the optimum 3 at gauge 0, and `Y` is nonzero
    at edges 1 and 2, outside the support `{0}` of the residual. -/
theorem triangle_300_same_witness :
    (triSys 3 0 0).primalObjective triangleGammaStar = 3 ∧
    (∀ g : Fin 3 -> Int, 3 ≤ (triSys 3 0 0).primalObjective g) ∧
    (triangleWitnessY ⟨1, by decide⟩ ≠ 0 ∧ (triSys 3 0 0).curvatureK ⟨1, by decide⟩ = 0) ∧
    (triangleWitnessY ⟨2, by decide⟩ ≠ 0 ∧ (triSys 3 0 0).curvatureK ⟨2, by decide⟩ = 0) := by
  refine ⟨by decide, fun g => ?_, by decide, by decide⟩
  have := triSys_lower_bound 3 0 0 g
  omega

/-- Edges 0->1, 1->2, 0->2, 2->3, 0->3 on vertices `0..3`. -/
def overlapCoboundary (g : Fin 4 -> Int) : Fin 5 -> Int
  | ⟨0, _⟩ => g ⟨1, by decide⟩ - g ⟨0, by decide⟩
  | ⟨1, _⟩ => g ⟨2, by decide⟩ - g ⟨1, by decide⟩
  | ⟨2, _⟩ => g ⟨2, by decide⟩ - g ⟨0, by decide⟩
  | ⟨3, _⟩ => g ⟨3, by decide⟩ - g ⟨2, by decide⟩
  | ⟨_, _⟩ => g ⟨3, by decide⟩ - g ⟨0, by decide⟩

/-- Overlapping-cycle system: claim `e(0,2)` on edge 2, unit weights. -/
def overlapSystem : DiscreteLinearSystem 5 4 where
  applyM := overlapCoboundary
  curvatureK := vec5 0 0 1 0 0
  weights := fun _ => 1

/-- The cycle through edges 0, 1 and 2: `(1,1,-1,0,0)`. -/
def overlapC1 : Fin 5 -> Int := vec5 1 1 (-1) 0 0

/-- The cycle through edges 2, 3 and 4: `(0,0,1,1,-1)`. -/
def overlapC2 : Fin 5 -> Int := vec5 0 0 1 1 (-1)

/-- `overlapC1` annihilates every coboundary. -/
theorem overlap_c1_is_cocycle (g : Fin 4 -> Int) :
    dotProduct overlapC1 (overlapSystem.applyM g) = 0 := by
  simp only [dotProduct, finSum, overlapC1, vec5, overlapSystem, overlapCoboundary]
  omega

/-- `overlapC2` annihilates every coboundary. -/
theorem overlap_c2_is_cocycle (g : Fin 4 -> Int) :
    dotProduct overlapC2 (overlapSystem.applyM g) = 0 := by
  simp only [dotProduct, finSum, overlapC2, vec5, overlapSystem, overlapCoboundary]
  omega

/-- Holonomies of the two cycles on the claim `e(0,2)`: `-1` and `1`; summed `|holonomy|` is 2. -/
theorem overlap_holonomies :
    overlapSystem.dualObjective overlapC1 = -1 ∧ overlapSystem.dualObjective overlapC2 = 1 ∧
    Int.natAbs (overlapSystem.dualObjective overlapC1) +
      Int.natAbs (overlapSystem.dualObjective overlapC2) = 2 := by
  decide

/-- The `L1` optimum is 1: value 1 at gauge 0 and, with `overlapC2` as a certificate (box, cocycle, zero
    gap through `ofBoxCocycle`), no `Int` potential does better. The summed `|holonomy|` 2 exceeds it. -/
theorem overlap_optimum :
    overlapSystem.primalObjective (fun _ => 0) = 1 ∧
    (∀ g : Fin 4 -> Int, 1 ≤ overlapSystem.primalObjective g) ∧
    1 < Int.natAbs (overlapSystem.dualObjective overlapC1) +
      Int.natAbs (overlapSystem.dualObjective overlapC2) := by
  refine ⟨by decide, fun g => ?_, by decide⟩
  have h1 := ofBoxCocycle_optimal overlapSystem (fun _ => 0) overlapC2 (by decide) overlap_c2_is_cocycle
    (by decide) g
  have h2 : overlapSystem.primalObjective (fun _ => 0) = 1 := by decide
  omega

/-- Single-cycle bound: for each of the two cycles, `|holonomy| <= primal value` at every `Int` potential
    (the cycles have max entry 1 relative to the weights, so the capacity-normalised bound is this one). -/
theorem overlap_normalised_bound (g : Fin 4 -> Int) :
    (Int.natAbs (overlapSystem.dualObjective overlapC1) : Int) ≤ overlapSystem.primalObjective g ∧
    (Int.natAbs (overlapSystem.dualObjective overlapC2) : Int) ≤ overlapSystem.primalObjective g := by
  have hneg : ∀ i, Int.natAbs (vec5 (-1) (-1) 1 0 0 i) ≤ overlapSystem.weights i := by decide
  have hcoc : ∀ h : Fin 4 -> Int, dotProduct (vec5 (-1) (-1) 1 0 0) (overlapSystem.applyM h) = 0 := by
    intro h
    simp only [dotProduct, finSum, vec5, overlapSystem, overlapCoboundary]
    omega
  have h1 := weak_duality_of_box_cocycle overlapSystem (vec5 (-1) (-1) 1 0 0) hneg hcoc g
  have h2 := weak_duality_of_box_cocycle overlapSystem overlapC2 (by decide) overlap_c2_is_cocycle g
  have h3 : overlapSystem.dualObjective (vec5 (-1) (-1) 1 0 0) = 1 := by decide
  have h4 : overlapSystem.dualObjective overlapC2 = 1 := by decide
  have h5 : Int.natAbs (overlapSystem.dualObjective overlapC1) = 1 := by decide
  have h6 : Int.natAbs (overlapSystem.dualObjective overlapC2) = 1 := by decide
  have h7 : ((Int.natAbs (overlapSystem.dualObjective overlapC1) : Nat) : Int) = 1 := by rw [h5]; rfl
  have h8 : ((Int.natAbs (overlapSystem.dualObjective overlapC2) : Nat) : Int) = 1 := by rw [h6]; rfl
  exact ⟨by rw [h7]; omega, by rw [h8]; omega⟩

end ProjectionObstruction.DualWitness.CertificateCountermodels
