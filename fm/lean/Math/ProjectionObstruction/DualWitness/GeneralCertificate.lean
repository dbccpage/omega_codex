import projection_obstruction.dual_witness.DiscreteLinearSystem
import projection_obstruction.dual_witness.ZeroGap

/-!
  # DualWitness.GeneralCertificate
  A general box-and-cocycle certificate that derives the `weak_duality` field of `DualWitnessCertificateCore`.

  Source: PFP (proposal_fidelity_protocol_pfp), revision 8050c66900899771766f33e8f5fdd200b7dd9120,
  `papers/non_pfp/001_l1_native_cohomology/lean4/l1c_general_certificate.lean`
  (`general_finite_certificate_optimality`, `dot_le_weighted_l1_norm`) and
  `papers/non_pfp/001_l1_native_cohomology/lean4/l1c_t02_quotient_norm.lean`
  (`zero_weight_refusal_counterexample`). This file is a Lean 4.33 core-only reconstruction from the
  statements, not a copy of the legacy proofs.

  Layer: structural obstruction. It is a certificate-shaped inequality on one declared carrier, a derivation
  of one structure field from two hypotheses. It is NOT a solver, NOT a statement that a feasible witness
  exists for a given system, and NOT a statement about any real-valued or Mathlib-style analysis.

  Background. In Omega today `DualWitnessCertificateCore.weak_duality` is a supplied field,
  `WeakDuality.weak_duality_bound` is literally `h -> h`, and `ZeroGap` supplies the field by a hand
  computation for one triangle (`triangle_weak_duality`). This module discharges the field in general
  from `dual_box_feasible` and `is_cocycle`, and rebuilds the ZeroGap triangle certificate through that route.

  Content. `finSum_congr`, `finSum_add`, `finSum_sub`, `finSum_mono` are the list-free sum lemmas on `Fin m -> Int`.
  `dotProduct_le_weightedL1` states that `|Y_i| <= w_i` for all i gives `<Y, r> <= weightedL1 w r`.
  `dotProduct_residual` states `<Y, K - M gamma> = <Y, K> - <Y, M gamma>` (residual = K - M gamma).
  `weak_duality_of_box_cocycle` states that box feasibility and annihilation of `M gamma` by `Y` give
  `dualObjective Y <= primalObjective gamma` for every gamma. `DualWitnessCertificateCore.ofBoxCocycle` builds the
  certificate structure from gammaStar, witnessY, box feasibility, the cocycle condition and the zero-gap equation,
  with no weak_duality argument; `ofBoxCocycle_optimal` carries optimality of gammaStar through the existing
  `certificate_optimality`. `triangleBoxCertificate` is the ZeroGap triangle rebuilt this way
  (`triangleBoxCertificate_agrees` states that its residual equals the ZeroGap one pointwise,
  `triangleBoxCertificate_optimal` restates the ZeroGap optimality through the new route).
  `box_zero_weight_forces_zero` states that box feasibility at a zero-weight index forces `Y_i = 0`.

  Admissions, by name:
  - S0_lean_core_host: Lean 4.33 core only, no Mathlib or Std.
  - Int carrier at common denominator scale: all data are `Fin m -> Int`; rational data are assumed scaled.
  - applyM stays arbitrary: no linearity of `applyM` is assumed, only annihilation by `Y`
    (`dotProduct Y (applyM gamma) = 0` for all gamma). Existence of such a `Y` is not claimed.
  - Weights are `Nat`, so non-negativity is built in.

  Restated. The legacy file uses lists and residual = omega + D p; here the carrier is `Fin m -> Int`, with
  `finSum`, `dotProduct`, `weightedL1` and residual = K - M gamma, so the statements are restatements, not
  transcriptions. The legacy length hypotheses are gone because `Fin m` fixes the lengths. The legacy
  `zero_weight_refusal_counterexample` (a nonzero cochain with weighted value zero) is carried only as the
  decided fixture `zeroWeight_residual_invisible`; `box_zero_weight_forces_zero` is a separate general lemma
  on the dual side. Hypotheses not needed by the derivation (linearity of `applyM`) are not added.

  Left out: the countermodel family showing the cocycle condition cannot be dropped (a later slice); the PFP-12,
  PFP-17, PFP-27 material; existence or construction of witnesses; any LP strong duality.

  Negative fixtures. `zeroWeight_residual_invisible` decides that a nonzero residual supported on a zero-weight edge
  has weighted L1 value 0. `box_fails_at_zero_weight` decides that `Y = (1,1,1)` is not box feasible for weights
  (0,1,1). `bound_fails_without_box` decides that the bound of `dotProduct_le_weightedL1` fails there.
  `weak_duality_fails_without_box` states that the cocycle condition holds there and that the conclusion of
  `weak_duality_of_box_cocycle` fails, the box hypothesis being the one that fails. `cocycle_fixture_not_cocycle` and
  `weak_duality_fails_without_cocycle` decide a small instance where box feasibility holds, the cocycle condition
  fails, and the conclusion fails. These show only that the hypotheses are used on these instances.

  No minimum is claimed. The only comparison is the lower bound of the primal objective by the dual objective
  for a given witness; `ofBoxCocycle_optimal` states that `gammaStar` is at most every competitor under
  `primalObjective`, given the zero-gap equation as hypothesis.
-/

namespace ProjectionObstruction.DualWitness

/-- Pointwise congruence for `finSum`. -/
theorem finSum_congr (n : Nat) (f g : Fin n -> Int) (h : forall i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ n⟩]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => h _)]

/-- Additivity of `finSum`. -/
theorem finSum_add (n : Nat) (f g : Fin n -> Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    omega

/-- Subtractivity of `finSum`. -/
theorem finSum_sub (n : Nat) (f g : Fin n -> Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    omega

/-- Monotonicity of `finSum`. -/
theorem finSum_mono (n : Nat) (f g : Fin n -> Int) (h : forall i, f i <= g i) :
    finSum n f <= finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h0 := h ⟨0, Nat.zero_lt_succ n⟩
    have h1 := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => h _)
    omega

/-- Termwise bound: if `|y| <= w` then `y * r <= w * |r|`. -/
theorem mul_le_weight_mul_natAbs (y r : Int) (w : Nat) (h : Int.natAbs y <= w) :
    y * r <= Int.ofNat w * Int.ofNat (Int.natAbs r) := by
  have h1 : y * r <= Int.ofNat (Int.natAbs (y * r)) := Int.le_natAbs
  have h2 : Int.natAbs (y * r) = Int.natAbs y * Int.natAbs r := Int.natAbs_mul y r
  have h3 : Int.natAbs y * Int.natAbs r <= w * Int.natAbs r := Nat.mul_le_mul_right _ h
  rw [h2] at h1
  have h4 : Int.ofNat (Int.natAbs y * Int.natAbs r) <= Int.ofNat (w * Int.natAbs r) := Int.ofNat_le.mpr h3
  have h5 : Int.ofNat (w * Int.natAbs r) = Int.ofNat w * Int.ofNat (Int.natAbs r) := rfl
  omega

/-- Dot product against a box-bounded vector is bounded by the weighted L1 norm. -/
theorem dotProduct_le_weightedL1 {m : Nat} (w : Fin m -> Nat) (Y r : Fin m -> Int)
    (h_box : forall i, Int.natAbs (Y i) <= w i) :
    dotProduct Y r <= weightedL1 w r :=
  finSum_mono m _ _ (fun i => mul_le_weight_mul_natAbs (Y i) (r i) (w i) (h_box i))

/-- `<Y, K - M gamma> = <Y, K> - <Y, M gamma>`, matching the residual sign convention. -/
theorem dotProduct_residual {m k : Nat} (sys : DiscreteLinearSystem m k) (Y : Fin m -> Int)
    (gamma : Fin k -> Int) :
    dotProduct Y (sys.residual gamma) = sys.dualObjective Y - dotProduct Y (sys.applyM gamma) := by
  show finSum m (fun i => Y i * (sys.curvatureK i - sys.applyM gamma i)) =
    finSum m (fun i => Y i * sys.curvatureK i) - finSum m (fun i => Y i * sys.applyM gamma i)
  rw [← finSum_sub]
  exact finSum_congr m _ _ (fun i => Int.mul_sub (Y i) _ _)

/-- Weak duality from box feasibility and the cocycle condition. Admission: `applyM` is arbitrary,
    only annihilation of `applyM gamma` by `Y` is assumed. -/
theorem weak_duality_of_box_cocycle {m k : Nat} (sys : DiscreteLinearSystem m k) (Y : Fin m -> Int)
    (h_box : forall i, Int.natAbs (Y i) <= sys.weights i)
    (h_cocycle : forall gamma, dotProduct Y (sys.applyM gamma) = 0)
    (gamma : Fin k -> Int) :
    sys.dualObjective Y <= sys.primalObjective gamma := by
  have h1 := dotProduct_le_weightedL1 sys.weights Y (sys.residual gamma) h_box
  have h2 := dotProduct_residual sys Y gamma
  have h3 := h_cocycle gamma
  unfold DiscreteLinearSystem.primalObjective
  omega

/-- Builds the certificate structure without a `weak_duality` argument; the field is derived. -/
def DualWitnessCertificateCore.ofBoxCocycle {m k : Nat} (sys : DiscreteLinearSystem m k)
    (gammaStar : Fin k -> Int) (witnessY : Fin m -> Int)
    (h_box : forall i, Int.natAbs (witnessY i) <= sys.weights i)
    (h_cocycle : forall gamma, dotProduct witnessY (sys.applyM gamma) = 0)
    (h_gap : sys.primalObjective gammaStar = sys.dualObjective witnessY) :
    DualWitnessCertificateCore sys where
  gammaStar := gammaStar
  residualStar := sys.residual gammaStar
  witnessY := witnessY
  residual_consistent := fun _ => rfl
  dual_box_feasible := h_box
  is_cocycle := h_cocycle
  weak_duality := weak_duality_of_box_cocycle sys witnessY h_box h_cocycle
  zero_gap := h_gap

/-- Optimality of `gammaStar` over all gauges, from box, cocycle and zero-gap data, via `certificate_optimality`. -/
theorem ofBoxCocycle_optimal {m k : Nat} (sys : DiscreteLinearSystem m k)
    (gammaStar : Fin k -> Int) (witnessY : Fin m -> Int)
    (h_box : forall i, Int.natAbs (witnessY i) <= sys.weights i)
    (h_cocycle : forall gamma, dotProduct witnessY (sys.applyM gamma) = 0)
    (h_gap : sys.primalObjective gammaStar = sys.dualObjective witnessY)
    (gamma : Fin k -> Int) :
    sys.primalObjective gammaStar <= sys.primalObjective gamma :=
  certificate_optimality (DualWitnessCertificateCore.ofBoxCocycle sys gammaStar witnessY h_box h_cocycle h_gap)
    gamma

/-- The ZeroGap triangle certificate, rebuilt through `ofBoxCocycle` (no use of `triangle_weak_duality`). -/
def triangleBoxCertificate : DualWitnessCertificateCore triangleSystem :=
  DualWitnessCertificateCore.ofBoxCocycle triangleSystem triangleGammaStar triangleWitnessY
    (fun _ => Nat.le_refl 1) triangle_witness_is_cocycle (by decide)

/-- The rebuilt certificate has the same residual, pointwise, as `triangleCertificate` (whose residual
    field is `K` itself, while here it is `K - M gammaStar`). -/
theorem triangleBoxCertificate_agrees (i : Fin 3) :
    triangleBoxCertificate.residualStar i = triangleCertificate.residualStar i :=
  (triangleBoxCertificate.residual_consistent i).trans (triangleCertificate.residual_consistent i).symm

/-- The rebuilt certificate gives the same optimality statement as `triangle_certificate_optimal`. -/
theorem triangleBoxCertificate_optimal (gamma : Fin 3 -> Int) :
    triangleSystem.primalObjective triangleCertificate.gammaStar <=
      triangleSystem.primalObjective gamma :=
  certificate_optimality triangleBoxCertificate gamma

/-- Box feasibility at an index with weight 0 forces `Y i = 0`. -/
theorem box_zero_weight_forces_zero {m : Nat} (w : Fin m -> Nat) (Y : Fin m -> Int) (i : Fin m)
    (h_box : Int.natAbs (Y i) <= w i) (h_w : w i = 0) : Y i = 0 := by
  rw [h_w] at h_box
  omega

/-- Weights `(0, 1, 1)` on three edges. -/
def zeroWeights : Fin 3 -> Nat := fun i => if i.val = 0 then 0 else 1

/-- Unit residual on the zero-weight edge: `(1, 0, 0)`. -/
def zeroEdgeResidual : Fin 3 -> Int := fun i => if i.val = 0 then 1 else 0

/-- The triangle system with weights `(0, 1, 1)`; same `applyM` and `K` as `triangleSystem`. -/
def zeroWeightSystem : DiscreteLinearSystem 3 3 where
  applyM := triangleSystem.applyM
  curvatureK := triangleSystem.curvatureK
  weights := zeroWeights

/-- A nonzero residual supported on the zero-weight edge has weighted L1 value 0, the same as the zero residual,
    so the weighted objective does not separate it from zero. -/
theorem zeroWeight_residual_invisible :
    weightedL1 zeroWeights zeroEdgeResidual = 0 ∧ weightedL1 zeroWeights (fun _ => 0) = 0 ∧
      zeroEdgeResidual ⟨0, by decide⟩ ≠ 0 := by
  decide

/-- The constant witness `(1,1,1)` is not box feasible for weights `(0, 1, 1)`. -/
theorem box_fails_at_zero_weight : ¬ (forall i : Fin 3, Int.natAbs (triangleWitnessY i) <= zeroWeights i) := by
  intro h
  have := box_zero_weight_forces_zero zeroWeights triangleWitnessY ⟨0, by decide⟩ (h _) (by decide)
  revert this
  decide

/-- Without box feasibility the bound of `dotProduct_le_weightedL1` fails: `<Y, r> = 1 > 0 = weightedL1`. -/
theorem bound_fails_without_box :
    ¬ (dotProduct triangleWitnessY zeroEdgeResidual <= weightedL1 zeroWeights zeroEdgeResidual) := by
  decide

/-- With the cocycle condition holding (first conjunct) but box feasibility failing
    (`box_fails_at_zero_weight`), the conclusion of `weak_duality_of_box_cocycle` fails at `gamma = 0`: `1 > 0`. -/
theorem weak_duality_fails_without_box :
    (forall gamma : Fin 3 -> Int, dotProduct triangleWitnessY (zeroWeightSystem.applyM gamma) = 0) ∧
    ¬ (forall gamma : Fin 3 -> Int,
      zeroWeightSystem.dualObjective triangleWitnessY <= zeroWeightSystem.primalObjective gamma) := by
  refine ⟨triangle_witness_is_cocycle, ?_⟩
  intro h
  have := h (fun _ => 0)
  revert this
  decide

/-- Triangle shape with `K = (1, -1, 0)`, unit weights: here `K = M gamma` for `gamma = (0, 1, 0)`. -/
def cocycleFixtureSystem : DiscreteLinearSystem 3 3 where
  applyM := triangleSystem.applyM
  curvatureK := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0
  weights := fun _ => 1

/-- Witness `(1, 0, 0)`, box feasible for unit weights but not a cocycle. -/
def cocycleFixtureY : Fin 3 -> Int := fun i => if i.val = 0 then 1 else 0

/-- Gauge `(0, 1, 0)`. -/
def cocycleFixtureGamma : Fin 3 -> Int := fun i => if i.val = 1 then 1 else 0

/-- `cocycleFixtureY` is box feasible but does not annihilate `M cocycleFixtureGamma`. -/
theorem cocycle_fixture_not_cocycle :
    (forall i : Fin 3, Int.natAbs (cocycleFixtureY i) <= cocycleFixtureSystem.weights i) ∧
    dotProduct cocycleFixtureY (cocycleFixtureSystem.applyM cocycleFixtureGamma) ≠ 0 := by
  decide

/-- Box feasible but not a cocycle: the dual value `1` exceeds the primal value `0` at `cocycleFixtureGamma`. -/
theorem weak_duality_fails_without_cocycle :
    ¬ (cocycleFixtureSystem.dualObjective cocycleFixtureY <=
      cocycleFixtureSystem.primalObjective cocycleFixtureGamma) := by
  decide

end ProjectionObstruction.DualWitness
