import WitnessedDifference.AnnulusRepairMinimum
import ProjectionObstruction.DualWitness.CertificateCountermodels
import ProjectionObstruction.DualWitness.GeneralCertificate
import ProjectionObstruction.DualWitness.ZeroGap
import WitnessedDifference.Obstruction

/-!
# Rational forms of two Int repair minima, by scaling

Sources. This module extends two merged Omega modules and reuses their definitions and certificates:
`WitnessedDifference.AnnulusRepairMinimum` (the annulus, its cochain `delta`, dual `dual`, primal `primal`)
and `ProjectionObstruction.DualWitness.CertificateCountermodels` (the systems `triSys`, `diamondSystem`,
`overlapSystem`, `intSys` and their witnesses), with `ProjectionObstruction.DualWitness.GeneralCertificate`
(`weak_duality_of_box_cocycle`, `DualWitnessCertificateCore.ofBoxCocycle`) and
`WitnessedDifference.Obstruction` (`dual_certificate_lower_bound`, `sumOver`, `qabs`). The scaling shape
(Int vectors at every positive scale) is the one of `WitnessedDifference.CfNegativeMassFixtures`.
The legacy statements whose rational form is carried here, read at the pinned revisions:
* CW (github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence)
  at `15df75f8c153e30a7f5902447fef7e310ed10b2d`,
  `papers/000_relational_reasoning_and_rsi_impossibility/code/tests/test_review_regressions.py`
  (`annulus`, `test_closed_nonexact_annulus_has_certified_cost_nine`: the repair cost 9 is computed over
  `Fraction` potentials by `solve_exact_rational_l1_dual_witness`);
* PFP (github.com/dbccpage/proposal_fidelity_protocol_pfp) at `8050c66900899771766f33e8f5fdd200b7dd9120`,
  `pfp/documentation/oepfp_v1_1_rc_specification.md` section 8 (with integer `alpha`, `D = [2]`,
  `omega = [1]` the primal minimum is one while the displayed real dual is zero; the LP there ranges over
  rational/real variables), and the fixture sources listed
  in `CertificateCountermodels` (C004/C005 triangles, the c011 diamond, the overlapping-cycle test).
The proofs here are new; nothing is copied from a legacy file.

Layer: structural obstruction (certified minima of L1 repair problems), carried from Int potentials to
rational potentials. No reading beyond the mathematics. Not a solver and not a statement over the reals.

Representation of rational data (the carrier chosen here). Int with cleared denominators, not the field
`FiniteHermitianization.Q`. A rational potential with common denominator `k > 0` is an Int numerator vector
`f` at scale `k`; its repair cost times `k` is the Int cost of repairing `k * delta` by `d0 f`
(`Annulus.scaledResidual k f`, and `(scaleSys S k).primalObjective g`). Every rational vector on a finite
carrier has a common denominator, so quantifying over every `k > 0` and every Int `f` covers every rational
potential. This covers RATIONAL data only; no real-valued version is claimed.
Representative independence: multiplying `k` and `f` by `c >= 0` multiplies the scaled cost by `c`
(`Annulus.scaled_rescale`; `sys_scaled_rescale` for every system whose `applyM` is homogeneous, which
`triangle_homogeneous`, `diamond_homogeneous`, `overlap_homogeneous`, `intSys_homogeneous` check for the
fixtures), so cost per unit scale is a function of the rational potential.

Content, by Lean name.
* Scaling lemmas: `qabs_mul_nonneg`, `sumOver_mul`, `sumOver_congr`, `finSum_mul`, `natAbs_mul_nonneg`,
  `weightedL1_scale`.
* Annulus (`Annulus` namespace). `scaled_dual_pairing`: the dual pairs with `k * delta` to `9 k`.
  `scaled_lower_bound`: for every Int `k` and Int `f`, `9 k <= scaledResidual k f`. `scaled_at_int`: for
  `k >= 0`, `scaledResidual k (k a) = k * residual a`. `annulus_rational_minimum`: `RationalMinimum 9`
  (attained, and a lower bound at every positive scale); `rational_minimum_unique`,
  `annulus_rational_minimum_not_eight`. `half_primal_attains`, `half_indicator_attains`: the non-integral
  potentials `primal / 2 = (0,-1,-1/2,0,-1,-1/2)` and `(0,0,0,0,0,1/2)` are rational minimisers (cost 18/2);
  `third_indicator_above`: `(1/3,0,0,0,0,0)` costs 29/3. `cost_well_defined`: equal fractions
  `f/k = f'/k'` (`k, k' >= 0`) have equal cost per unit scale.
* Dual-witness systems. `scaleSys S k` multiplies the claims by `k`. `scaled_dualObjective`,
  `scaled_weak_duality` (box plus cocycle give `k <Y,K> <= ` the scaled objective, every Int `k`),
  `scaleSys_one_primal`, `sys_scaled_at_int`, `sys_scaled_rescale`. `RationalOptimum S v`: some numerator
  vector at some positive scale has cost `v` per unit scale, and none has less at any positive scale.
  `rational_optimum_of_certificate`: box, cocycle and zero gap at an Int `gammaStar` give
  `RationalOptimum S (S.primalObjective gammaStar)`, read as the optimum over rational gauges when `applyM`
  is homogeneous; `rational_optimum_unique`. `sys_cost_well_defined`: for homogeneous `applyM`, equal
  fractions `g/k = g'/k'` have equal cost per unit scale.
* Fixtures: `triangle_rational_lower_bound` (for every Int `a b c`, `k (a+b+c) <= ` the scaled objective),
  `triangle_rational_optimum` (optimum `a + b + c` whenever `a + b + c >= 0`, at the Int gauge
  `triangleSumGauge`; sharp by `triangle_rational_optimum_needs_sum_nonneg`), `diamond_rational_optimum`
  (8), `overlap_rational_optimum` (1).
* Integrality fixture: `integrality_half_gauge_exact` (gauge 1/2, numerator 1 at scale 2, repairs exactly),
  `integrality_rational_optimum` (`RationalOptimum intSys 0`), `integrality_gap_rational_vs_int` (rational
  optimum 0, not 1, while every Int gauge costs at least 1 and gauge 0 costs 1),
  `scaled_integrality_certificate_exists` (a `DualWitnessCertificateCore` exists for `scaleSys intSys 2`,
  none for `intSys`, from `integrality_no_certificate`).

Minima (TASK, COMPARISON CLASS, COST MEASURE).
* Annulus: task, repair `delta` to a coboundary on the declared complex; class, all rational vertex
  potentials (Int numerators `f : Fin 6 -> Int` at every scale `k > 0`); cost, unit-weight L1 norm of
  `delta - d0 (f / k)`, carried as `scaledResidual k f / k`; minimum 9, equal to the Int minimum.
* Triangle `(a,b,c)`, diamond, overlap: task, repair the claims; class, all rational gauges on 3, 4, 4
  vertices; cost, the weighted L1 `primalObjective` (unit weights; weights `(1,2,3,1,2)` for the diamond)
  per unit scale; minima `a + b + c` (when `a + b + c >= 0`; lower bound `a + b + c` for all Int claims),
  8 and 1, equal to the Int minima.
* Integrality: task, repair `K = 1` by `2 g`; class, all rational gauges `Fin 1 -> Q` as numerators at
  every positive scale; cost `|K - 2 g|`; minimum 0, strictly below the Int minimum 1.

Admissions, by name: `S0_lean_core_host` (Lean 4.33 core, axioms `propext` and `Quot.sound` only);
Int scaling of rational data (common denominator, rational data only); the chosen carriers and fixture data
inherited from the two imported modules (declared complex, cochain, systems, supplied duals and primals);
homogeneity of `applyM`, stated as `Homogeneous` and checked for each fixture, used for the rational
reading and for `sys_scaled_at_int`, `sys_scaled_rescale` only.

Negative fixtures. `Annulus.scaled_at_int_needs_nonneg` and `sys_scaled_at_int_needs_nonneg` (at scale
`-1` the attainment identity fails, so `k >= 0` is needed); `sys_scaled_at_int_needs_homogeneous` (an affine
`applyM` breaks it, so homogeneity is needed); `annulus_rational_minimum_not_eight`;
`integrality_gap_rational_vs_int` (the Int minimum 1 is not the rational minimum). The box and cocycle
hypotheses of `scaled_weak_duality` are needed by `weak_duality_fails_without_box` and
`weak_duality_fails_without_cocycle` of GeneralCertificate; the condition `0 <= a + b + c`
in `triangle_rational_optimum` is sharp and needed (`triangle_rational_optimum_needs_sum_nonneg`, claims
`(-5,0,0)`); `triSys_needs_nonneg` of CertificateCountermodels shows only that attainment at gauge 0
needs non-negative claims.

Differences from the legacy. The legacy annulus check is over `Fraction` potentials and found by a
floating-point program replayed in exact rationals; here the rational minimum follows from the Int dual by
scaling, without search, and the Python replay is not carried. The legacy integrality remark (the displayed
(rational/real) LP dual is zero) is prose; here the rational primal optimum 0 is stated,
`RationalOptimum intSys 0`. What the two imported modules
state over Int potentials is restated over Int numerators at every positive scale; the admission "Int
potentials only" of the annulus module is removed, and the restatement "integrality over Int gauges only"
and the OPEN item "rational gauges" of the certificate module are discharged, for these fixtures. Not carried: real-valued potentials, LP strong duality for general
systems, the existence of certificates in general, the Python and Rust validators, and the dense-spine benchmark
minimum named in the same report item.
-/

namespace WitnessedDifference.RationalRepairMinima

open WitnessedDifference.Obstruction
open ProjectionObstruction.DualWitness
open ProjectionObstruction.DualWitness.CertificateCountermodels

/-! ### Scaling lemmas -/

/-- `qabs` is homogeneous for a non-negative factor. -/
theorem qabs_mul_nonneg (k x : Int) (hk : 0 ≤ k) : qabs (k * x) = k * qabs x := by
  unfold qabs
  by_cases hx : x < 0
  · rw [if_pos hx]
    have h1 : 0 ≤ k * -x := Int.mul_nonneg hk (by omega)
    rw [Int.mul_neg] at h1
    by_cases hkx : k * x < 0
    · rw [if_pos hkx, Int.mul_neg]
    · rw [if_neg hkx, Int.mul_neg]
      omega
  · rw [if_neg hx]
    have h1 : 0 ≤ k * x := Int.mul_nonneg hk (by omega)
    rw [if_neg (by omega)]

theorem sumOver_mul {E : Type} (es : List E) (c : Int) (g : E → Int) :
    sumOver es (fun e => c * g e) = c * sumOver es g := by
  induction es with
  | nil => exact (Int.mul_zero c).symm
  | cons e es ih =>
    rw [sumOver_cons, sumOver_cons, ih, Int.mul_add]

theorem sumOver_congr {E : Type} (es : List E) (g h : E → Int) (hgh : ∀ e, g e = h e) :
    sumOver es g = sumOver es h := by
  have : g = h := funext hgh
  rw [this]

theorem finSum_mul (c : Int) : ∀ (n : Nat) (f : Fin n → Int),
    finSum n (fun i => c * f i) = c * finSum n f
  | 0, _ => (Int.mul_zero c).symm
  | n + 1, f => by
    show c * f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => c * f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      = c * (f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
    rw [finSum_mul c n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.mul_add]

theorem natAbs_mul_nonneg (k r : Int) (hk : 0 ≤ k) :
    ((Int.natAbs (k * r) : Nat) : Int) = k * ((Int.natAbs r : Nat) : Int) := by
  by_cases hr : 0 ≤ r
  · rw [Int.natAbs_of_nonneg (Int.mul_nonneg hk hr), Int.natAbs_of_nonneg hr]
  · have h1 : 0 ≤ k * -r := Int.mul_nonneg hk (by omega)
    rw [Int.mul_neg] at h1
    rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.ofNat_natAbs_of_nonpos (by omega), Int.mul_neg]

theorem weightedL1_scale {m : Nat} (w : Fin m → Nat) (r : Fin m → Int) (k : Int) (hk : 0 ≤ k) :
    weightedL1 w (fun i => k * r i) = k * weightedL1 w r := by
  unfold weightedL1
  rw [← finSum_mul]
  apply finSum_congr
  intro i
  show Int.ofNat (w i) * ((Int.natAbs (k * r i) : Nat) : Int)
    = k * (Int.ofNat (w i) * ((Int.natAbs (r i) : Nat) : Int))
  rw [natAbs_mul_nonneg k (r i) hk, Int.mul_left_comm]

/-! ### Part A: the annulus of `AnnulusRepairMinimum` over rational potentials -/

namespace Annulus

open WitnessedDifference.AnnulusRepairMinimum

/-- Scaled residual: a rational potential `f / k` (common denominator `k > 0`) has unit-weight L1 repair
    cost `scaledResidual k f / k`. -/
def scaledResidual (k : Int) (f : Fin 6 → Int) : Int :=
  sumOver allEdges (fun e => unitW e * qabs (k * delta e - d0 f e))

/-- `v` is the minimum repair cost of `delta` over all rational potentials, read at every positive scale. -/
def RationalMinimum (v : Int) : Prop :=
  (∃ k f, 0 < k ∧ scaledResidual k f = v * k) ∧ ∀ k f, 0 < k → v * k ≤ scaledResidual k f

theorem scaled_dual_pairing (k : Int) :
    sumOver allEdges (fun e => dual e * (k * delta e)) = 9 * k := by
  rw [sumOver_congr allEdges _ (fun e => k * (dual e * delta e)) (fun e => Int.mul_left_comm _ _ _),
    sumOver_mul, dual_pairing, Int.mul_comm]

theorem d0_scale (c : Int) (f : Fin 6 → Int) (e : Edge) : d0 (fun v => c * f v) e = c * d0 f e :=
  (Int.mul_sub c _ _).symm

/-- For every Int scale `k` and every Int potential `f`: `9 k <= scaledResidual k f`. -/
theorem scaled_lower_bound (k : Int) (f : Fin 6 → Int) : 9 * k ≤ scaledResidual k f := by
  have h := dual_certificate_lower_bound allEdges dual unitW (fun e => k * delta e) d0
    dual_annihilates dual_bounded f
  rw [scaled_dual_pairing] at h
  exact h

/-- Representative independence: multiplying scale and numerators by `c >= 0` multiplies the scaled
    residual by `c`, so the cost per unit scale depends only on the rational potential. -/
theorem scaled_rescale (c k : Int) (hc : 0 ≤ c) (f : Fin 6 → Int) :
    scaledResidual (c * k) (fun v => c * f v) = c * scaledResidual k f := by
  unfold scaledResidual
  rw [← sumOver_mul]
  apply sumOver_congr
  intro e
  rw [d0_scale, Int.mul_assoc, ← Int.mul_sub, qabs_mul_nonneg c _ hc, Int.mul_left_comm]

/-- Representative independence: if `f / k = f' / k'` (cross-multiplied, `k, k' >= 0`), the costs per
    unit scale agree, `scaledResidual k f / k = scaledResidual k' f' / k'`. -/
theorem cost_well_defined (k k' : Int) (hk : 0 ≤ k) (hk' : 0 ≤ k') (f f' : Fin 6 → Int)
    (h : ∀ v, k' * f v = k * f' v) :
    scaledResidual k f * k' = scaledResidual k' f' * k := by
  have h1 := scaled_rescale k' k hk' f
  have h2 := scaled_rescale k k' hk f'
  have hf : (fun v => k' * f v) = (fun v => k * f' v) := funext h
  rw [hf, Int.mul_comm k' k, h2] at h1
  rw [Int.mul_comm (scaledResidual k f) k', Int.mul_comm (scaledResidual k' f') k]
  exact h1.symm

/-- At scale `k >= 0` the potential `k * a` attains `k` times the Int residual of `a`. -/
theorem scaled_at_int (k : Int) (hk : 0 ≤ k) (a : Fin 6 → Int) :
    scaledResidual k (fun v => k * a v) = k * residual a := by
  unfold scaledResidual residual
  rw [← sumOver_mul]
  apply sumOver_congr
  intro e
  rw [d0_scale, ← Int.mul_sub, qabs_mul_nonneg k _ hk, Int.mul_left_comm]

/-- The rational minimum is 9: the Int minimum of `AnnulusRepairMinimum` is not lowered by rational
    potentials. -/
theorem annulus_rational_minimum : RationalMinimum 9 := by
  refine ⟨⟨1, fun v => 1 * primal v, by decide, ?_⟩, fun k f _ => scaled_lower_bound k f⟩
  rw [scaled_at_int 1 (by decide), residual_at_primal]
  decide

theorem rational_minimum_unique (v v' : Int) (h : RationalMinimum v) (h' : RationalMinimum v') :
    v = v' := by
  obtain ⟨⟨k, f, hk, hf⟩, hlo⟩ := h
  obtain ⟨⟨k', f', hk', hf'⟩, hlo'⟩ := h'
  have h1 : v' * k ≤ v * k := by rw [← hf]; exact hlo' k f hk
  have h2 : v * k' ≤ v' * k' := by rw [← hf']; exact hlo k' f' hk'
  have h3 := Int.le_of_mul_le_mul_right h1 hk
  have h4 := Int.le_of_mul_le_mul_right h2 hk'
  omega

/-- The rational minimum is not 8 (uniqueness of the minimum value). -/
theorem annulus_rational_minimum_not_eight : ¬ RationalMinimum 8 := by
  intro h
  have := rational_minimum_unique 8 9 h annulus_rational_minimum
  omega

/-- A non-integral rational minimiser: the half primal `(0,-1,-1/2,0,-1,-1/2)`, at scale 2 the numerators
    `primal`, costs 18 / 2 = 9. -/
theorem half_primal_attains : scaledResidual 2 primal = 9 * 2 := by
  decide

/-- A second non-integral minimiser: `(0,0,0,0,0,1/2)` also costs 18 / 2 = 9. -/
theorem half_indicator_attains : scaledResidual 2 indicator5 = 9 * 2 := by
  decide

/-- The potential `(1/3,0,0,0,0,0)`. -/
def thirdIndicator0 : Fin 6 → Int
  | 0 => 1
  | _ => 0

/-- `(1/3,0,0,0,0,0)` costs 29 / 3, above the minimum 9. -/
theorem third_indicator_above : scaledResidual 3 thirdIndicator0 = 29 := by
  decide

/-- The scale must be non-negative in `scaled_at_int`: at `k = -1` the potential `-primal` has scaled
    residual 9, not `-9`. -/
theorem scaled_at_int_needs_nonneg : scaledResidual (-1) (fun v => -1 * primal v) ≠ -1 * residual primal := by
  decide

end Annulus

/-! ### Part B: the dual-witness systems of `CertificateCountermodels` over rational gauges -/

/-- The system with claims multiplied by `k`: a rational gauge `g / k` has repair cost
    `(scaleSys S k).primalObjective g / k` when `applyM` is homogeneous. -/
def scaleSys {m n : Nat} (S : DiscreteLinearSystem m n) (k : Int) : DiscreteLinearSystem m n where
  applyM := S.applyM
  curvatureK := fun i => k * S.curvatureK i
  weights := S.weights

/-- Homogeneity of the coboundary map under Int scalars. -/
def Homogeneous {m n : Nat} (S : DiscreteLinearSystem m n) : Prop :=
  ∀ (c : Int) (g : Fin n → Int) (i : Fin m), S.applyM (fun j => c * g j) i = c * S.applyM g i

/-- `v` is the optimum of the scaled problems of `S` over Int numerators at every positive scale; read as
    the optimum over all rational gauges when `applyM` is `Homogeneous` (for an affine `applyM`, see
    `affineSys`, the scaled objective is not the cost of a rational gauge). -/
def RationalOptimum {m n : Nat} (S : DiscreteLinearSystem m n) (v : Int) : Prop :=
  (∃ k g, 0 < k ∧ (scaleSys S k).primalObjective g = v * k) ∧
  ∀ k g, 0 < k → v * k ≤ (scaleSys S k).primalObjective g

theorem scaled_dualObjective {m n : Nat} (S : DiscreteLinearSystem m n) (k : Int) (Y : Fin m → Int) :
    (scaleSys S k).dualObjective Y = k * S.dualObjective Y := by
  unfold DiscreteLinearSystem.dualObjective dotProduct
  rw [← finSum_mul]
  exact finSum_congr m _ _ (fun i => Int.mul_left_comm _ _ _)

/-- Weak duality at every scale: a box-feasible cocycle `Y` gives `k <Y,K> <= ` the scaled objective of
    every Int numerator vector, for every Int `k`. -/
theorem scaled_weak_duality {m n : Nat} (S : DiscreteLinearSystem m n) (Y : Fin m → Int)
    (h_box : ∀ i, Int.natAbs (Y i) ≤ S.weights i)
    (h_cocycle : ∀ g, dotProduct Y (S.applyM g) = 0) (k : Int) (g : Fin n → Int) :
    k * S.dualObjective Y ≤ (scaleSys S k).primalObjective g := by
  have h := weak_duality_of_box_cocycle (scaleSys S k) Y h_box h_cocycle g
  rw [scaled_dualObjective] at h
  exact h

/-- Representative independence for a homogeneous system: scale and numerators multiplied by `c >= 0`
    multiply the scaled objective by `c`. -/
theorem sys_scaled_rescale {m n : Nat} (S : DiscreteLinearSystem m n) (hS : Homogeneous S)
    (c k : Int) (hc : 0 ≤ c) (g : Fin n → Int) :
    (scaleSys S (c * k)).primalObjective (fun j => c * g j) = c * (scaleSys S k).primalObjective g := by
  unfold DiscreteLinearSystem.primalObjective
  have hres : (scaleSys S (c * k)).residual (fun j => c * g j)
      = fun i => c * (scaleSys S k).residual g i := by
    funext i
    show c * k * S.curvatureK i - S.applyM (fun j => c * g j) i = c * (k * S.curvatureK i - S.applyM g i)
    rw [hS, Int.mul_assoc, Int.mul_sub]
  rw [hres]
  exact weightedL1_scale _ _ c hc

/-- Representative independence for a homogeneous system: if `g / k = g' / k'` (cross-multiplied,
    `k, k' >= 0`), the costs per unit scale agree. -/
theorem sys_cost_well_defined {m n : Nat} (S : DiscreteLinearSystem m n) (hS : Homogeneous S)
    (k k' : Int) (hk : 0 ≤ k) (hk' : 0 ≤ k') (g g' : Fin n → Int) (h : ∀ j, k' * g j = k * g' j) :
    (scaleSys S k).primalObjective g * k' = (scaleSys S k').primalObjective g' * k := by
  have h1 := sys_scaled_rescale S hS k' k hk' g
  have h2 := sys_scaled_rescale S hS k k' hk g'
  have hg : (fun j => k' * g j) = (fun j => k * g' j) := funext h
  rw [hg, Int.mul_comm k' k, h2] at h1
  rw [Int.mul_comm ((scaleSys S k).primalObjective g) k', Int.mul_comm ((scaleSys S k').primalObjective g') k]
  exact h1.symm

/-- At scale `k >= 0` the numerators `k * g` attain `k` times the Int objective of `g`. -/
theorem sys_scaled_at_int {m n : Nat} (S : DiscreteLinearSystem m n) (hS : Homogeneous S)
    (k : Int) (hk : 0 ≤ k) (g : Fin n → Int) :
    (scaleSys S k).primalObjective (fun j => k * g j) = k * S.primalObjective g := by
  unfold DiscreteLinearSystem.primalObjective
  have hres : (scaleSys S k).residual (fun j => k * g j) = fun i => k * S.residual g i := by
    funext i
    show k * S.curvatureK i - S.applyM (fun j => k * g j) i = k * (S.curvatureK i - S.applyM g i)
    rw [hS, Int.mul_sub]
  rw [hres]
  exact weightedL1_scale _ _ k hk

/-- Scale 1 is the Int problem. -/
theorem scaleSys_one_primal {m n : Nat} (S : DiscreteLinearSystem m n) (g : Fin n → Int) :
    (scaleSys S 1).primalObjective g = S.primalObjective g := by
  unfold DiscreteLinearSystem.primalObjective
  have hres : (scaleSys S 1).residual g = S.residual g := by
    funext i
    show 1 * S.curvatureK i - S.applyM g i = S.curvatureK i - S.applyM g i
    rw [Int.one_mul]
  rw [hres]
  rfl

/-- An Int certificate (box, cocycle, zero gap at `gammaStar`) certifies the optimum over all rational
    gauges, with the same value. No homogeneity is needed for this statement; homogeneity
    (`sys_scaled_rescale`) is what makes the scaled objective a function of the rational gauge. -/
theorem rational_optimum_of_certificate {m n : Nat} (S : DiscreteLinearSystem m n)
    (gammaStar : Fin n → Int) (Y : Fin m → Int)
    (h_box : ∀ i, Int.natAbs (Y i) ≤ S.weights i)
    (h_cocycle : ∀ g, dotProduct Y (S.applyM g) = 0)
    (h_gap : S.primalObjective gammaStar = S.dualObjective Y) :
    RationalOptimum S (S.primalObjective gammaStar) := by
  refine ⟨⟨1, gammaStar, by decide, ?_⟩, ?_⟩
  · rw [scaleSys_one_primal]
    omega
  · intro k g _
    have h := scaled_weak_duality S Y h_box h_cocycle k g
    rw [← h_gap, Int.mul_comm] at h
    exact h

theorem rational_optimum_unique {m n : Nat} (S : DiscreteLinearSystem m n) (v v' : Int)
    (h : RationalOptimum S v) (h' : RationalOptimum S v') : v = v' := by
  obtain ⟨⟨k, f, hk, hf⟩, hlo⟩ := h
  obtain ⟨⟨k', f', hk', hf'⟩, hlo'⟩ := h'
  have h1 : v' * k ≤ v * k := by rw [← hf]; exact hlo' k f hk
  have h2 : v * k' ≤ v' * k' := by rw [← hf']; exact hlo k' f' hk'
  have h3 := Int.le_of_mul_le_mul_right h1 hk
  have h4 := Int.le_of_mul_le_mul_right h2 hk'
  omega

/-! #### Homogeneity of the fixture coboundaries -/

theorem triangle_homogeneous (a b c : Int) : Homogeneous (triSys a b c) := by
  intro s g i
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · omega

theorem diamond_homogeneous : Homogeneous diamondSystem := by
  intro s g i
  rcases i with ⟨_ | _ | _ | _ | _ | i, hi⟩
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · omega

theorem overlap_homogeneous : Homogeneous overlapSystem := by
  intro s g i
  rcases i with ⟨_ | _ | _ | _ | _ | i, hi⟩
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · exact (Int.mul_sub s _ _).symm
  · omega

theorem intSys_homogeneous : Homogeneous intSys := by
  intro s g _
  exact Int.mul_left_comm 2 s (g 0)

/-! #### Rational optima of the fixtures -/

/-- Triangle with claims `(a,b,c)`: for every Int `a b c`, every scale `k` and every Int numerators,
    `k (a+b+c) <= ` the scaled objective (this is `triSys_lower_bound` at the claims `(ka,kb,kc)`). -/
theorem triangle_rational_lower_bound (a b c k : Int) (g : Fin 3 → Int) :
    k * (a + b + c) ≤ (scaleSys (triSys a b c) k).primalObjective g := by
  have h := scaled_weak_duality (triSys a b c) triangleWitnessY (fun _ => Nat.le_refl 1)
    triangle_witness_is_cocycle k g
  rw [triSys_dual_value] at h
  exact h

/-- The Int gauge `(0, -(b+c), -c)` leaves the residual `(a+b+c, 0, 0)`. -/
def triangleSumGauge (b c : Int) : Fin 3 → Int := vec3 0 (-(b + c)) (-c)

theorem triangle_sum_gauge_gap (a b c : Int) (hs : 0 ≤ a + b + c) :
    (triSys a b c).primalObjective (triangleSumGauge b c)
      = (triSys a b c).dualObjective triangleWitnessY := by
  simp only [DiscreteLinearSystem.dualObjective, DiscreteLinearSystem.primalObjective,
    DiscreteLinearSystem.residual, weightedL1, dotProduct, finSum, triSys, triangleSumGauge,
    triangleWitnessY, vec3, triangleCoboundary, Int.ofNat_eq_natCast]
  omega

/-- The rational optimum of the triangle is `a + b + c` exactly when `a + b + c >= 0` (sharp condition;
    `triangle_rational_optimum_needs_sum_nonneg` gives the failure at `(-5,0,0)`), attained at the Int
    gauge `triangleSumGauge b c`. -/
theorem triangle_rational_optimum (a b c : Int) (hs : 0 ≤ a + b + c) :
    RationalOptimum (triSys a b c) (a + b + c) := by
  have h := rational_optimum_of_certificate (triSys a b c)
    (triangleSumGauge b c) triangleWitnessY (fun _ => Nat.le_refl 1) triangle_witness_is_cocycle
    (triangle_sum_gauge_gap a b c hs)
  rw [triangle_sum_gauge_gap a b c hs, triSys_dual_value] at h
  exact h

/-- The sign condition is needed: for claims `(-5,0,0)` the value `-5` is not the rational optimum
    (every scaled objective is non-negative, so no point attains `-5` per unit scale). -/
theorem triangle_rational_optimum_needs_sum_nonneg : ¬ RationalOptimum (triSys (-5) 0 0) (-5 + 0 + 0) := by
  intro ⟨⟨k, g, hk, hg⟩, _⟩
  have h := scaled_weak_duality (triSys (-5) 0 0) (fun _ => 0) (fun _ => Nat.zero_le 1)
    (fun g => by simp only [dotProduct, finSum]; omega) k g
  have h0 : (triSys (-5) 0 0).dualObjective (fun _ => 0) = 0 := by decide
  rw [h0, Int.mul_zero] at h
  omega

/-- Diamond: the rational optimum is 8, the Int optimum of `diamond_optimum`. -/
theorem diamond_rational_optimum : RationalOptimum diamondSystem 8 := by
  have h := rational_optimum_of_certificate diamondSystem diamondGammaStar diamondY
    (by decide) diamond_dual_is_cocycle (by decide)
  have h8 : diamondSystem.primalObjective diamondGammaStar = 8 := by decide
  rw [h8] at h
  exact h

/-- Overlapping cycles: the rational optimum is 1, the Int optimum of `overlap_optimum`. -/
theorem overlap_rational_optimum : RationalOptimum overlapSystem 1 := by
  have h := rational_optimum_of_certificate overlapSystem (fun _ => 0) overlapC2
    (by decide) overlap_c2_is_cocycle (by decide)
  have h1 : overlapSystem.primalObjective (fun _ => 0) = 1 := by decide
  rw [h1] at h
  exact h

/-- Integrality fixture: the gauge `1/2` (numerator 1 at scale 2) repairs the claim exactly. -/
theorem integrality_half_gauge_exact : (scaleSys intSys 2).primalObjective (fun _ => 1) = 0 := by
  decide

/-- Integrality fixture: the rational optimum is 0, while the Int optimum is 1
    (`integrality_primal_ge_one`, `integrality_primal_at_zero`); so the Int minimum of the source is an
    Int-only fact and is not 1 over the rationals. -/
theorem integrality_rational_optimum : RationalOptimum intSys 0 := by
  refine ⟨⟨2, fun _ => 1, by decide, by decide⟩, ?_⟩
  intro k g _
  have h := scaled_weak_duality intSys (fun _ => 0) (fun _ => Nat.zero_le 1)
    (fun g => by simp only [dotProduct, finSum]; omega) k g
  have h0 : intSys.dualObjective (fun _ => 0) = 0 := by decide
  rw [h0] at h
  omega

theorem integrality_gap_rational_vs_int :
    RationalOptimum intSys 0 ∧ ¬ RationalOptimum intSys 1 ∧
    (∀ g : Fin 1 → Int, 1 ≤ intSys.primalObjective g) ∧ intSys.primalObjective (fun _ => 0) = 1 := by
  refine ⟨integrality_rational_optimum, ?_, integrality_primal_ge_one, integrality_primal_at_zero⟩
  intro h
  have := rational_optimum_unique intSys 0 1 integrality_rational_optimum h
  omega

/-- At scale 2 a `DualWitnessCertificateCore` exists (gauge 1, witness 0), although none exists for
    `intSys` itself (`integrality_no_certificate`). -/
def scaledIntegralityCertificate : DualWitnessCertificateCore (scaleSys intSys 2) :=
  DualWitnessCertificateCore.ofBoxCocycle (scaleSys intSys 2) (fun _ => 1) (fun _ => 0)
    (fun _ => Nat.zero_le 1) (fun g => by simp only [dotProduct, finSum]; omega) (by decide)

theorem scaled_integrality_certificate_exists :
    Nonempty (DualWitnessCertificateCore (scaleSys intSys 2)) ∧
    (DualWitnessCertificateCore intSys → False) :=
  ⟨⟨scaledIntegralityCertificate⟩, integrality_no_certificate⟩

/-! #### Negative fixtures for the scaling hypotheses -/

/-- An affine, not homogeneous, map. -/
def affineSys : DiscreteLinearSystem 1 1 where
  applyM := fun _ _ => 1
  curvatureK := fun _ => 1
  weights := fun _ => 1

/-- Homogeneity is needed in `sys_scaled_at_int`: for the affine map the numerators `2 * 0` at scale 2 cost 1,
    not `2 * 0`. -/
theorem sys_scaled_at_int_needs_homogeneous :
    ¬ Homogeneous affineSys ∧
    (scaleSys affineSys 2).primalObjective (fun j => 2 * (fun _ => (0 : Int)) j) ≠
      2 * affineSys.primalObjective (fun _ => 0) := by
  refine ⟨?_, by decide⟩
  intro h
  have := h 0 (fun _ => 0) ⟨0, by decide⟩
  revert this
  decide

/-- Non-negative scale is needed in `sys_scaled_at_int`: on the `(1,1,1)` triangle at `k = -1` the value is 3,
    not `-3`. -/
theorem sys_scaled_at_int_needs_nonneg :
    (scaleSys (triSys 1 1 1) (-1)).primalObjective (fun j => -1 * triangleGammaStar j) ≠
      -1 * (triSys 1 1 1).primalObjective triangleGammaStar := by
  decide

end WitnessedDifference.RationalRepairMinima
