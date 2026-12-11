import Aleph.«0.4.1.6.0.SignedCoordinateGauge»
import Aleph.«0.4.1.8.0.AlternatingRing»
import Aleph.«0.4.1.9.0.QuotientDistance»
import Aleph.«0.4.2.4.0.LipschitzDefect»
import Aleph.«0.4.2.7.0.SpectralSchatten»
import Aleph.«0.4.2.8.0.ShortTimeFactors»
import Aleph.«0.4.2.9.0.JordanQuaternion»
import ProjectionObstruction.Curvature.SU2Curvature
import ProjectionObstruction.Factorization.ShortTimeJets
import ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1
import ProjectionObstruction.OperatorNorm.SchattenOrthogonal

/-!
# Bridge from the Init Aleph cores to the Math projection library

Aleph stays Init-only. This module lives under `fm/lean/Math/` and imports both
sides. It checks that the shared integer witnesses agree.

The real-coordinate Theorem 1, with `Fin k → ℝ` and `Rat`-free absolute values,
is already `PaperGS003.coord_real_l1_weighted_sum` in
`Imported.CoordinateWiseAdditivity.Gs003CoordinateL1`. That file imports
Mathlib, so this Init bridge does not import it. The Aleph integer and `Rat`
gauges are the Init reading of the same decomposition.

`ProjectionObstruction.Factorization.ShortTimeJets` already has the integer
matrix jets, Kronecker (tensor) norm multiplicativity, the reverse triangle,
and the concrete commutator-degree bounds. `SU2Curvature` has the quaternion
plaquette defect. `SchattenOrthogonal` has the singular-value 1-norm.
`DiscreteCoordinateL1` has the natural-number counterexamples.

AuthorityEffect: None.
-/

namespace ProjectionObstruction.AlephBridge

open Aleph.SignedCoordinateGauge
open Aleph.AlternatingRing
open Aleph.QuotientDistance
open Aleph.ShortTimeFactors
open Aleph.JordanQuaternion
open Aleph.SpectralSchatten

theorem l1_counterexamples_agree :
    And
      (¬ ∃ w : Nat, ∀ x y : Int, l2sq x y = w * (x.natAbs + y.natAbs))
      (¬ ∃ w : Nat, ∀ x y : Nat, x ^ 2 + y ^ 2 = w * (x + y)) :=
  And.intro l2sq_not_scalar_l1
    _root_.ProjectionObstruction.GaugeRigidity.ce1_quadratic_not_l1_scalar

theorem schatten_square_agrees :
    schatten2Sq (directSum { vals := [3] } { vals := [4] }) = 25 ∧
      ProjectionObstruction.OperatorNorm.SpectralProfile.schatten2Sq
        (ProjectionObstruction.OperatorNorm.SpectralProfile.directSum
          { vals := [3] } { vals := [4] }) = 25 := by
  decide

theorem quaternion_defect_agrees :
    (Aleph.JordanQuaternion.curvatureDefect Aleph.JordanQuaternion.commutatorLoop = 2) ∧
      (_root_.ProjectionObstruction.Curvature.Quat.curvatureDefect
        _root_.ProjectionObstruction.Curvature.Quat.commutatorLoop = 2) :=
  And.intro commutator_defect
    _root_.ProjectionObstruction.Curvature.Quat.non_abelian_curvature_defect

theorem short_time_constants_agree :
    And (24 + 8 + 2 * 4 + 8 = 48)
      (And (_root_.ProjectionObstruction.Factorization.remainderFactor 1 = 24) (48 / 2 = 24)) :=
  And.intro product_rule_sum_eq_48
    (And.intro _root_.ProjectionObstruction.Factorization.first_remainder half_curvature)

theorem quotient_distance_is_two : phi = 2 :=
  phi_eq_two

theorem ring_prefactors :
    prefactorNum 4 = 1 ∧ prefactorDen 4 = 8 ∧
      prefactorNum 6 = -1 ∧ prefactorDen 6 = 32 := by
  decide

/-- The product-retraction constant in the Init transfer: `1 + 2 = 3`. -/
theorem product_retraction_constant (ε : Nat) : (1 + 2) * ε = 3 * ε := by
  omega

theorem transfer_uses_constant_three {E : Type} (D : Aleph.LipschitzDefect.Dist E)
    (P : E → E) (ρ σ : E)
    (hLip : D.dist (P ρ) (P σ) ≤ 2 * D.dist ρ σ) :
    Aleph.LipschitzDefect.defect D P σ ≤
      Aleph.LipschitzDefect.defect D P ρ + 3 * D.dist ρ σ :=
  Aleph.LipschitzDefect.transfer_K_three D P ρ σ hLip

#print axioms l1_counterexamples_agree
#print axioms schatten_square_agrees
#print axioms quaternion_defect_agrees
#print axioms short_time_constants_agree
#print axioms transfer_uses_constant_three

end ProjectionObstruction.AlephBridge
