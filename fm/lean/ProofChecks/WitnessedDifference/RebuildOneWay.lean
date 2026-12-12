import WitnessedDifference.PointingFloor
import Aleph.«1.1.0.0.130.OneWayReading»

/-!
# The one-way rebuild is the pointing-floor rebuild

Source: `rebuild_o_iff` in `lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean`
(N8 of the referee answer
`dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md`,
2026-11-11). Formal distinction only. No operational specification and no performed
witnessing.

DER-331 proves the same biconditional under the name `OneWay`
(`rebuild_oneway_iff`). DER-705 defines the reading `O` and does not state the
rebuild. This module records that the two predicates are the same proposition, so
N8 is the theorem already checked as `rebuild_oneway_iff`. It does not add a
column to the matrix of DER-103 and it does not decide the four open cells into
`Bl` (OWE-44). No comparison class and no cost measure is fixed, so nothing here
is a minimum.
-/

namespace WitnessedDifference.RebuildOneWay

open WitnessedDifference.NineReadings
open WitnessedDifference.PointingFloor
open WitnessedDifference.OneWayReading

/-- The one-way reading `O` of DER-705 is the predicate `OneWay` of DER-331. -/
theorem o_iff_oneway (S : Setting) : O S ↔ OneWay S := by
  unfold O OneWay
  exact Iff.rfl

/-- The least relation on a supplied pair is one-way exactly when the endpoints differ.
This is N8, by the agreement above and `rebuild_oneway_iff`. -/
theorem rebuild_o_iff (X : Type) (a b : X) : O (rebuild X a b) ↔ a ≠ b :=
  (o_iff_oneway (rebuild X a b)).trans (rebuild_oneway_iff X a b)

end WitnessedDifference.RebuildOneWay
