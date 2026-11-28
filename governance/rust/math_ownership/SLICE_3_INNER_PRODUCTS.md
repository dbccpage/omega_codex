# Slice 3: canonical exact inner products

The base is merged PR #628 at
`98aed97caaf220398c84200fc10f9e8c65b0c928`. The
[source-bound routines](slice3_inner_product_routines.jsonl) precede Rust edits.
Two local rational dot products duplicate the existing canonical API
`linear_algebra::exact_field::matrix::dot`.

The LP certifier calls its helper for row feasibility and two objectives.
Its public entry point checks every vector/row width first. Replace the
short-circuit row predicate with an ordered fallible loop and call the provider
directly. Map provider length refusal to the existing `Infeasible` outcome;
that path remains unreachable after the existing guards. Preserve negative
variable, primal inequality, dual inequality and objective-gap precedence.
Declare the already-workspace linear-algebra crate as a normal math dependency.

The Lorentz module has four calls: hyperboloid validation, direction validation,
composed gamma and rapidity ratio. Self-pairs already have equal lengths, and
composed gamma checks matching lengths and at least two coordinates. Propagate
the provider result through the existing matrix-error conversion. The Option
helper converts a self-dot result with `.ok()?`; retain `None` for an empty
point and a nonsquare speed, and the existing singleton result. Existing scalar
construction and validation rules remain the terms of these callers.

Remove both private helper bodies; add no forwarding API. Preserve all other
existing function bodies and all mathematical/Lean statements. Add focused
unit tests for literal LP objectives, zero dimensions, malformed shapes,
feasibility/gap precedence, literal boosts, scalar/small-shape cases and refusal
order. Run the existing provider unit test, complete selected certifier/Lorentz
unit groups and both Lorentz integration targets in hosted CI. No local native
build resumes after the recorded disk stop.

Re-review all changed source, refresh discovery and ownership, rescan for both
removed helpers and all seven direct provider calls, and verify raw Git bytes.
Keep both findings open until the actual focused commands pass. Historical
receipts remain frozen. These tests do not discharge theorem obligations or
measure the per-file 85 percent unit-only coverage floor.
