# Slice 3, batch 1: rational witness evaluation

## Source and routine

The source is Slice 2 at merge
`13ddfcd35f68b350af528a77ce3a2f2431b28e2c`. The selected finding is
`MATH-FILE-rust:fbb6659e-86a1-5219-b546-a9730f0a6611` in
`code/rust/solvers/solver_convex_finite_hull.rs`, SHA-256
`bd612e60d30dc5213442996c2c9d3c8c9fc04b0586b2b3b2b9b17b398df30c74`.
The duplicate is the private `dot` at source lines 87–89. Its sole caller is
`SeparatingWitness::evaluate`; `verify` and `value_on_decomposition` use that
evaluator. This routine was defined before changing the Rust source.

Action: **reuse_provider**. Remove the private implementation and call
`linear_algebra::exact_field::matrix::dot` directly from `evaluate`, propagating
its typed error through the existing `ConvexHullError::Matrix` conversion.
The destination implementation is `code/rust/linear_algebra/exact_field/matrix.rs`,
symbol `dot`, lines 279–292. Both APIs compute the bilinear sum of rational
products in input order, without conjugation or floating-point conversion.
No representation conversion, new dependency, public facade or provider
extension is needed: `engine_solvers` already depends on `linear_algebra`.

The old helper truncated unequal slices. Its caller already rejects unequal
lengths, so that private behavior is unreachable through the public evaluator.
Keep those checks and their precedence: reject zero denominators in the
functional, input or threshold first, then reject unequal vector lengths using
the existing domain error. The canonical API additionally checks lengths.
Keep empty equal vectors evaluating to zero, signed and arbitrary-precision
rationals, exact cancellation, family-size limits, normalization, strict
separation and witness provenance. Mathematical ownership remains `pure_math`;
only this duplicate primitive is removed.

## Verification and limits

Add focused unit tests with independently calculated rational expectations for
cancellation and large integers, empty inputs, dimension/denominator refusals
and their order, and fractional separation with a strict positive gap.
Retain the existing membership/separation/transport replay test.

Run the following focused check using the existing Cargo cache after confirming
that no other heavy build is active:

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml `
  -p engine_solvers --lib solver_convex_finite_hull::tests
```

Re-review the changed Rust file, refresh the census at a commit containing the
changed source, retain the finding ID with current caller evidence, and record
its old hash/span and new source identity in `slice3_dot_receipt.json`. Publish
the finding as resolved only after focused tests pass. Re-run the inspection
integrity tests and both census/ownership reproducibility checks. Keep the
Slice 2 checkpoint and historical repair receipts unchanged.

This batch addresses one finding in one Rust file. The canonical provider's
arithmetic implementation is unchanged. Other solver formulas and all remaining
open findings keep their existing scope. Per-file coverage measurement and the
85 percent floor remain Slice 4 work; this batch makes no coverage claim.
