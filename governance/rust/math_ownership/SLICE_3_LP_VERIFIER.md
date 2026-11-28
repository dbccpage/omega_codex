# Slice 3: move generic LP verification into mathematics

The [routines](slice3_lp_verifier_routines.jsonl) bind both current Core
findings before editing. The planning base is PR #641's verified-source
publication `1643e2d52`; this local follow-up will target main only after that
PR merges. Its original dot receipt and pre-edit routines stay frozen.

Create the missing max-form primal/dual pair-verification capability in the
existing `engine_solvers` math crate before changing Core. The math function
checks `x,y >= 0`, `A x <= b`, `A^T y >= c` and matching objectives. It returns
only the two exact rational objective values or one of the existing mathematical
refusal meanings. Existing quotient-L1 and equality-standard-form APIs do not
silently substitute for this contract.

Core keeps its public constructor, argument conversion order, witness clones,
error variants and certificate/authority metadata. It delegates the entire
mathematical check to the new API. Preserve shape-first, negative-variable,
primal-row, dual-column and objective-gap ordering; retain all zero dimensions,
signed coefficients/bounds and arbitrary precision. No new raw-rational
validation is introduced, and no theorem or authority status is promoted.

Use canonical matrix::dot for all four kinds of pairing. A single temporary
column vector adapts the nested input rows for the dual check; it adds no
parallel scalar/matrix type or arithmetic implementation. The resolved old
dot finding stays structurally resolved and its caller evidence is refreshed.
The LP finding stays open until actual focused checks pass.

Add direct math regressions for literal objectives, signed data, negative
variables, all shape families, empty/zero-row/zero-column cases, ordered
feasibility/gap refusal and shape-before-malformed-scalar behavior. Retain the
complete seven-test Core group and canonical provider test. Re-review all
changed source, inspect dependency direction, regenerate census/ownership and
verify raw Git input bytes. No local native build resumes after the disk stop;
per-file 85 percent unit-only coverage remains outstanding.
