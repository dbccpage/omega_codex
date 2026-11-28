# Slice 3: canonical Farkas witness pairings

The [source-bound routine](slice3_farkas_dot_routine.jsonl) precedes source
edits at merged main `eda9fbe6d`. The mathematical solver remains in its math
crate; this batch replaces only its generic private rational dot kernel with
the existing exact linear-algebra API. It is independent of PRs #641 and #643.

Call the canonical dot API directly from row feasibility and the combined RHS
certificate check. Constructor/append invariants ensure all row widths and the
RHS count; public methods check supplied lengths before rational validation.
Preserve those rules and their refusal order. Keep row feasibility's ordered
short circuit using a fallible loop. Map its unreachable provider length error
to `FeasibilityError::CertificateMismatch`; map the likewise unreachable Farkas
bound-dot length error to the existing `FarkasDefect::Length` fields. Preserve
multiplier/column/bound check order, empty sums, arbitrary precision, positive
denominators and all simplex/pivot-budget behavior. Add no forwarding API.

## Verification

The four added tests exercise fractional feasibility, weighted and large
certificates, refusal precedence, and empty or zero-dimensional systems. On the
reviewed head `466914e91`, CircleCI step 109 passed the canonical provider unit
and all nine Farkas solver units. The original pre-CI receipt records the
earlier pending state. The separate hosted record preserves the test names,
counts and raw-log hashes. [Pre-CI receipt](slice3_farkas_dot_receipt.json) ·
[Hosted verification](slice3_farkas_dot_hosted_verification.json)

Integration retained the Farkas, exact inner-product, canonical word-root,
empty-RREF, and exact-probability test groups. The solver and dot provider
match the reviewed source. After the lockfile and a linear-algebra module
changed on main, both focused Cargo selections passed on `099bb92f5`.
The next merge changed one Rust source file, in the finite-probability
crate. Locked Cargo metadata places that crate outside both test targets'
dependency graphs. Both test binaries ran again on `f89b67358`. One provider
unit and nine solver units passed. The ownership ledger resolves the Farkas
finding. Per-file unit-only coverage remains unmeasured.
[Integrated source and checks](slice3_farkas_dot_integration_verification.json)
