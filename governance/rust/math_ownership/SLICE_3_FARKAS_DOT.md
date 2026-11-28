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

Add focused literal rational feasibility, weighted Farkas, malformed-input
precedence and empty/zero-dimensional regression tests. Run the existing
provider unit test and the complete solver unit group in hosted CI. Re-review
source, regenerate the census and ownership, and verify exact raw Git input
bytes. Keep the finding open until actual focused checks pass. Historical
receipts stay frozen; no local native build resumes after the disk stop.
These tests do not establish the outstanding per-file 85 percent unit-only
coverage floor or a fresh theorem result.

Hosted execution at reviewed head `466914e91` passed the provider unit and all
nine solver units, including all four new regressions, with no selected failures
or ignores. The finding now has verified remediation and is resolved. The
receipt binds actual log bytes and every selected test name to that head.
