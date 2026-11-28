# Phase 1 Slice 2: source inspection

Status: started, not complete. The census PR merged at
d158bc5b1b43e1e82a5d959fa6387a44b9440a84 after governance, Rust, Lean and Vercel
checks passed on its exact head, 8d4e792dc72fc560bfb7d5240f3b72941d9d8209.

The refreshed merged-main census has **4,715 Rust files**. Four files and one
Cargo target arrived on main while Slice 1 was under review; those sources are
included. The first batch has **6 completed body reviews, 5 dirty files and
9 open findings**. **4,709 files remain unreviewed.** The provider catalog is a
partial set of six inspected API capabilities, not a completed provider audit.

## Data and authority

| File | Meaning |
| --- | --- |
| [files.jsonl](files.jsonl) | Complete byte census; discovery fields stay separate from inspection. |
| [reviews.jsonl](reviews.jsonl) | Explicit file decisions bound to file IDs, source hashes and source spans. |
| [providers.jsonl](providers.jsonl) | Source-bound candidate APIs with actual contracts and unresolved differences. |
| [ownership.jsonl](ownership.jsonl) | Current ownership view: census rows joined to reviewed decisions. |
| [review_progress.json](review_progress.json) | Current counts, input hashes and remaining-file counts by directory. |

Read classification and dirty flags from ownership.jsonl. A missing decision
leaves classification and dirty null and review not_reviewed. No folder,
filename, comment, lexical match, or absence of findings automatically produces
a classification or a clean result.

Keeping the discovery census separate lets the reviewed Slice 1 generator
continue refusing to overwrite reviews. The inspection join reuses its schema,
filesystem enumeration and hashing. No second Rust parser or hashing algorithm
is introduced.

## First body-review batch

| File under code/rust | Classification | Dirty |
| --- | --- | --- |
| po/simplicial.rs | pure_math | yes |
| po/higher_cell.rs | pure_math | yes |
| po/core_types.rs | pure_math | yes |
| po/relational_spacetime.rs | pure_math | yes |
| wdp/quantum_foundations.rs | non_math | yes |
| po/mod.rs | non_math | no |

The simplicial, coordinate-block, matrix, Gaussian-rational and quaternion
findings come from their implementations. The higher-cell partial_trace slices
coordinates; it does not contract a tensor. The relational-spacetime file
aggregates supplied values and performs integer quaternion calculations; it
does not compute dihedral geometry. The quantum-foundations file combines a
physical readout model with local generic trace computation and mathematical
examples. Module declarations alone are not duplicate math implementations.

Both exported homology complex variants are candidates. They close under faces,
deduplicate and reorder the basis, whereas PO checks supplied closure and
preserves ordering and repeated simplex entries. Signed labels, resource limits
and wire validation also differ. No provider equivalence is asserted.

The full body and symbol-level findings are in the JSONL decisions. Provider
files remain pending whole-file review even when a specific API body has been
inspected. Catalog gaps mean not yet located, not proven absent. Caller leads
recorded in the findings still require estate-wide reconciliation.

## Commands and gates

Run from the repository root:

~~~powershell
$inspectionTests = 'governance/rust/math_ownership/inspection_tests'
py -3.12 -m unittest discover -s $inspectionTests -p 'test*.py' -v
py -3.12 -m governance.rust.math_ownership.inspection
py -3.12 -m governance.rust.math_ownership.inspection --check
py -3.12 -m governance.rust.math_ownership.inspection --check --require-complete
~~~

The last command intentionally fails while any file remains unreviewed. It is
a necessary review-coverage gate; passing it cannot establish semantic accuracy
or resolve unexplained ownership contexts by itself.

The join rejects orphan/duplicate decisions, changed source hashes, incorrect
IDs, out-of-range evidence, missing evidence symbols, unsupported classification
values, unbound provider candidates, and disagreement between dirty and open
findings. Provider snapshots and all Rust/Cargo input bytes are checked.
A source change requires discovery refresh and any affected review to be
revisited; the tool never silently promotes stale work to a clean review.
Input byte checks detect edits during collection, not a general locking protocol.

The inspection tests include real temporary Git/census integration, pending-row
preservation, stale unreviewed rows, source/evidence corruption, provider
bindings and dirty consistency. No Rust implementation change, extraction,
retirement, source movement, full build, or coverage result belongs to this
initial inspection batch.

## Checks performed for this initial batch

- Nine focused inspection tests passed, including real temporary Git/census
  integration and rejection of stale, missing, inconsistent or unbound data.
- The ownership view check passed with 4,715 rows and the six explicit decisions.
- The require-complete command refused closure because 4,709 rows are pending.
- Full census regeneration/check passed at merged main: 4,715 files,
  1,309 targets, 3,523 reference edges and 163 membership issues.
- Schema, source spans, source hashes, documentation links, Markdown lint and
  whitespace checks passed. The Rust Git tree is unchanged from the merge base.

## Remaining work

Inspect every remaining implementation, test, fixture, generator, inactive
module and loose file. Record actual operations and source spans, choose one of
the two classes, and identify misplaced/duplicated mathematical bodies. Expand
the provider catalog across matrices, simplices, chains/cochains, norms,
probability, groups, optimization and the other actual capabilities encountered.

Reconcile duplicate variants and ownership/caller contexts. Explicitly justify
bounded independent test oracles and domain formulas. Revise earlier decisions
when cross-file evidence changes them, preserving history in Git. No review is
complete merely because a detector found no token match.

The whole Slice 2 PR remains unfinished until every file has a current review,
every ownership context is explained and provider gaps are explicit. Production
remediation routines are reserved for Slice 3; unit coverage remains Slice 4.
