# Phase 1 Slice 2: source inspection

Status: file-level source inspection complete. The census PR merged at
d158bc5b1b43e1e82a5d959fa6387a44b9440a84 after governance, Rust, Lean and Vercel
checks passed on its exact head, 8d4e792dc72fc560bfb7d5240f3b72941d9d8209.

The current census has **4,717 Rust files**, and all have current source-bound
inspections: **1,673 pure_math and 3,044 non_math**, with **1,573 dirty files and
1,582 open findings**. **No files remain unreviewed.** The provider catalog is a
partial set of 23 inspected API capabilities, not a completed provider audit.
These counts describe the validated decisions in reviews.jsonl and
ownership.jsonl; classification does not depend on discovered Cargo membership.

The PR branch externally received a main merge at
1982d6f7e27ef47f9f51dc77e5c173e7ff59ea2a while this review was running.
Discovery was refreshed at that revision: two net additional Rust files,
a comparator-module rename and eight changed source files. Unchanged decisions
retain their identities and hashes; changed-source decisions are excluded until
reinspection. The [refresh delta](census_refresh_delta.json) preserves the old
decisions and identifies the affected paths. The original merged-main census
had 4,715 files; its first six reviews remain part of the current view.

## Data and authority

| File | Meaning |
| --- | --- |
| [files.jsonl](files.jsonl) | Complete byte census; discovery fields stay separate from inspection. |
| [reviews.jsonl](reviews.jsonl) | Explicit file decisions bound to file IDs, source hashes and source spans. |
| [providers.jsonl](providers.jsonl) | Source-bound candidate APIs with actual contracts and unresolved differences. |
| [ownership.jsonl](ownership.jsonl) | Current ownership view: census rows joined to reviewed decisions. |
| [review_progress.json](review_progress.json) | Current counts, input hashes and remaining-file counts by directory. |
| [batch_checkpoint.json](batch_checkpoint.json) | Hashes and accepted counts of the worker snapshots used for this publication. |

Read classification and dirty flags from ownership.jsonl. A missing decision
leaves classification and dirty null and review not_reviewed. No folder,
filename, comment, lexical match, or absence of findings automatically produces
a classification or a clean result.

A zero-byte Rust source uses the following file-level evidence marker:
`symbol: null`, `start_line: 1`, `end_line: 1`. This records inspection of the
empty file and does not assert that a source row or declaration exists. Empty
evidence lists, other coordinates and non-null symbols remain invalid for a
completed empty-file review. Nonempty files retain normal LF row validation.

Keeping the discovery census separate lets the reviewed Slice 1 generator
continue refusing to overwrite reviews. The inspection join reuses its schema,
filesystem enumeration and hashing. No second Rust parser or hashing algorithm
is introduced.

## Inspection method

The user authorized parallel review of disjoint file groups. Small files are
read as complete executable bodies. Larger files are inspected through a
whole-file Rust syntax-tree declaration/call inventory and focused bodies that
establish their actual purpose and mathematical ownership. Comments may be
omitted from the reading view. Literal mutation replacements and fixture data
may be represented as data; embedded executable drivers and kernels require
code inspection. A filename or keyword match never substitutes for this pass.

Review complete means the file-level ownership pass is recorded at its current
source hash. It does not mean every mathematical capability has been cataloged,
every numerical result is correct, or every possible duplicate has been proved
equivalent. A single supported open ownership finding is enough to make a file
dirty. Provider calls, domain-specific scalar laws, ordinary record counting
and input-format checks do not automatically become contraband. Independent
bounded test oracles need an explicit source-local justification.

Classification follows executable purpose: abstract algebra, topology,
probability, geometry and formal computation can be pure_math even when a file
has a physical name. Physical models, operational policy, custody and adapters
are non_math even when they call mathematical providers. Dirty is independent
of this split. An owned mathematical algorithm is not dirty merely because it
uses a familiar technique; an open finding identifies a reusable lower-level
kernel or a concrete parallel implementation and records contract differences.

The batches identify generic algebra, graphs, cochains, simplices, probability,
norms and optimization hidden in application/physics/checker modules. They also
inspect provider crates: for example, pfp_exact.rs in the probability crate
contains another matrix carrier and elimination kernel, and several math
modules define additional rational-normalization carriers. Named shells and
arithmetic metadata witnesses are described at their actual executable scope.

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

The full body and symbol-level findings are in the JSONL decisions. A catalog
API inspection alone does not complete the file-level review; consult the
matching ownership row for its current status. Catalog gaps mean not yet
located, not proven absent. Caller leads recorded in the findings still
require estate-wide reconciliation.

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
inspection slice.

## Checks performed for this initial batch

- Nine focused inspection tests passed, including real temporary Git/census
  integration and rejection of stale, missing, inconsistent or unbound data.
- The ownership view check passed with 4,715 rows and the six explicit decisions.
- The require-complete command refused closure because 4,709 rows are pending.
- Full census regeneration/check passed at merged main: 4,715 files,
  1,309 targets, 3,523 reference edges and 163 membership issues.
- Schema, source spans, source hashes, documentation links, Markdown lint and
  whitespace checks passed. The Rust Git tree is unchanged from the merge base.

## Current checkpoint verification

The join passed against every Rust/Cargo blob at the refreshed source revision,
then regenerated ownership.jsonl with the existing on-disk collection checks.
Those checks validate the census artifact/tool bindings, every current source
hash, review IDs, evidence spans, classifications, dirty/open consistency and
candidate-provider references. Twelve focused inspection integrity tests passed,
including a Rust-parser regression for LF row coordinates when control or
Unicode separators occur inside a source row. The source set is unchanged by
this audit.
The final `--check --require-complete` command passed with 4,717 current
reviews and zero pending rows. On-disk regeneration with `--require-complete`
also passed. The twelve focused tests passed in 1.284 seconds, including two new
empty-file regressions. Both new tests failed against the pre-repair validator.
The integration regression collects a real temporary Git/census fixture containing
a zero-byte module and a one-LF module, then regenerates and checks it through
`--require-complete` and `--check --require-complete`.

The review repair also records parallel BigInt Smith-form and sparse-column
matrix families in both algebraic_fields/smith_form.rs and
linear_algebra/smith_normal_form.rs. Four candidate capability entries describe
their common representations and different workspace/output limits, allocation
and refusal contracts. One formerly clean file is now dirty; four ownership
findings were added without changing source bytes, IDs or classifications. No
canonical implementation is selected by this inspection correction.

## Handoff to Slice 3

The file-level pass covers implementations, tests, fixtures, generators,
inactive modules and loose files in the frozen census. Each current path has
one explicit classification and a description of actual operations, bound to
its source hash. The 163 syntactic Cargo membership issues remain discovery
diagnostics; inspection does not resolve compilation or feature reachability.

Dirty findings identify the source capability and explain the ownership issue.
Candidate providers are suggestions with contract comparisons, not approved
replacements. A null candidate means that a suitable API has not yet been
located in the partial catalog; it does not establish that none exists.

Slice 3 must reconcile owners and callers, compare scalar domains, dimensions,
ordering, resource ceilings, refusal behavior and witness/certificate contracts,
and choose extraction or reuse routines. Independent bounded test oracles have
explicit justifications, and earlier decisions can be revised when cross-file
evidence changes them, preserving their history in Git.

All remediation fields remain null. No Rust source was changed, moved or
renamed. Production remediation belongs to Slice 3; unit coverage remains
Slice 4. This completed ownership inspection is not an exhaustive numerical
correctness audit, proof of provider equivalence or a coverage measurement.
