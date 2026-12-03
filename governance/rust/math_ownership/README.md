# Rust mathematical ownership: current file census

Slice 1 records every authored Rust file under code/rust. It does not classify
mathematics, mark ownership violations, remove implementations, or measure
coverage. Those are the later slices in [the Phase 1 plan](PHASE_1.md).

The current census contains **4,728 Rust files** and **1,316 Cargo targets**
across **92 workspace packages**. The generated membership records
report 4,643 routed files, 85 without a discovered route and
132 explicit membership issues. These counts describe source revision
`7476249951e35f05f5bc57f286dc2e1bf52335ae`. Historical refresh decisions and receipts remain unchanged.

Slice 2 has completed its [file-level source inspection](INSPECTION.md).
Its classifications and dirty flags are in [ownership.jsonl](ownership.jsonl);
reviews stay separate
from discovery so unreviewed files cannot become implicitly clean.

Slice 5 traces those file and finding IDs through later Rust moves and tested successors. The two replayable checkpoints retain 1,516 open findings in the historical cohort. [Reconciliation and per-ID reports](reconciliation/README.md)

Slice 3 has begun with [one rational dot-product routine](SLICE_3_DOT.md).
The [batch receipt](slice3_dot_receipt.json) records the original source and
finding, the replacement caller, checks and artifact hashes. Resolved findings
retain their IDs and current source evidence in the ownership ledger. Proposed
routines leave findings open and files dirty; a resolved finding requires a
verified routine. Provider reuse also requires a current catalog entry, a
contract comparison and a verified provider matching the routine destination.
These publication checks validate records; recorded commands and labels alone
do not establish mathematical correctness or coverage.

The Stinespring verifier uses the shared exact dot product for both column
norms and their cross term. Its [successor record](stinespring_dot_successor.json)
tracks finding `SCIENCES-76c7732b-e952-523a-b3a0-c4884fc30bb2-1` from the
open row at census revision `747624995` through the tested caller and provider.
The verifier also checks the supplied amplitude sum against the second norm.
The [independent Rust 1.99 review](../../../operations/cicd/receipts/stinespring/stinespring_dot_successor_review.json)
records which tests fail when the amplitude check is removed or the refusal
order is reversed. The successor record above retains the Rust 1.100 run.

The [quantum module-route prerequisite](QM_MODULE_ROUTES.md) repairs 34
flattening-related paths and adds an explicit quantum-library check to CI.
Its [receipt](quantum_module_routes_receipt.json) records native compilation,
source and graph changes; all four affected math findings remain open.

The [checked-GCD batch](SLICE_3_GCD.md) defines 27 source-bound remediation
routines and adds a combined consumer test target. Three provider unit tests
and all 114 consumer tests passed, including all 27 source modules and six
refusal regressions. Its [receipt](slice3_gcd_receipt.json) records the exact
hosted result; all 27 selected findings now have verified remediation and are
resolved. The integration result is separate from unit-only line coverage.

The [WDP source-binding prerequisite](WDP_SOURCE_BINDINGS.md) repairs the
workspace lockfile include and names current files in its digest map. The
[publication receipt](wdp_source_bindings_receipt.json) is its frozen pre-CI
snapshot. The [hosted verification](wdp_source_bindings_verification.json)
records the passing runtime compilation and filesystem-backed binding test
at PR #628's exact reviewed head. No math finding is closed by that
prerequisite.

The [physics GCD batch](SLICE_3_WEYL.md) replaces the Weyl determinant check
with the existing number-theory API and retires an unused CLI-test copy.
Its [receipt](slice3_weyl_receipt.json) records three source re-reviews and
nine passing focused tests: one provider unit test, four Weyl unit tests and
four CLI integration tests. Both selected findings are resolved through verified
routines; per-file unit-only line coverage remains unmeasured.

The [post-Weyl GCD integration](GCD_POST_WEYL.md) joins the two verified
parents, preserves all 29 resolutions and refreshes the combined source audit.
Its [publication receipt](gcd_post_weyl_integration.json) is the frozen pre-CI
snapshot. The separate [completed verification](gcd_post_weyl_verification.json)
records all four green checks and 127 passing selected tests at reviewed head
`8f3cfe594`, followed by verified merge `eda9fbe6d`. Earlier batch receipts
remain frozen at their original tested snapshots.

The [exact inner-product batch](SLICE_3_INNER_PRODUCTS.md) replaces two private
rational dot kernels with seven direct canonical calls, preserving caller
shape checks and refusal order. Its [receipt](slice3_inner_product_receipt.json)
records 39 passing selected methods: 12 unit and 27 integration tests. Both
selected dot findings have verified remediation and are resolved. A
separate generic max-form LP ownership finding remains open in the certifier,
which stays dirty after dot remediation.

The [canonical-word root batch](SLICE_3_CANONICAL_WORD_ROOT.md) retires a
private u128 root search and uses the actual checked number-theory API directly.
It preserves all inverse checks and the upper-shell overflow refusal. Two new
caller units join a seven-unit selection. Its original
[receipt](slice3_canonical_word_root_receipt.json) preserves the publication
state; the [local verification](canonical_word_root_local_verification.json)
records all seven units passing and closes the finding.

The [empty-RREF prerequisite](SLICE_3_EMPTY_RREF.md) has 30 passing local unit
methods, including extreme zero-area shapes. It leaves PO matrix remediation
open and uses the existing sealed rational reduction implementation.

The [probability-moment power batch](SLICE_3_PROBABILITY_POWER.md) retires the
simplex module's private scalar exponentiation and uses the canonical Rational
constructor and actual unsigned power trait. It preserves the full u32 exponent
range and reduces accepted raw fractions before powering. Three new unit methods
join the 22-method simplex group. Its original
[receipt](slice3_probability_power_receipt.json) preserves the publication
state;
the [local verification](probability_power_local_verification.json) records all
22 units passing and closes the finding.

The [Farkas solver](SLICE_3_FARKAS_DOT.md) uses the canonical rational dot
product for both feasibility and certificate bounds. One provider unit and nine
solver units passed on the reviewed branch and again on the integrated source.
The solver finding is resolved. The [pre-CI
receipt](slice3_farkas_dot_receipt.json),
[hosted results](slice3_farkas_dot_hosted_verification.json) and
[integration results](slice3_farkas_dot_integration_verification.json)
identify the source and checks for each stage.

The [diagonal-state probability batch](SLICE_3_DIAGONAL_PROBABILITY.md) replaces
GS-003's private simplex validation and half-L1 distance with the existing exact
finite-probability APIs. Five new caller unit methods, three existing provider
unit methods and five port integration methods passed locally. The original
[receipt](slice3_diagonal_probability_receipt.json) preserves publication state;
the [local verification](diagonal_probability_local_verification.json) closes
the finding. Physical interpretation remains in quantum physics.

The [science unsigned-GCD batch](SLICE_3_SCIENCE_GCD.md) replaces 14 private
Euclidean kernels with 15 native-u64 number-theory calls. Its source-bound
[routines](slice3_science_gcd_routines.jsonl) precede edits. The
[receipt](slice3_science_gcd_receipt.json) records 43 passing selected unit
methods, including both provider units and all 14 new domain regressions. All
14 findings have verified remediation and are resolved.

The [post-inner-product science integration](SCIENCE_POST_INNER_PRODUCTS.md)
joins verified parents without changing their mathematical source bodies. Its
[integration receipt](science_post_inner_products_integration.json) gives the
bindings used before the combined run. Its [execution
record](science_post_inner_products_verification.json) gives the subsequent
results. The [final dot-publication
verification](inner_product_publication_verification.json)
records PR #641's repeated 39-test pass and observed merge.

The [science reconciliation](science_gcd_reconciliation_verification.json)
records 80 local unit passes at its original combined source: 43 science, seven
canonical-root and 30 empty-RREF methods. The [current integration
record](science_gcd_current_integration_local_verification.json)
separately proves the unchanged dependency closures and reuses the 43 science
unit passes.

The [holonomy GCD batch](SLICE_3_HOLONOMY_GCD.md) retires one private u64
Euclidean loop in exact Smith-form class counts and calls the actual
number-theory API. Two provider and two consumer unit methods passed locally.
The [local verification](holonomy_gcd_local_verification.json) closes the
finding while preserving the original routine and publication receipt. All
fifty-four other original function bodies remain unchanged.

The [functional sum batch](SLICE_3_FUNCTIONAL_SUM.md) uses the actual canonical
math owner while preserving its recorded caller contracts. 7 local unit and 0
integration methods passed, with zero failed or ignored. Its [local
verification](functional_sum_local_verification.json) records the exact source
and raw logs, preserves original publication/hosted evidence, and verifies the
selected remediation. Per-file unit-only coverage remains unmeasured.

The [bounded binomial batch](SLICE_3_BOUNDED_BINOMIALS.md) replaces private
coefficient kernels in NMR and the H3 integration oracle with the actual
combinatorics API. Seven local unit methods and one integration method passed,
with zero failed or ignored. The [local
verification](bounded_binomial_local_verification.json) closes both findings and
preserves the original plans and publication receipt. Chemistry remains the
owner of the physical multiplet interpretation.

The [PO Gaussian batch](SLICE_3_PO_GAUSSIAN.md) uses the actual canonical math
owner while preserving its recorded caller contracts. 3 local unit and 2
integration methods passed, with zero failed or ignored. Its [local
verification](po_gaussian_local_verification.json) records the exact source and
raw logs, preserves original publication/hosted evidence, and verifies the
selected remediation. Per-file unit-only coverage remains unmeasured.

The [current Gaussian
integration](po_gaussian_current_integration_local_verification.json) separately
records two port methods rerun after PR #622 added kernel source, with three
unchanged provider units retained under an exact dependency comparison. The
[upstream ownership refresh](po_gaussian_upstream_source_review.json) inspects
19 changed files and three additions, leaving six new generic-math findings
open. All 4,723 files have current ownership decisions.

The [max-form LP verifier batch](SLICE_3_LP_VERIFIER.md) uses the actual
canonical math owner while preserving its recorded caller contracts. 14 local
unit and 0 integration methods passed, with zero failed or ignored. Its [local
verification](lp_verifier_local_verification.json) records the exact source and
raw logs, preserves original publication/hosted evidence, and verifies the
selected remediation. Per-file unit-only coverage remains unmeasured.

The [standard-form LP dot batch](SLICE_3_STANDARD_LP_DOT.md) uses the actual
canonical math owner while preserving its recorded caller contracts. 8 local
unit and 0 integration methods passed, with zero failed or ignored. Its [local
verification](standard_lp_dot_local_verification.json) records the exact source
and raw logs, preserves original publication/hosted evidence, and verifies the
selected remediation. Per-file unit-only coverage remains unmeasured.

The [Core rational batch](SLICE_3_CORE_RATIONAL_NORMALIZATION.md) retires three
private reduction/GCD loops using the actual existing canonical rational
constructor. Sixteen local unit methods passed, zero failed or ignored,
including six new regressions. Its [local
verification](core_rational_local_verification.json) records the exact source
and raw logs while the pre-edit routines and source publication remain frozen.
Fifty-seven other original function bodies and all dependency files are
unchanged. Per-file unit-only coverage remains unmeasured.

The [coverage and quorum GCD batch](SLICE_3_COVERAGE_QUORUM_GCD.md) retires two
private u64 Euclidean kernels with direct canonical number-theory calls,
preserving domain guard order and full-width values. Eleven local unit methods
passed, zero failed or ignored, including four new caller regressions. Its
[local verification](coverage_quorum_gcd_local_verification.json) preserves
source-bound plans and publication evidence. Sixteen other original function
bodies are unchanged; only one direct existing-package dependency edge is added.
Unit-only coverage remains unmeasured.

The [mutation-suite ratio GCD batch](SLICE_3_MUTATION_RATIO_GCD.md) retires one
private u64 kernel with the actual number-theory API. Seven selected local unit
methods passed, zero failed or ignored, including two new ratio/JSON
regressions. Zero-denominator string 0, full-width spelling, all nine other
original functions and Cargo files remain unchanged. Its [local
verification](mutation_ratio_gcd_local_verification.json) preserves the source
publication and the initial compiler stop at the disk threshold; the completed
retry used one CPU core. No optimizer correctness or unit-only coverage claim is
made.

The [bounded weighted-cover batch](SLICE_3_WEIGHTED_COVER.md) extracts the
generic subset optimizer into the actual math solver crate and repairs its
reproduced pre-existing redundant-transition overflow. Thirteen selected local
unit methods passed, zero failed or ignored, including independent bounded
subset enumeration and public JSON/refusal regressions. Domain conversion,
stable first-reached witness, all nineteen other original functions and Cargo
files are retained. Its [local
verification](weighted_cover_local_verification.json) preserves the pre-edit
routine, historical counterexample and source publication. Per-file unit-only
coverage remains unmeasured.

The [signed and unsigned GCD consumer batch](SLICE_3_SCALAR_GCD_CONSUMERS.md)
retires two private signed loops and one inline unsigned loop using actual
existing number-theory APIs. Fifteen focused local units passed, zero failed or
ignored, including six new signed/full-width/refusal-order regressions. Domain
guards, typed errors, thirteen other old functions and provider source stay
unchanged. One already locked normal Core types dependency edge is added, with
no new package or reverse path. Its [local
verification](scalar_gcd_consumers_local_verification.json) preserves
source-bound routines and the original publication. Per-file unit-only coverage
remains unmeasured.

The [wide signed GCD batch](SLICE_3_WIDE_GCD_CONSUMERS.md) adds the actual
checked i128 API without narrowing and retires two domain kernels in biology
selection and information economics. Eighteen selected local units passed, zero
failed or ignored, including seven new wide/sign/zero/refusal and independent
divisor-search methods. All fifty-four old provider and twenty-two other caller
functions, the entire old math source prefix and Cargo files remain unchanged.
Five catalog rows are rebound by the prefix proof. Its [local
verification](wide_gcd_consumers_local_verification.json) preserves the source
publication and original routines. Per-file unit-only coverage remains
unmeasured.

The [wide GCD adapter batch](SLICE_3_WIDE_GCD_ADAPTERS.md) reuses the canonical
i128 API in Lie theory and quality-pool normalization, retiring two private
kernels. Thirteen selected local units passed, zero failed or ignored, including
four new wide/sign/zero/error-payload regressions. BothZero/Determinant,
accepted-count/MIN precedence and exact error payloads are preserved. Thirty-two
other old functions, provider, Cargo and arbitrage source remain unchanged. Its
[local verification](wide_gcd_adapters_local_verification.json) records host
locking and cache provenance. The broader arbitrage finding remains open;
per-file unit-only coverage is unmeasured.

The [arbitrage rational batch](SLICE_3_ARBITRAGE_RATIONAL.md) extracts the
complete scalar carrier, normalization and checked products into actual
number-theory code backed by the locked library. Fourteen selected package units
passed, zero failed or ignored, including eight new oracle/boundary/adapter
methods. Raw component-product overflow remains refused before
cross-cancellation. Thirteen other caller and six old root functions, graph code
and Cargo files are retained. Its [local
verification](arbitrage_rational_local_verification.json) preserves source
custody and the separate reverse-edge counterexample. The generic graph finding
stays open, so the economics file remains dirty; per-file unit-only coverage is
unmeasured.

The [graph-potential batch](SLICE_3_GRAPH_POTENTIALS.md) retires the economics
graph kernels and reuses canonical holonomy bidirectional transport and cycle
consistency through an actual bounded math solver. The reverse-edge false
refusal is repaired. Nineteen selected local package units passed, including
independent witness search over 4,096 three-node graphs. Native product overflow
remains a bounded refusal; coverage is unmeasured.

The [QM totient batch](SLICE_3_QM_TOTIENT.md) retires duplicate campaign number
theory in favor of the actual canonical usize API. The stopped monolithic QM
attempt is preserved. A direct actual-source NT test target now supplies the
focused check: one provider unit and two integration methods passed in the
preserved native handoff. Their exact matching source/manifests/lockfile were
checked for the [completed ownership review](qm_totient_review_completion.json).
The selected finding is resolved. No source is copied or moved, and no complete
QM crate build is claimed.

The Slice 2 checkpoint and repair receipts remain historical snapshots.
[review_progress.json](review_progress.json) gives current aggregate counts.

## Files

- [files.jsonl](files.jsonl): one current record per Rust path, using the
  [file-record schema](file_record.schema.json). Each record has an ID, path,
  basename, byte SHA-256, size, role, Cargo references, and empty review fields.
- [census_manifest.json](census_manifest.json): source revision, prerequisite
  merge, counts, input and artifact hashes, exclusions, links, and limitations.
- [exclusions.json](exclusions.json): the named directory exclusions.
- [git_census.jsonl](git_census.jsonl): independent Git reconciliation for Rust
  source and Cargo manifests/lockfiles, including ignored and untracked files.
- [cargo_targets.jsonl](cargo_targets.jsonl): Cargo's declared workspace targets,
  with normalized paths, kinds, and required features.
- [cargo_references.jsonl](cargo_references.jsonl): literal module/include
  references with source lines. These are source references, not compiled edges.
- [membership_issues.jsonl](membership_issues.jsonl): missing/ambiguous modules,
  expression includes, macro definitions, conditional path attributes, and
  parser gaps requiring inspection.

Older inventories, relocation maps, and the illustrative
[file record](file_record.example.jsonl) remain historical or illustrative
records. They are not substituted for this ledger.

## Run and verify

Use Python 3.12 and the versions in [requirements.txt](requirements.txt).
The implementation uses Python's standard SHA-256 and JSON libraries and the
Tree-sitter Rust grammar. The older Rust scanner implements its own hash and
lexical parser; the historical physics generator selects by names and tokens
and assigns nearest-manifest ownership. Neither supplies this census's
ignore-independent enumeration and actual source-reference graph. They remain
unchanged rather than copying those implementations into another scanner.

From the repository root:

~~~powershell
py -3.12 -m pip install -r governance/rust/math_ownership/requirements.txt
$env:RUSTC_FOR_REVIEW = (Get-Command rustc).Source
$censusTests = 'governance/rust/math_ownership/tests'
py -3.12 -m unittest discover -s $censusTests -p 'test*.py' -v
py -3.12 governance/rust/math_ownership/census.py
py -3.12 governance/rust/math_ownership/census.py --check
~~~

Installation is only needed when the pinned dependencies are absent.
Generation calls offline, locked Cargo metadata with no dependencies; it does
not compile any Rust or Lean code. The isolated tests create a small Cargo
workspace with no dependencies and generate its lockfile without compiling.
With RUSTC_FOR_REVIEW set, the graph regressions also compile twelve tiny
standalone Rust fixtures, including decoy files that must never be loaded.
See [the review repairs](REVIEW_REPAIRS.md) for their provenance and results.

Run the scanner located in the checkout being scanned. The optional root
argument may name that same checkout; selecting a different checkout is
explicitly rejected before enumeration.

The check command recomputes the census and compares every artifact byte for
byte, including the manifest. It accepts a descendant of the recorded source
revision when all recorded inputs and observations still match. A changed
source, missing/extra file, altered record, changed generator, or changed
schema fails verification. The source revision records the checkout used to
generate the census; it does not claim every file was committed at that
revision.
Git reconciliation records that distinction.

Refresh after deliberate source changes using the generator, inspect the diff,
and commit the ledger and manifest together. IDs initially use UUIDv5 over
repository-relative paths; existing IDs are carried forward by path when bytes
change. Identical copies have different IDs. When a file moves in a later
slice, carry its existing ID explicitly to the destination before refreshing.
Keep retargeted ledger rows sorted by path. Retained IDs are reserved before
new IDs are allocated; a reused former path gets a deterministic unused
identity when its original path-derived identity is still carried elsewhere.
The Slice 1 generator refuses to overwrite reviewed records; later slices need
a refresh routine that preserves review history and marks changed reviews stale.

## Scope and failure behavior

The filesystem walk ignores Git ignore rules and includes hidden directories,
tests, examples, generators, fixtures, build hooks, inactive code, and loose
modules. Directories named target and .lake at any depth are explicit cache
exclusions; encountered roots and excluded Git-listed paths are recorded.
There are no filename, topic, crate-membership, or mathematical-content filters.

A separate Git traversal lists tracked, untracked, and ignored files with
NUL-delimited paths. Any unexplained difference fails generation. Unreadable
files and files that change during a read fail. The scanner repeats discovery,
byte reads, and Git reconciliation after building the reference graph;
persistent
changes during the scan fail without publishing a new complete bundle.

In-scope file links retain their own path/ID and record their resolved target.
Broken links, links into excluded caches, out-of-scope links, and directory
links/junctions fail rather than silently omitting or repeatedly traversing
sources. The walk checks links before applying directory exclusions.
Two snapshots cannot detect a transient edit restored between reads.

Outputs use sorted forward-slash paths, sorted object keys, UTF-8, and LF.
Temporary writes replace artifacts only after successful collection; the
manifest is replaced last. An interrupted multi-file replacement cannot pass
the check command. A concurrent edit to the input ledger during collection
or before its replacement aborts publication. This detects the reviewed race;
it is not a cross-process mutual-exclusion protocol.

## Reading Cargo membership and roles

Only a Cargo-declared target root receives resolved membership. Even that means
a resolved declaration, not a successfully compiled target. The source graph
follows actual mod declarations, literal path attributes, inline modules, and
literal include expressions, including raw identifier spellings such as
r#path and r#include. Shared source can have multiple target memberships;
a parent Cargo.toml is never used as a substitute.

All transitively referenced memberships remain unresolved. No feature/cfg,
build-script, or macro-expansion execution is claimed. Expression includes and
conditional path attributes are visible issues. A file with no discovered
target route receives an explicit null-target unresolved entry, not a claim
that it is unused or never compiled. Source parsing failures are membership
issues; they do not prevent recording the file's current bytes. Invalid UTF-8
produces an invalid_utf8 issue at the first invalid byte's line. The scanner
retains the exact original bytes and omits routes from that source file;
it never uses replacement decoding to guess a pathname.

Roles use actual target kinds first and limited directory hints second.
A loose tests directory can contain unit modules, integration tests, fixtures,
or unused sources, so ambiguous files retain unknown roles. Inline unit tests
do not change an implementation file's role. Roles and memberships may be
refined during Slice 2 without treating file names as semantic evidence.

The ledger leaves classification and dirty null, review not_reviewed,
findings empty, and coverage not_measured. No mathematical review or coverage
percentage can be inferred from the census.

## Verification scope

The isolated tests exercise ignored and hidden files, explicit cache exclusions,
missing tracked files, unreadable and changing files, directory links/junctions,
shared roots outside package directories, path attributes, nested and inactive
modules, literal and expression includes, macros, syntax gaps, ambiguous
modules, raw identifiers, invalid UTF-8, stable IDs, schema constraints,
and empty review/coverage fields.

Only this governance directory changes in Slice 1. Existing Rust
implementations,
Cargo manifests, lockfiles, and historical inventories retain their bytes.
Workspace compilation, theorem replay, and the 85 percent unit-coverage floor
are not outcomes of this slice.

The [empty-row RREF prerequisite](SLICE_3_EMPTY_RREF.md) selects the existing
sealed rational API over canonical matrix storage for later PO comparison.
Its [receipt](slice3_empty_rref_receipt.json) records a moved completion guard
and a bounded extreme-empty-shape regression; native execution remains unrun.
The [CI resource record](ci_credit_blockage_20261128.json) confirms all six
failed jobs on the latest science/functional publications had no start time
and the explicit free-plan-no-credits-available reason. Billing and runner
choices remain with the user. No PO finding or coverage requirement closes.
