# Phase 1: canonical ownership of Rust mathematics

Status: Slice 1 merged; Slice 2 in progress; Slices 3-4 not started.

The objective is one canonical home for each mathematical object and operation
in omega_codex. Existing math crates are the default providers. Application,
physics, verification and other callers use their types and operations rather
than growing private mathematical implementations.

Phase 1 has four slices and at least four PRs. Slice 3 may need several small
provider-based PRs. Broad naming and folder cleanup belongs to later phases.

## Decisions

- Every in-scope Rust file ends with exactly one classification: pure_math or
  non_math. A null value means not yet reviewed; it is not a third category.
- Dirty is a separate ownership finding, not Git working-tree status. A
  non-math file can contain contraband math. A pure-math file can also be dirty
  because it sits outside its provider or duplicates another implementation.
- File names, comments, purity of execution and folder placement do not decide
  the classification. Read bodies, actual validation, outputs and callers.
- Scalar arithmetic inside a physical or business law is not automatically
  contraband. Reusable mathematical objects, kernels and validation belong to
  mathematical providers. Calls to those providers remain in domain code.
- A basic matrix and a positive, trace-one matrix are mathematical objects.
  Quantum physics supplies physical-state meaning, measurement semantics and
  model choices. A quantum-state wrapper uses the shared mathematical carrier.
- Existing providers receive preference, not immunity from inspection.
  Replacement must preserve the actual scalar domain, indexing, orientation,
  validation, refusal and resource contracts.
- Independent mathematical test oracles can be justified exceptions. They must
  be bounded, test-only, explicitly recorded and unable to become a second
  production implementation.
- Production callers migrate directly to canonical APIs. No new public
  forwarding facades, duplicate scalar families or replacement math frameworks.

## Starting state and publication boundary

A lightweight filesystem observation found 4,702 Rust files under code/rust,
excluding code/rust/target and code/rust/.lake. This is an observation of the
working tree, not the completed Slice 1 census.

The existing [source inventory][old-inventory] records 4,284 files with earlier
paths and lexical duplicate signals. Its [generator][old-generator] can inform
the new census. Neither constitutes a completed ownership audit.

The [physics inventory and relocation record][relocation] are historical
evidence. Preserve their source identities and both relocation maps.

At planning time, the shared checkout had uncommitted layout changes based on
25f6b6b2db89bb77b968e6746528e0d95a805cb0. This prerequisite publication replays
the task-owned changes on clean main, preserving other work. Begin Slice 1 only
after the PR is reviewed and merged. Record its actual merge revision; do not
substitute the feature head.

The prerequisite merged in PR #599 at
2f2bb82e997771d43c2a5b5ce8299faad25ca2bf. Slice 1 starts from its descendant
main revision e62b834471eaa85453fb23fa0e4a9fc5ec48e070.

At planning time, no Phase 1 inventory, full classification, remediation or
coverage target was claimed complete. The current [Slice 1 census](README.md)
supplies the file ledger;
classification, remediation and coverage remain outstanding.

## Scope

Include every workspace-authored Rust file beneath code/rust, including hidden
and ignored source files, tests, examples, build hooks, generators, fixtures,
loose modules, feature-gated code and files currently outside the Cargo graph.

Record generated build/dependency roots as explicit exclusions. Do not traverse
target or .lake build/dependency caches as authored source. Unreadable files,
unresolved links and unexplained census differences are errors, not omissions.

Omega Codex is the golden canonical destination. These repositories remain
read-only comparison sources during Phase 1:

- C:/Users/a343o/source/repos/anomalon/omega_engine/crates_rs
- C:/Users/a343o/source/repos/proposal_fidelity_protocol_pfp/code/rust

When a selected implementation comes from either repository, record its exact
revision, path, source hash and contract differences. No bulk import or cleanup
of those repositories is part of Phase 1.

## Slice 1 / PR 1: complete file census

Deliver one current files.jsonl ledger in this directory, its schema, a census
manifest and a named exclusion list. Preserve the older inventories.

Each file record contains a stable file ID, normalized repository-relative
path, file name, byte hash, size, source role, Cargo membership information and
empty review/remediation/coverage fields. [The proposed schema][schema] and
[an unreviewed example][example] define the starting shape.

Use a filesystem walk plus an independent Git/file-list reconciliation. Git
ignore rules must not silently remove authored Rust. Resolve and report links
without following them outside the declared source scope.

Cargo membership comes from target roots and actual module/include references.
A nearest Cargo.toml is insufficient: shared source files can belong to multiple
targets or live outside their package directory. Unresolved membership is
recorded explicitly for resolution during inspection.

Reuse or adapt existing inventory machinery after checking its behavior.
Normalized token/body hashes and item signatures are duplicate candidates,
never semantic equivalence or completed classification. Do not add another
homegrown numeric, hashing or parsing implementation merely to build the scan.

Acceptance:

- Every in-scope path is recorded exactly once with verified current bytes.
- The independent census differences and exclusions are accounted for.
- Ordering and serialization are deterministic.
- An unreadable or changed-during-scan source makes the scan incomplete.
- Classification and dirty fields remain null until body review.
- Existing source implementations and historical manifests are unchanged.

## Slice 2 / PR 2: inspect every file and mark ownership violations

Started from census merge d158bc5b1b43e1e82a5d959fa6387a44b9440a84.
See the [inspection ledger and progress](INSPECTION.md). The initial body-review
batch is not completion of this slice.

First establish a provider catalog for mathematical capabilities and objects:
scalar/field arithmetic, matrices and operators, normalized positive operators,
graphs, simplicial complexes, chain/cochain operations, norms, optimization,
probability, categories and other mathematical subjects actually present.

For each provider, record its public API, owning crate, representation, scalar
domain, validation behavior, limits and relevant tests. Inspect existing
canonical variants before declaring them equivalent or selecting one.

Review every file, including tests and inactive modules. For each file record:

1. State its actual operations and outputs, with symbol and line evidence.
2. Choose pure_math or non_math from its real contract and role.
3. Mark dirty when mathematical implementation is misplaced or duplicated.
4. Identify each affected type/function and candidate canonical provider.
5. Record provider gaps and contract differences instead of assuming reuse.
6. Record independent-oracle or domain-formula exceptions with reasons.

The same mathematical object under a different name is still a duplicate.
Specialized storage or algorithms need an explicit mathematical/performance
reason and a canonical owning API; convenience copies are not variants.

Examples already observed, to calibrate the review:

- po/simplicial.rs contains actual boundary/coboundary mathematics, overlapping
  with homology providers. Input ordering and face-closure behavior differ.
- po/higher_cell.rs constructs coordinate blocks and diagonal projections; its
  partial_trace routine slices a vector.
- po/relational_spacetime.rs combines incidence queries, supplied-value
  arithmetic, integer quaternions and fixed affine-map examples.
- wdp/quantum_foundations.rs mixes a trace expression and fixed mathematical
  examples. Its labels do not establish a general physical reconstruction.

These are calibration observations, not a completed review of the entire tree.

Acceptance:

- Every census row has a current, hash-bound completed review and classification.
- No null dirty/classification fields or unexplained ownership contexts remain.
- Every dirty file has symbol-level findings; lexical hits are all triaged.
- Candidate providers and unresolved provider gaps are explicit.
- No production remediation is bundled into this inspection PR.

## Slice 3 / PR 3 and follow-ups: assign and execute remediation

Before editing each dirty file, give every finding a concrete routine:

- Reuse an existing provider through its real API.
- Extract a unique mathematical implementation into its canonical math crate.
- Extend an existing provider when a genuine capability is missing.
- Move a fixed mathematical demonstration into suitable math tests/examples.
- Retire a duplicate body and update all of its consumers.
- Retain an explicitly justified independent test oracle or domain formula.

A routine names the provider, source and destination symbols, callers,
representation conversions, preserved contracts and verification commands.
Provider gaps are resolved before callers depend on a supposed capability.

Prefer small, atomic changes by mathematical capability. A useful first wave is
a well-understood repeated object such as simplicial complexes, matrix carriers
or quaternion arithmetic. Select the actual order from the census and call
graph, keeping each PR reviewable.

Every remediation PR includes its behavior, refusal and regression tests.
Do not postpone extraction safety tests until Slice 4. Preserve meaningful
independent expectations; comparing two callers of the same buggy kernel is
not independent validation.

Check scalar range/overflow, dimensions, empty inputs, duplicates, orientation,
index order, positivity/normalization and refusal behavior where relevant.
Record intentional contract changes explicitly rather than calling them parity.

Preserve existing files and historical evidence under repository rules. A fully
duplicate module needs an explicit per-file disposition and all caller updates;
it must not become an empty public compatibility facade or a cleanup sweep.

Math providers must not acquire normal dependencies on physics/application
crates. Review the dependency direction, not just the new folder address.
Preserve the explicit no-src source layout.

After each wave, update source hashes and lineage, re-review changed files and
rescan for remaining duplicate bodies. New or changed bytes invalidate a prior
clean review until it is refreshed.

Acceptance:

- Every dirty file has a concrete routine and every production finding is
  resolved in the recorded implementation wave.
- All consumers use the chosen shared types and APIs.
- No new local copies or forwarding facades remain.
- Narrow tests and applicable repository gates have actual recorded outcomes.
- Historical receipts are not resealed to imply fresh verification.

## Slice 4 / PR 4 and follow-ups: 85 percent unit coverage and regression gate

The floor is at least 85 percent executable-line coverage for each mathematical
implementation file and each Rust implementation file changed by Phase 1.
Use the unit-test runs alone for this number. Report integration/end-to-end
coverage separately; do not add it to a claimed unit-only numerator.

Use per-file measurements. A crate or workspace average cannot hide a file below
the floor. Compare integer counts before display rounding: 84.96 is below 85.

Freeze the denominator from the inventory and changed-file ledger before
collecting coverage. Every eligible file needs a row, including zero-covered
files. A file absent from an instrumentation report is unmeasured, not passing.
Uncompiled or feature-gated implementations remain outstanding until a declared
configuration measures them or their disposition is resolved.

A genuinely non-executable type-only module is not applicable with a recorded
reason. Test harnesses and generated external material have separate roles;
they cannot conceal production math from the denominator. An exclusion that
would relax the requested implementation scope is an unresolved decision,
not an automatic pass.

First verify local coverage-tool and toolchain support. The planning check found
no cargo-llvm-cov, llvm-cov or llvm-profdata executable on PATH; toolchain-local
components were not checked. Select and record the actual supported method,
versions and commands before promising measurements. No tool was installed and
no coverage build was run for this plan.

Each result records source hashes, package/target/features, toolchain, unit-test
commands, covered and executable lines, percentage, raw report and outcome.
Report function/region/branch information when supported without presenting it
as a substitute for the line floor.

Tests must exercise mathematical behavior and rejected inputs, not merely run
lines or assert values manufactured by the same implementation. Add targeted
negative controls for important replaced invariants and provider boundaries.

Acceptance:

- Every eligible file has measured unit-only line coverage of at least 85.
- Every missing/unsupported measurement is visible and prevents Phase 1 closure.
- Changed domain callers have meaningful tests of their provider interaction.
- A maintained gate detects new unreviewed files, stale review hashes,
  ownership regressions and coverage regressions.

## Execution discipline and completion

Jeremy's instruction on 2026-11-28 makes local Rust verification the execution
gate for this work. CircleCI free-plan credit exhaustion does not block the
authorized review and merge sequence. Record those unstarted hosted jobs as
unrun; do not change billing or move runners to obtain a green status.

Keep disposable Rust output pruned. Reuse one shared target directory, disable
incremental output and debug information for focused ordinary checks, and
check active builds and free disk space before building or pruning. Preserve
source, dependency downloads, logs and audit evidence. The first resumed local
checks used an 8 GiB starting reserve and a 6 GiB stop threshold.

Run scoped checks against the pinned Rust workspace, one heavy build at a time,
with one build job and the shared target cache. Check active builds and matching
recorded results first. Coverage instrumentation may require distinct artifacts;
use one managed coverage cache, not a fresh cache in every worktree.

From code/rust, a representative ordinary unit-test command is:

~~~text
cargo test --offline --locked -j 1 -p <provider-package> --lib
~~~

The coverage command is intentionally not invented before the tool preflight.
Required repository gates remain required; reuse a passing result only when
source/dependencies, toolchain, target and flags match. Record actual commands,
revision and outcomes. No full build, test, coverage or theorem result is
inferred from inventory or source inspection.

Phase 1 closes when the census is current, every file is classified, production
ownership violations are resolved through the math providers, the duplicate
object catalog is reconciled and every eligible file meets the coverage floor.
Then Phase 2 can address the remaining naming, folder and infrastructure issues.

[old-inventory]: ../../../code/rust/inventory.jsonl
[old-generator]: ../../../code/rust/tools/source_inventory.rs
[relocation]: https://github.com/dbccpage/omega_codex/blob/f93c3b893ced4b0ba0b20ea955aa6211a51a95dd/code/rust/physics_inventory/REORGANIZATION.md
[schema]: file_record.schema.json
[example]: file_record.example.jsonl
