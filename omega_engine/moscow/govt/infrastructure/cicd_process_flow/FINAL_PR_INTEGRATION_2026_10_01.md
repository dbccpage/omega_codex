# Final PR integration updates and validation

This follow-up consolidates the updates requested after merging PRs
[307](https://github.com/dbccpage/the_symbol_game/pull/307),
[308](https://github.com/dbccpage/the_symbol_game/pull/308),
[309](https://github.com/dbccpage/the_symbol_game/pull/309),
[310](https://github.com/dbccpage/the_symbol_game/pull/310), and
[316](https://github.com/dbccpage/the_symbol_game/pull/316).
The queue subsequently added Genesis PRs #322/#324, dependency PR #323,
and hook/runtime PR #325. Their reviews and repairs are included in the
final integration record.

Integration baseline: `016e4e58d952ac569ab85d0f65e7d5d807c2e2bf`.
AuthorityEffect: None.

## Updates

- Align the entropy refusal regression and API documentation with the
  delegated factorizer's operation budget per integer factorization.
- Give the GTOC contract sole ownership of its Rust symbols. The CODA
  pipeline contract now depends on it and binds its own PipelineInput,
  PipelineOutput and evaluator. Preserve the old contract bytes in
  `final_integration_contract_custody.json`; retain the live projection's
  `RECONCILIATION_REQUIRED` status.
- Check primitive symbols in the current doctrine fields and authority
  limits in the canonical descriptor, with support for both direct doctrine tables and the retained nested
  `compact_yaml` display table.
- Refuse duplicate JSON keys, boolean sequence/checkpoint values, missing
  authority declarations, malformed compensation records and repeated branch
  identities. Keep the DDC emitter consistent with the stricter reader.
- Use arbitrary-precision multiplication before forming higher-cell bounds.
  Refuse malformed or overflowing fixed-width boundary matrix products.
- Refuse non-finite DEC inputs, arithmetic overflow and inconsistent mutable
  operator fields. Constraint satisfaction remains a finite numerical result.
- Make standalone paper tests independent of import order and the standard
  library's `code` module.
- Correct current Paper 001 and 033 checksum inventories. Exact original
  ledgers and changed digest pairs are retained in
  `final_integration_paper_custody.json`.

The two custody JSON files live in
`omega_engine_governance/contracts/documentation/`. Historical source pins, release
archives and PDFs retain their bytes. A matching inventory is not an
attestation that an existing PDF was rebuilt from the current manuscript.

- Complete the remaining checked matrix calls in a quantum test and WDP
  example. Preserve the public eigenvector shape-refusal variant.
- Restore authority-firewall scanning of the current crates directory.
  Retain every legacy monitored root and require live roots to contain code.

- Register replay-folder and linear-observer source bindings as ShapeOnly,
  with no authority and no operational-validation credit.

## Required validation and evidence

The running audit records each command and result separately. Successful
checks are reused only when their relevant inputs are unchanged.

- Rust: impacted packages in batches of at most three, locked offline
  dependencies and one build job. Include contract governance, entropy,
  functional boundaries, quantum/WDP matrices, Coda, Regge and sheaf tests.
- Python: DDC wire mutation and producer controls; affected paper tests in
  batches of at most three files; earlier adapter, budget, harvesting and
  Genesis refusal evidence where the source inputs are unchanged.
- Lean: Paper 001's five new standalone modules on `v4.34.0-rc1`;
  Paper 034's library and seven axiom reports on `v4.34.1`. This is not a
  fresh whole-project Mathlib build for Paper 001. Earlier Genesis and MUB
  results keep their previously recorded toolchain and scope limits.
- Custody: 125 relocated source hashes, eight retained contract sources,
  WDP ledgers with 326 and 325 entries, and the current paper inventories.
- Hygiene: UTF-8 without BOM, LF source bytes, rustfmt, Ruff, Markdown lint
  and Git whitespace checks on the follow-up changes.
- Final review: compare all 16 protected evaluator paths against trusted
  main; bind the canonical receipt to the frozen follow-up head; verify
  ancestry and tree equality after merge.

The frozen-head audit and final results are attached to the follow-up PR.
No hosted Actions success, full repository test pass, publication/deposit,
general quantum-gravity theorem or MUB classification is implied here.


## Outstanding broad-suite limits

The broad MUB batch exceeded a ten-minute review bound. It is incomplete;
no passing aggregate or assertion failure is inferred from termination.

The unchanged Q conformance test still names a retired demo location. Its
two historical SHA-256 pins do not match the current files or the retained
source versions inspected during this review. Those pins are preserved.
The failure remains visible until matching source bytes are recovered;
current demo bytes have not been substituted as historical evidence.

## Additional queue validation

- Genesis #322/#324: 25 Rust integration tests across five named targets,
  eight native Python bridge tests, and 16 formal verifier tests passed.
  The source-engine/domain run passed 77 tests, skipped the unavailable
  optional Python 3.14 interpreter, and initially failed one hard-coded path
  test. After making that path caller-configurable, all 14 admission/domain/
  Hamiltonian tests passed. A fresh full extension receipt replayed the pinned
  source with Python 3.12.14 and the compatibility/education Lean binaries.
  No source pin was rewritten. The Windows worker now enforces its memory cap.
- Hook/runtime #325: 29 hook/scanner regressions and 41 swarm/replay tests
  passed. Three host compaction checks passed. Repairs preserve critic refusal
  and rollback, reset the detector for each run, propagate Ruff failures,
  preserve malformed binary bytes, suppress source snippets containing
  credentials, and refuse unreadable or missing scan inputs.
  Optional hook templates do not demonstrate host installation. Token distance
  and static patterns do not establish semantic equivalence or security.
- Dependency #323: both changed lock contexts passed offline lock checks.
  No claim is made that every repository Dependabot alert is resolved.
- Final functional boundary repair passed all 14 tests. Contract governance,
  current and legacy certificate-authority roots, and quantum phase readout
  have targeted passing evidence.

The broader quantum/WDP batch was stopped after 784.9 seconds while executing
an unchanged prime-power MUB integration test. Its 403 quantum unit tests and
earlier completed integrations passed, but the overall batch is incomplete.
The repaired phase-readout target and WDP unit/integration targets passed
separately. Broad time limits are not test passes or assertion failures.

## Final integration result

The feature queue is merged through `1ceea21d813d47de4a660095d7431f2891b3446e`
(#325), including #322/#324 and #323. The combined strict-DDC, swarm stall,
and durable replay batch passed all 31 cases on the integrated follow-up,
using pytest 9.1.1 and Pydantic 2.13.5. The earlier hook/scanner batch passed
29 cases and the broader swarm/replay batch passed 41 cases on these versions.
Strict host parity passed 26 cases; seven provider checks used the actual
materialized provider sources. All 19 changed hook/runtime Python files passed
the unchanged import-boundary evaluator.

The final contract governance, math bindings and certificate firewall batch
passed 20 cases. The WDP documentation build passed with zero doctest cases;
it is build evidence, not additional test coverage.

The #325 canonical audit inspected its exact frozen head and passed locus
and runbook preflight. It refused at `challenge_import_boundary_ratchet_v1`.
Direct replay with all 271 judge modules materialized found 289 findings under
migrated paths against retained baseline keys. Every relevant judge module,
evaluator and baseline byte matches main. No baseline was widened to hide
this existing repository failure.

After the user's instruction to finish merges and fix remaining errors later,
the final follow-up uses the completed scoped reviews and integration tests;
another aggregate audit is deferred. This explicitly supersedes the earlier
planned frozen-head aggregate run. The final PR review records the exact
head, protected evaluator comparison, and merge ancestry/tree verification.
