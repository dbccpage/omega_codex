# Declaration audit and discovery

This workflow applies LeanGraph and Mathlib's DuplicateDecls to the package's Lean declarations. LeanExplore can add name-based search leads from a configured index. The audit records where each result came from so the existing candidate detector and Lean replay remain the route to verifying any proposed equivalence.

## Plan and scope

1. Inventory the Lean sources with their SHA-256 digests and source imports. Build current sources, fixtures and historical evidence on the audit toolchain. Include failed and blocked builds in the report.
2. Use LeanGraph on the built environments to record declaration signature, proof and value edges, including their target modules. Record direct imports, redundant-import candidates and reverse import impact within each group.
3. Run Mathlib's duplicate linter for theorems, instances and definitions. Retain groups with a member in the audit scope and retain any imported members in those groups. Review candidate statements and binder contracts before using the existing IR replay to check a proposed reuse.
4. Use LeanExplore for optional discovery. Join exact names in search results to declarations and dependencies in the local graph. The match records a name and context. Verify a proposed reuse against the audited compiler and exact declaration independently of the provider index.

The five live files occupy two overlapping groups because `DemandCheck.lean` and `ExportIR.lean` both define a top-level `main`. Each executable shares a group with the three library files. The two executables cannot be co-imported, so that pair is outside the Mathlib linter's joint scope. Fixtures share their own group. Each historical evidence file has its own group. The audit probes use separate Lean environments because LeanGraph and Mathlib's ImportGraph dependency export overlapping names.

DuplicateDecls uses its upstream binder and universe normalization. A candidate can depend on an erased universe distinction or binder ordering. LeanGraph's redundant imports are candidates inferred from transitive imports and need a source rebuild before any edit. The historical files preserve the evidence of their original imports.

## Run the audit

From `omega_engine_one_aleph_ir`, with Lean available through Elan or an explicit Lean 4.35.0 binary:

```sh
python3 -m aleph_ir.declaration_audit --out /path/to/audit/declarations.json
```

`declaration_tools/lake-manifest.json` pins Mathlib, LeanGraph and Cli. The optional audit uses Lean 4.35.0 alongside the Lean 4.33.0 demand-check package. This LeanGraph revision declares Lean 4.37.0-rc1 for its own standalone package. Its library and the two audit probes built with the audit's Lean 4.35.0 and Cli pins. The original LeanGraph URL's README points to a successor repository that returned HTTP 404 during this run, so the audit pins the accessible source history at the original URL.

For a full replay, prepare Lean 4.35.0 artifacts for the historical Aleph and InformationTheory imports. Include roots for the short module names imported by the pilot, such as `ReportFiberDescent`. The source checkout used for the recorded run is given below. The repository verifier's `compile_order` in `fm/lean/verification/check_lean_statements.py` is a reference for resolving those module roots. Use isolated artifact directories to avoid reusing Lean 4.33.0 artifacts for this audit.

```sh
python3 -m aleph_ir.declaration_audit \
  --extra-lean-path /path/to/pilot/oleans \
  --require-history --out /path/to/audit/declarations.json
```

The argument `--extra-lean-path` is repeatable. `--lean-path` instead supplies the entire already-built dependency search path using the system path separator. When using that override, supply the pinned LeanGraph and Mathlib artifacts and their dependencies. A live or fixture failure makes the audit return exit status 1. `--require-history` also makes a historical failure return 1. The JSON preserves per-source and per-group status in either case.

## Search a LeanExplore index

Install the client in the Python environment used to run the command. Use a configured LeanExplore server or the hosted service with a `LEAN_EXPLORE_API_KEY`.

```sh
python3 -m pip install 'lean-xplore==0.4.3'
python3 -m aleph_ir.declaration_search 'natural number successor' \
  --package Init --audit /path/to/audit/declarations.json \
  --out /path/to/audit/search-leads.json
```

For a locally configured server, include `--base-url http://127.0.0.1:8001/api/v1`. The search uses the supplied query and package filters. The audit JSON is read locally to annotate results. `--limit` caps the retained results while preserving provider order. Searches and lint groups use `authority_effect: None`.

## First application

The audit was applied to the package at Omega Codex `f3a7105a67b378b121fae497447e809b94d9e280`. The two historical sources were built from a 37-module import closure whose source bytes matched the Git blobs at that revision. The probes completed on all 16 files across all five groups.

| Scope | Sources built | Duplicate candidates | Redundant imports |
| --- | ---: | ---: | ---: |
| Live package and marked partition | 5 | 0 within the two live groups | 0 |
| Test fixtures | 9 | 4 definition groups | 0 |
| Historical evidence | 2 | 0 | 4 |

The graph contains 290 owned declarations after deduplicating the three live modules that appear in both groups. It records 1,495 signature edges, 2,113 proof edges, 2,628 value edges and 20 direct-import edges. The four import candidates belong to the historical files. The fixture groups include `Adv.UniverseDifference.IdU` and `Adv.UniverseDifference.IdV`, an example of the linter's universe erasure. The run supports keeping the live import and declaration structure as it stands.

The real `lean-xplore` 0.4.3 client passed a local HTTP contract test and linked a `Nat.succ` lead to the package graph. Hosted ranking remains dependent on the configured index and was outside that test. The focused Python suite passed 107 tests and 13 subtests, including a real Lean control that checks an import and proof edge and a duplicate with reordered binders.
