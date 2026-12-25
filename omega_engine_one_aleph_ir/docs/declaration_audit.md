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

`../fm/lean/AlephIR/DeclarationTools/lake-manifest.json` pins Mathlib, LeanGraph and Cli. The optional audit uses Lean 4.35.0 alongside the demand-check package in `fm/lean/AlephIR`. This LeanGraph revision declares Lean 4.37.0-rc1 for its own standalone package. Its library and the two audit probes built with the audit's Lean 4.35.0 and Cli pins. The manifest now targets uw-math-ai/lean-graph at the original revision. The new endpoint returned HTTP 404 here. The old repository still supplied exactly that revision. See the fallback below.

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

## Offline worker

Run from the repository root in PowerShell with a Python 3.11+ environment, Rust, Cargo, Elan and a working Windows C++ toolchain. Initial provisioning needs network access. The worker itself uses local executables. Select a short path with free space on a local volume. Only ingest trusted sources, as Lean elaboration can execute code. Use one database per root, scope and configuration. Keep this PowerShell setup for later restarts.

```powershell
$repo = (Get-Location).Path
$ir = Join-Path $repo 'omega_engine_one_aleph_ir'
$root = Join-Path $repo 'fm\lean'
$state = Join-Path $env:LOCALAPPDATA 'AlephIR'
New-Item -ItemType Directory -Force $state | Out-Null
$db = Join-Path $state 'aleph.db'
python -m pip install psutil
cargo build --locked --release --manifest-path src/aleph/ir/Cargo.toml
$toolchain = (Get-Content "$root\lean-toolchain" -Raw).Trim()
elan toolchain install $toolchain
$lean = (elan run $toolchain lean --print-prefix).Trim() + '\bin\lean.exe'
Set-Location $ir
$opts = @('--root',$root,'--scope','Aleph','--db',$db,'--lean',$lean,'--proofs',
          '--threads','2','--memory','4096','--reserve','2048','--interval','120',
          '--timeout','600','--lease','90','--retries','2')
python -m aleph_ir.worker doctor @opts
python -m aleph_ir.worker inventory @opts
python -m aleph_ir.worker run --continuous @opts
```

Keep the terminal open or use Task Scheduler. Closing Codex has no effect on a worker started locally. In a second PowerShell session at the repository root run any of these commands.

```powershell
Set-Location omega_engine_one_aleph_ir
$db = Join-Path $env:LOCALAPPDATA 'AlephIR\aleph.db'
python -m aleph_ir.worker status --db $db
python -m aleph_ir.worker failures --db $db
python -m aleph_ir.worker report --db $db
python -m aleph_ir.worker query --db $db --relation mechanism --name Aleph.Mark.token_unique
python -m aleph_ir.worker stop --db $db
```

Wait for the active job to finish. To resume, run `python -m aleph_ir.worker run --continuous @opts` in the setup session. After a reboot repeat setup without the pip, Cargo and toolchain installation commands. To run once, use `run --once`. A failed or blocked module makes the one-shot exit nonzero. Use `ingest @opts` to drain only indexing. Use `verify --db $db` to run the Rust index backfill and repair after stopping the worker. Use `retry --db $db` after fixing a missing tool or dependency. Source edits automatically change affected job identities. Stop before changing the installed software. A fresh run clears the stop flag.

For login startup, save the setup block without provisioning as a local ps1 file, replace the first line with the absolute repository path assignment and use the absolute Python path. In Task Scheduler create an **At log on** task for the current user, with program `powershell.exe` and arguments `-NoProfile -File "C:\path\start-aleph.ps1"`. Set the working directory to the repository root. Select **Do not start a new instance** and restart on failure after one minute. Disable the task time limit for continuous operation. End the script with `exit $LASTEXITCODE` to propagate Python failures. The worker was tested on Linux. PowerShell and Task Scheduler are untested. Sleep suspends processing.

For the One project set the root to `atlas\papers\000_anomalon_cosmos\ANA-666-ONE-AND-ALEPH\lean4`, scope to `One`, and use another database and the corresponding Lean pin. The worker builds from source with a private directory containing the declared in-scope import closure. It fingerprints Lake configuration, but does not provision external Lake dependencies. A missing import is a failure. Existing release shards with verified manifests can use [convergence](convergence.md). Near the disk reserve the worker pauses. It never cleans up corpus sources or historical receipts. Budget storage for retained artifacts and logs.

### Evidence and limits

- INDEX combines build, extraction and Rust indexing. REPLAY combines normalization, grouping, anti-unification, transport and proof search. The scheduler alternates when both are ready. It uses one supervised job at a time per process. Thread limits apply to source compilation. Memory in MiB is sampled across child processes and disk reserve in MiB is a low-water mark. Neither is a hard OS quota. The other limits are seconds or attempt counts.
- Use `current_job` for exact per-module membership and `current_declaration` for the current indexed subset. Raw tables retain history. A lease token fences publication. Recovery can repeat work done before the last durable checkpoint. A failed inventory leaves the last snapshot visible with an error. Read status again after a successful scan. Report prints a JSON summary followed by per-job JSON. A stopped or dead process may leave an expired lease until restart.
- `query --name NAME --relation RELATION` accepts `domain`, `conclusion`, `instance`, `mechanism`, `permutation`, `extra-true`, `type`, `proof`, `value`, `affected`, `skeleton` and `generalization`. Condition identity includes the full preceding telescope, universe count, binder kind and exported de Bruijn tree. Domains include data binders. Instance matches are instance binder domains. Type and body references are name leads. The proof view requires exported bodies. No tactic history is inferred. The bounded tactic test observes two real steps with Lean goal lists. Full synthesis chains remain pending.
- E0 uses scoped membership. E2 uses structural records with binder names removed. E4 exhaustively orders up to five top-level binders while retaining their references. E5 drops an explicit unused True domain, strictly decreasing telescope length. A dropped input is restored with True.intro. No referenced argument may be dropped. E7 replays both transports using only fresh parameters in a separate file without importing target modules. It accepts the closed explicit vocabulary in `conditions.render` and an empty axiom list. A second route handles identical monomorphic types when both owners occur in the same sealed import closure. It checks module ownership and exact type equality in Lean, uses the fixed proof Iff.rfl, and audits the support against both target declarations. This route imports the targets but rejects dependencies on their proofs. At most twelve candidate pairs per module reach replay. The full eight-rule calculus, general E1/E3/E6 decisions and unrestricted E8 remain pending. Hash equality grants no proof.
- E8 experiments regenerate Nat addition, Nat multiplication and Bool XOR exchange statements from the operation and direction. Composition with identity uses a side bit. Quotient lift reduction uses a fixed schema with an explicit well-definedness witness. Each regenerated theorem must match the indexed target in Lean after aligning universe parameters. Other proof searches retain the target type. Results are recorded in `reconstruction_attempt`. Failed search, unsupported shapes and unattempted declarations remain residuals. These runs establish no minimum basis.

### Optional audit

The graph and duplicate probes still require their own compatible Lean 4.35 dependency environment. `python -m aleph_ir.declaration_audit --root PROJECT --out REPORT.json --db DATABASE` archives report history. Only matching live compiler, root, source and artifact records receive declaration links. This audit is separate from the continuous worker. The earlier 16-file smoke test predates the migration.

If the successor URL remains unavailable, the following session-only Git configuration selects the old mirror during provisioning. Use it in a fresh PowerShell session without existing Git environment overrides. Verify the checked-out revision before use.

```powershell
$env:GIT_CONFIG_COUNT = '1'
$env:GIT_CONFIG_KEY_0 = 'url.https://github.com/aurasoph/lean-graph.git.insteadOf'
$env:GIT_CONFIG_VALUE_0 = 'https://github.com/uw-math-ai/lean-graph.git'
Set-Location ../fm/lean/AlephIR/DeclarationTools
lake build AlephAuditProbes
git -C .lake/packages/leanGraph rev-parse HEAD
```

Expected revision is `829218d7c43156eb583185e2b6476c781787fa90`. A clean clone through this mapping succeeded. A clean build with both probes is BLOCKED here. LeanExplore stays optional and supplies no certification evidence.
