# DDC trace persistence and execution

`FileTraceStorage` retains the existing `omega.operad.evidence_trace.v1` report schema and destinations: `.agents/skills/<skill_id>/evidence_trace.json`, `.claude/skills/<skill_id>/evidence_trace.json`, and `.codex/skills/<skill_id>/evidence_trace.json`. `AuthorityEffect` remains `None`. Recorded contraction evidence does not grant execution, admission, or publication authority.

Persistence belongs to infrastructure; pure encodings, validation, identity binding, transition checks, and capacity accounting belong to `domain/ddc_execution/trace_codec.py`. `MetaOperadEngineUseCase` orchestrates injected ports. Every production class has one defining file. Expected failures use canonical Operations `Result` and the common OEOP `DomainError` hierarchy.

## Registration and first initialization

Operation lookup does not provision a trace. `FileOperadRegistry` reads declarations and agent licenses. The separate `FileTraceRegistration` owns the following artifacts in the existing canonical `omega_engine_operads/registry` area:

| Artifact | Purpose |
| --- | --- |
| `trace_cutover.json` | Create-only, explicit inventory of pre-existing skill IDs and source digests. |
| `trace_issuance_index.json` | Monotonic allocated identities and activation latches, without eviction. |
| `trace_issuances/<skill_id>.json` | Create-only identity bound to skill, signature, source, UUID, and NEW/ADOPT mode. |
| `trace_registration.lock` | Stable registration OS lock. |
| `trace_issuances/<skill_id>.repair.<digest>.json` | Exact prior issuance/control bytes and explanation for an explicit provisioning repair. |

`establish_cutover(sources)` requires an operator-reviewed inventory covering the pre-existing estate. Missing evidence never establishes newness. Missing/corrupt cutover or index refuses normal registration and recovery. The implementation and tests do not establish a cutover or initialize any real repository trace.

The owning skill-registration workflow must prepare the existing mirror skill directories. `register_trace(skill_id, signature, source_digest) -> Result[str, TraceError]` burns a never-reused UUID in the index before creating issuance and NEW control. Interrupted provisioning cannot silently allocate another identity. Pre-existing skills in the cutover cannot use NEW.

`initialize_trace(skill_id, trace_id)` requires intact, matching NEW control and issuance. It burns a monotonic activation latch before publishing an INIT journal, then creates zero-row reports and INITIALIZED control. A repeat after successful initialization returns current initialized status. Absent reports/control never reconstruct NEW. An intact NEW control can resume an initialization interrupted before journal publication; a pending INIT is completed through recovery.

`adopt_trace(skill_id, signature, source_digest, expected_report_digest)` requires three byte-identical, digest-pinned existing reports, absent control, and matching cutover provenance. ADOPT preserves original report bytes exactly. Historical rows receive deterministic UUID5 IDs derived from trace UUID, index, and canonical row digest; duplicate rows remain distinct. No historical evaluator request is invented.

`repair_provisioning(skill_id, trace_id, expected_index_digest, expected_issuance_digest, expected_control_digest, explanation)` is an explicit separate action. `None` pins actual absence. The index must be intact and match its reviewed digest; the identity must be NEW and never activated; all reports must be absent. Exact damaged issuance/control snapshots are archived before restoring the same issuance and NEW control. No replacement identity is created. Once activation has begun, losing all control/history still cannot use this repair path. Such loss requires investigation or restoration of the original evidence under explicit repair custody.

## Execution and retries

The engine constructor requires `registry`, `traces`, `evaluator`, `artifacts`, `inputs`, and `clock`. `build_meta_operad_engine(root)` wires filesystem adapters and the deliberately unavailable `NullMorphismEvaluator`; its default live refusal remains `NOT_EXECUTABLE`. Declaring a skill does not make it executable.

The evaluator port supplies:

```python
describe(skill_id) -> Result[EvaluatorDescriptor, OperadDomainError]
evaluate(skill_id, snapshots, output_hint=None, *, history=None) -> Result[EvaluationOutcome, OperadDomainError]
```

Descriptors bind implementation/configuration/skill-source digests, text/file input policy, history policy, total input-byte bound, output-path bound, and encoded row bound. File inputs become immutable byte snapshots before reservation. The evaluator consumes those bytes, not paths it may reread afterward. Input content digests and lengths are bound in the durable request.

`execute_morphism(..., operation_id=<caller UUID>, expected_report_digest=None)` requires an explicit licensed agent and canonical caller-owned UUID before evaluator entry. The request digest binds trace/operation/skill/agent/signature, descriptor, input manifests, output hint, and optional history pin. Divergent reuse returns `OPERATION_ID_CONFLICT`.

Only the original reserve call that publishes and fully applies a fresh RESERVE returns a process-bound, one-use `ExecutionGrant`. The engine consumes it before evaluation. Error/pending results, recovery, status, and retries never return another grant. A reserved operation exposes `OUTCOME_UNKNOWN` after an uncertain process outcome, even when evaluation might not have started. This guarantees idempotent commit lookup; it does not promise exactly-once arbitrary evaluator side effects.

Shallow and deep copies retain the original grant identity and its shared consumption state. Copying a grant cannot authorize another evaluator entry, including concurrent attempts. Python serialization raises `TypeError`; a grant cannot be restored or transferred as serialized execution permission.

| Durable state | Retry |
| --- | --- |
| COMMITTED | Return recorded row and original committed report prefix; no evaluation. |
| REFUSED | Replay stored bounded code/message; no evaluation. |
| RESERVED | Return OUTCOME_UNKNOWN; no automatic evaluation. |
| Absent ID | May create a fresh validated reservation if capacity permits. |

Known evaluator `Err`, invalid observations, artifact-custody failures, and stale pinned completions become durable RECORD_REFUSAL transitions. Programmer defects propagate and leave unknown reservations. Successful evaluation followed by pre-publication persistence failure also remains unknown if its caller cannot complete it. Retrying does not repeat evaluation.

History-independent evaluation can commit after intervening runs: append locks, recovers, rereads current history, then adds one row. A history-dependent descriptor requires an explicit report digest and receives the immutable matching report value. A changed digest at completion returns `STALE_TRACE_STATE` without rerunning evaluation.

`engine.status(skill_id, trace_id, operation_id, agent_id)` requires ordinary current agent authorization, but no old operation declaration, evaluator, inputs, or output artifact. It returns retained state, request/report/control digests, run index/digest, recorded result, and any refusal. Legacy status returns the adopted report value and its original byte digest; noncanonical adopted formatting is not assigned a fabricated canonical-byte identity.

`close_unknown(skill_id, trace_id, operation_id, request_digest, expected_control_digest, explanation)` explicitly ends a pinned unknown reservation and releases reserved capacity. Terminal code `OPERATOR_CLOSED_UNKNOWN` retains the fact that the evaluator outcome is unknown. It does not assert absence of side effects or authorize a rerun. Old grants cannot append after closure. The operator must take responsibility for the outstanding invocation before closing it.

Dry run returns `ExecutionPlan` without describing/entering an evaluator, reading input files, opening trace locks, or changing trace/registration state. Dry run cannot be combined with trace administration.

## Commit and recovery protocol

Fixed sidecars beside the canonical `.agents` report are `evidence_trace.control.json`, `evidence_trace.pending.json`, and `evidence_trace.json.lock`. Every cooperating read/status/reserve/initialize/recover/append takes the stable per-skill OS lock; evaluation runs outside it. Registration has its own stable lock, acquired after the skill lock. Lock files are never replaced/deleted, handles are non-inheritable, and acquisition uses a monotonic 30-second deadline by default. Linux after-fork cleanup closes inherited descriptors without unlocking the parent's lock. Production critical sections do not create processes.

Journal kinds are INIT, ADOPT, RESERVE, APPEND, and RECORD_REFUSAL. Control-only RESERVE/RECORD_REFUSAL preserve exact report bytes. Atomic publication of the fully flushed journal is an irrevocable commit decision. `TRACE_COMMIT_PENDING` means completion or acknowledgment remains uncertain, not permission to discard the decision, roll back, or reevaluate.

Schema 1 journals contain exact previous/proposed report/control snapshots in canonical base64, snapshot digests, identity and operation/request bindings, and a transaction digest. C is sorted-key compact UTF-8 JSON with `ensure_ascii=False`, `allow_nan=False`, no BOM/newline. Digests are `sha256:` plus 64 lowercase hex digits. Transaction digest is SHA-256 of `b'oeop.trace.transaction.v1\0' + C(body excluding transaction_digest)`.

Validation rejects oversized bytes before parsing, duplicate/unknown fields, unsupported versions/kinds, wrong primitive types, invalid IDs/digests/base64, inconsistent aggregates/mappings, unrelated metadata changes, and rewritten historical rows. APPEND requires the identical ordered prior row prefix plus exactly one reserved row. INIT alone permits absent/proposed reports. ADOPT alone permits absent/proposed control and requires existing equal report bytes. Missing evidence in other transitions refuses while preserving remaining files and journal.

Recovery validates the complete journal, issuance/activation, and every observed target before writing. Each target must equal its previous or proposed snapshot under those absence rules. Every target uses its own target-directory temporary file and write/flush/fsync/close/replace. Mirrors are completed first, control last; all targets are verified before journal removal. Recovery is restartable. An all-new state with a remaining journal is verified before removal. Lost acknowledgment after removal resolves through retained operation-ID lookup.

Limits are 1 MiB/report, 2 MiB/control, 10 MiB/journal, 16 KiB/request, and 64 KiB/new encoded row. Descriptors can choose smaller input/row/path bounds. Reservation conservatively accounts for report/control/base64-journal growth for all outstanding grants. Unknown reservations retain budget until explicit terminal closure; committed IDs and request/run metadata are never evicted. Refusals retain a bounded message prefix, full-message digest, and truncation marker. Logical reservation does not prevent disk/OS errors.

The 4 KiB refusal limit applies to canonical JSON bytes, including escaping and metadata. The retained message is a nonempty UTF-8 prefix of at most 2 KiB; control characters and whitespace remain valid evidence. The truncation marker records actual removal of message text, and the digest continues to bind the full message after encoding invalid Unicode with replacement. An empty message uses the existing `Evaluator refused` fallback.

Roots retain lexical spelling until validation. Guards reject linked/reparse root ancestors, unsafe target ancestors, nonregular/hard-linked targets, parent traversal, Windows ADS, trailing-dot/space aliases, canonical-path aliases, and UNC roots. The process-crash contract covers Windows 10/11 local NTFS and Linux local ext4/XFS with trusted parent directories that are not hostile-replaced. It does not guarantee power-loss durability, network/synchronized filesystems, or atomic visibility to unlocked readers. Linux was not executed in this Windows validation.

Operations package hash/census/copy/prune/recovery excludes and preserves the report, sidecars, and exact trace staging names. Publication never creates/restores runtime evidence. Other diagnostic writers refuse this namespace. Registration artifacts are in the canonical registry, outside skill package contents.

## API and CLI migration

The old `append_run(skill, record, signature)` is removed. Reserve `TraceRequest`, consume the fresh grant, then call `append_run(grant, record)` or `record_refusal(grant, error)`. `load_trace`, registry resolve/license checks, and `OperadMorphism.validate_inputs`/`complete_run` now return Results. `ExecutionOutcome.trace` remains its established field. External clients are not claimed migrated.

Use `python -m omega_engine_operads.frontend.cli.meta_operad_cli` or existing skill runners, with `--operation-id` for live execution and `--expected-report-digest` for pinned evaluation. The default composition still has no live evaluator. Administrative actions are `--trace-action cutover|register|initialize|adopt|status|recover|repair-provisioning|close-unknown` with `--repo-root`:

- Cutover: `--cutover-file` containing the explicit skill/source inventory.
- Register/adopt: `--signature`, `--source-digest`; adoption also `--expected-report-digest`.
- Initialize: `--trace-id`.
- Status/recover: `--trace-id`, licensed `--agent`, optional `--operation-id`.
- Provisioning repair: `--trace-id`, `--expected-index-digest`, `--explanation`, and optional `--expected-issuance-digest`/`--expected-control-digest`; omission pins absence.
- Unknown closure: `--trace-id`, `--operation-id`, `--request-digest`, `--expected-control-digest`, `--explanation`.

CLI composition translates root/path failures. Direct adapters expect an explicit repository root, existing canonical registry directory, and existing mirror skill directories.

## Validation evidence

The 2026-10-28 run used Python 3.12.14, Windows 11 build 10.0.26200, and local C: NTFS. Writes were confined to synthetic pytest roots. The worktree base is `966f64dd3489bf581e0db5f0fb8c4114958c2dfe`; these are working-tree results, not an immutable final commit receipt, hosted CI, provider exercise, or full repository suite.

The final three-file trace batch passed 112 tests and skipped two Linux-only cases. It exercised subprocess termination at publication, every mirror/control replacement, removal, acknowledgment, and recovery; initialization/adoption/refusal/reservation; malformed/oversized journals; historical mappings; capacity/conflicts/stale snapshots; Windows junctions/hard links; retained damaged provisioning bytes; the no-reset activation latch; output bounds; and CLI recorded-status queries. Existing DDC engine/refusal coverage separately passed 25 tests, including all 24 runner dry-runs and the default unavailable live runner.

Skipped on Windows: `test_forked_child_cannot_consume_parent_grant` and `test_after_fork_child_closes_descriptors_without_unlocking_parent`. Windows descriptor noninheritability and lock timeout/stability ran. Windows 10 and Linux ext4/XFS were not run. A missing optional SciPy warning-filter module emitted pytest configuration warnings without affecting these tests.

Run sequential batches of at most three files via the isolated runner. Sandbox temporary-directory creation initially failed before test execution; successful commands used an approved normal external basetemp:

```powershell
& 'C:/Users/a343o/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe' -B scratch/test_runner.py `
  omega_engine_operads/tests/ddc_execution/test_trace_transactions.py `
  omega_engine_operads/tests/ddc_execution/test_trace_execution_lifecycle.py `
  omega_engine_operads/tests/ddc_execution/test_trace_codec_and_paths.py `
  -q --tb=short --basetemp=C:/Users/a343o/AppData/Local/Temp/oeop_ddc_final_trace_repair -p no:cacheprovider

& 'C:/Users/a343o/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe' -B scratch/test_runner.py `
  omega_engine_operads/tests/ddc_execution/test_meta_operad_engine.py `
  omega_engine_operads/tests/ddc_execution/test_execution_refusals.py `
  omega_engine_operads/tests/unit/test_architecture_review_repairs.py `
  -q --tb=short --basetemp=C:/Users/a343o/AppData/Local/Temp/oeop_ddc_integration_repair -p no:cacheprovider
```
