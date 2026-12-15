# Prompt observation, Forge organization and run reports

New shared-backend Woland runs preserve the seed, organize declared task fields
once, and observe the original seed, final PFP system/user prompts and captured
model replies. The current IDE and Python use the same path. No embedding model
or external provider is needed. The full 22-role Retinue remains required.

```powershell
python -B -m omega_engine_woland.entrypoints.cli teamwork start `
  --state .scratch/my-run/state.json --objective "Your original task" `
  --density-dimension 128 --forge-organization on `
  --checker-id original-task-v1 --checker-source checker.py `
  --check-command python checker.py
python -B -m omega_engine_woland.entrypoints.cli teamwork check --state .scratch/my-run/state.json
python -B -m omega_engine_woland.entrypoints.cli teamwork next --state .scratch/my-run/state.json
python -B -m omega_engine_woland.entrypoints.cli teamwork submit `
  --state .scratch/my-run/state.json --raw-reply actual-ide-reply.json
```

Follow each returned host action and read the actual prepared prompt before
authoring its response. `/woland <task>` follows these same steps. A bare Python
process cannot acquire an IDE conversation; `drive_teamwork(run, executor)` needs
the existing bound host callback. It checkpoints automatically for new runs.
Unbound `teamwork run --executor ide` returns the saved state path and pending action.

Use `--forge-organization off` for a declared comparison and
`--density-dimension 28` or `1024` for another observation size. Dimensions are
integers in 28–1024, default 128. Native bouts use the corresponding signed
`carrier_context.density_dimension` and `carrier_context.forge_organization`
settings. Signed deployment and financial controls are unchanged.

## What is measured

`ordered-sha256-density-v1` uses UTF-8 spans, token order, adjacent-token features,
position and typed-field identity. It projects features using SHA-256 and forms
at most 16 normalized component vectors, weighted by token count. The small Gram
matrix supplies the nonzero spectrum. Reports retain factors, ordered spans,
weights, source digest, dimension, role, field and trust origin alongside:

- `entropy_bits`: von Neumann entropy with base-two logarithms.
- `purity`: trace of the squared normalized density.
- `effective_rank`: two to the power of entropy in bits.
- `quantum_jensen_shannon_bits`: divergence of compatible observations.

Rank is at most 16, even at 1024 coordinates. Coordinates are deterministic
features, not independent semantic concepts. Hash collisions remain possible.
The source digest and retained original bytes distinguish texts the projection
cannot distinguish. Density does not reconstruct text; global sign is invisible
and every pure single-component state has zero entropy. Word-order and negation
controls show sensitivity of this profile, not semantic understanding.

The observer bounds input to 1 MiB and 32,768 tokens. Empty input, invalid UTF-8,
resource limits and unavailable measurements have explicit statuses and null
metrics. Incompatible dimensions, profiles, roles, fields or trust origins are
not compared. Historical character projection and synthetic SBE remain labeled
comparison controls. Old report fields retain their serialized meaning.

## Protected organization and PFP ordering

`forge.organize-prompt.v1` is checked through the existing OEWAS operation
inventory and uses the existing protected-span mutation owner. It preserves the
seed verbatim, then appends only supplied task, constraints, acceptance and
response-contract fields. Missing requirements are not inferred. It executes
once; repeated preparation validates the retained result. Changed seed, sections
or protected bytes refuse before dispatch.

Organization precedes PFP rendering and digesting. Observation follows the final
render, including immune guidance, and is stored outside the already-computed
PFP input digest. Original instructions, permissions, schema and admitted immune
guidance are preserved. Neither purity nor entropy selects a transformation.
Task checking and immune admission remain with their existing owners.

## Automatic UNS and UTS

The selected state is saved before reports are published. Its sibling
`<state-stem>.reports/` contains full `uns.md`, `uts.jsonl`, the single DDA
action tape `ddc.jsonl` and a publication marker. A pending prepared prompt is
retained before a reply; malformed replies remain in captured history. Reports
show incomplete/failed states honestly.

UNS and UTS are deterministic projections of the same history. UNS uses acts and
expandable captured contributions. UTS orders stable action identities and
references retained prompts/replies rather than copying full transcripts.
Both preserve actual worker identity, checks, dissent, learning and task outcome.
IDE usage and billing remain unobserved; zero external dispatch is a separate
measurement. Geometry never emits a health or correctness verdict.

Terminal runs finalize through `_ic/woland/`. New bundles use
`omega.woland.reported-run-bundle.v2` and contain `uns.md`, `ddc.jsonl`, `uts.jsonl`,
`summary.json` and `receipt.json`. DDA action records live once in `ddc.jsonl`;
there is no separate `dda*` file. Historical five-file and six-file bundles retain
their original `novella.md`/DDA bytes and versioned readers. Teamwork report bundles
reference the existing checked DDC procedure rather than inventing another
procedure; consolidating action files changes no DDC semantics.
Repeated publication is idempotent; a resumed changed terminal history gets a
new immutable snapshot. Read-only replay does not create a new run.

Reporting failure is separate from task outcome. Keep the state and retry:

```powershell
python -B -m omega_engine_woland.entrypoints.cli teamwork persist --state .scratch/my-run/state.json
```

Native bouts retain working history under `working/native-*` before dispatch and
after captured turns. Existing journal recovery marks a killed native process
`CRASHED_UNKNOWN`; this change does not introduce native scheduler resumption or
repeat an uncertain side effect. Graph execution likewise checkpoints captured
history and exceptions through its existing persistence adapter. Separate attempts
retain separate working directories. Legacy synthetic SBE fields in a native
capture are comparison controls, including their historical labels.

AutoP/learning still runs once per outer run. Supported corrections belong in the
existing code or typed guidance; reporting does not itself constitute learning.

The act presentation draws from the archived
[UNS renderer](https://github.com/dbccpage/omega_engine_archive/blob/main/omega_engine_v0.1.0/obstruction_engine/runtime/narrative.rs)
and machine-readable trace idea from the archived
[UTS description](https://github.com/dbccpage/omega_engine_archive/blob/main/omega_engine_v0.0.1/unified_trace_system.md).
Their numerical health thresholds are not used.

## Demonstration scope

The demonstration artifacts now belong to the sibling local
`proposal_fidelity_protocol_pfp/pilots/anomalon_woland_support/documentation`
checkout. These cross-repository links are filesystem navigation; the
relocated PFP files are currently local, with no published GitHub URL
asserted here. Historical source locators and captured commands below
retain their original meaning.

The [collated actual example in the local PFP checkout](../../../proposal_fidelity_protocol_pfp/pilots/anomalon_woland_support/documentation/prompt_geometry_ide_example.json) records run
`a9cdf5c04a2d4e38bb381d1d39896836`: 33 actions, full 22-role coverage, 22 IDE
replies and 38 ordered, unique UTS events. One IDE worker supplied the model
contributions; Hella supplied the in-process check. All 66 prepared-system,
prepared-user and reply observations have `OBSERVED` status and independently
recomputed source digests. The original and organized Hella observations also
match their retained source bytes. All captured reply bytes appear in UNS.

Both finite task checks accepted, and public replay returned `REPLAYED` with the
same completed task status and unchanged state bytes. The guarded application
recorded zero external provider attempts; IDE usage and cost remain unobserved.
AutoP ran once, followed by captured, deduplicated Auto-Learn, original-task
recheck and learning review. **Evidence remains `OPEN_RESIDUAL`: the generic
gates retain 25 `HOLD` and 10 `BLOCKED` outcomes.** The accepting finite checker
does not close those broader obligations.

The canonical six-file bundle is finalized under
`_ic/woland/runs/a9cdf5c04a2d4e38bb381d1d39896836-5e7d490182b7`.
Its original publication attempt encountered sandbox access denial. After replay,
the existing `checkpoint_reports` API retried publication with authorized access
and the actual terminal context. The saved state and working UNS/UTS bytes stayed
identical. The collation retains that failure, recovery and all six file hashes.
The temporary retry command was
`python -B .scratch/woland-geometry/retry_publication.py`; ordinary retries use the
public `teamwork persist` command above. The collation and local captures retain
the exact command arguments and helper digests; they are not a portable archive
of every pinned source and binary.

Pilot 035 provides the existing admitted-antibody, current-IDE, finite-checker
integration. See its [Pilot 035 runbook in the local PFP checkout](../../../proposal_fidelity_protocol_pfp/pilots/anomalon_woland_support/documentation/pilot035_immune_fence.md). Retain its frozen capture,
pinned source and pinned host for historical replay; new captures use a separately
copied new native host. The finite Tao table check does not establish an unrestricted MUB
claim. Measurements of storage, rendering and runtime overhead do not establish
an accuracy improvement. MCTS, Everett, thimbles, Maurer–Cartan, AdS/CFT and
provider embeddings remain separate research follow-ups.

With the new host selected in `OMEGA_SYMBOL_GAME_HOST`, the concrete IDE example
uses the existing entrypoint (the copied checker is the preserved Pilot 035
checker, not a newly trained or rewritten oracle):

```powershell
$env:OMEGA_SYMBOL_GAME_HOST = (Resolve-Path .scratch/woland-geometry/runtime/host.exe).Path
$env:TEMP = (Resolve-Path .scratch/woland-geometry).Path
$env:TMP = $env:TEMP
python -B -m omega_engine_woland.entrypoints.cli pilot035 start --state .scratch/woland-geometry/live-clean/state.json --checker .scratch/pilot035/mub-checker.exe
python -B -m omega_engine_woland.entrypoints.cli pilot035 next --state .scratch/woland-geometry/live-clean/state.json
python -B -m omega_engine_woland.entrypoints.cli pilot035 submit --state .scratch/woland-geometry/live-clean/state.json --raw-reply .scratch/woland-geometry/live-clean/actual-role-reply.json
python -B -m omega_engine_woland.entrypoints.cli pilot035 replay --state .scratch/woland-geometry/live-clean/state.json
```

Read and answer each returned PFP request in the current IDE; repeat `submit` for
the returned roles and learning review. The adapter performs the deterministic
host steps. Do not generate a batch of persona replies in a script. The matching
skill request is `/woland Run Pilot 035 in this IDE, with Forge organization and
128-dimensional observation; follow every returned Retinue and learning action,
then replay. Make no external provider calls.`

At the returned learning action, run the existing scoped AutoP entrypoint once
and follow its Auto-Learn handoff. Record actual applied changes or a supported
deduplicated lesson in the returned PFP envelope, then let the original-task
recheck and learning review finish:

```powershell
python -B .agents/skills/auto-oe-autop/scripts/orchestrate_autop.py --post-run
```

Learning that reports `changed_paths` also needs independent host readback of
those files and all original artifacts. Supply that manifest with the existing
`teamwork submit --host-result` command; the Pilot 035 `submit` shortcut creates
host manifests only for build/repair candidates. A missing learning manifest is
retained as `HOST_ARTIFACTS_REQUIRED`. General teamwork continuation uses a new
state path and retains the parent. A resumed blocked learner first stores its
current context, including the stopped finish's new digestion and native checks,
before retrying. It does not relax premise equality or reuse an obsolete
readback. Public replay applies continuation markers at their recorded positions.
Once independent file readback succeeds, the coordinator resolves only the
`HOST_ARTIFACTS_REQUIRED` markers produced by that stopped finish. Missing
readback, unrelated residuals and newly reported findings remain open. The
original task must still be checked again; recovering a learning handoff does
not establish mathematical acceptance.

The original Pilot 035 state-path limitation was that its check command named
the state file selected at start. In the retained attempted continuation
`live-final/state-resumed.json`, the learner recovered, but the next check still
read the stopped parent and returned `PILOT035_CHECK_NOT_PENDING` (exit 2).
That is an operational refusal, not a failed finite calculation. Both states,
the failed check and their working reports remain preserved. The clean example
uses a fresh run and supplies learning readback correctly from the outset; it
does not rewrite that refusal or silently rebind the historical checker.
Current runs can instead use the explicit [`pilot035 resume` successor in the local PFP checkout](../../../proposal_fidelity_protocol_pfp/pilots/anomalon_woland_support/documentation/pilot035_immune_fence.md#continue-a-stopped-pilot),
which binds the child while retaining the original checker and spent evaluations.
The old descendant still needs its recorded artifact repair; its history is unchanged.

Choose a fresh state path for another run, author each returned response in the
IDE, and complete the learning review before replay. A long-lived Python host may
call the existing CLI/backend functions repeatedly to retain their existing pure
caches. This changes neither role order nor the reply/checking contract.
The recorded example uses `.scratch/oewas012/venv/Scripts/python.exe`; activate
that environment or use its executable in place of `python`. Its temporary
`drive_session.py` accepts the same CLI argument arrays on stdin and contains no
model answers. The collation retains its source digest and every actual command.

Save the JSON from the first prepared `next` report, then compare its preparation
offline through the existing boundaries:

```powershell
python -B omega_engine_woland/documentation/compare_prompt_preparation.py --report .scratch/woland-geometry/live-final/report-000.json --output .scratch/woland-geometry/offline_preparation_final.json
```

The command above is the retained historical invocation. For a new
offline comparison after relocation, run from the Anomalon repository
root with its existing runtime dependencies and selected native host:

```powershell
python -B -c "import runpy; runpy.run_path('../proposal_fidelity_protocol_pfp/pilots/anomalon_woland_support/documentation/compare_prompt_preparation.py', run_name='__main__')" --report PREPARED_REPORT.json --output NEW_COMPARISON.json
```

Replace the uppercase file arguments with an existing prepared report
and a new output path. This example was not executed during relocation
review; it does not replay or overwrite the historical measured output.

The sample observes the same seed at 28, 128 and 1024 dimensions and prepares the
same first action with organization off/on. It never dispatches a model. Its
single wall-time samples include the native bridge; they are not a benchmark.

### Measured preparation comparison

The public Pilot 035 seed already includes its admitted immune guidance. On the
captured first action, organization preserved all 871 seed bytes as an exact
prefix and produced 1,761 bytes. The PFP system prompt remained 2,468 bytes; its
user prompt grew from 11,733 to 12,745 bytes. Preparation took 32.0 ms with
organization off and 46.7 ms with it on in these individual local measurements.
No provider token or accuracy saving follows from these byte measurements.

| Dimension | Original entropy (bits) | Organized entropy (bits) | Jensen–Shannon divergence (bits) | Original / organized observation time (ms) |
|---|---:|---:|---:|---:|
| 28 | 2.778679 | 2.676714 | 0.158503 | 42.3 / 29.1 |
| 128 | 3.643446 | 3.615154 | 0.345578 | 23.7 / 26.5 |
| 1024 | 3.920280 | 3.924800 | 0.426611 | 54.7 / 57.7 |

Each row compares compatible observations within that dimension, with 16
components. Cross-row divergences are not defined by this profile. The entropy
change even has a different sign at 1024: it is not an optimization objective or
a judgment about prompt quality. Timings include process-bridge overhead and
have no repeated-sample uncertainty estimate.

These observation timings are not end-to-end swarm latency. Later full-history
coordinator submissions in the earlier cold-process attempt exceeded 225 seconds
locally. The clean example retains existing pure caches in one Python process.
Its Woland submission still took 512.2 seconds while advancing through several
host transitions and preparing learning. The collation retains command durations
separately. Those include existing orchestration, native calls and report
projection; these measurements do not isolate their individual costs or establish
low-latency orchestration. The copied native host uses Cargo's development profile
(`unoptimized + debuginfo`); no release-build performance result is claimed.
The longest combined command took 646.3 seconds, replay took 162.6 seconds, and
all guarded commands totaled 2,519.6 seconds. That sum excludes IDE authoring time
and the later authorized publication retry.

An initial live attempt exposed a real integration defect: retained history
exceeded the 1 MiB model-reply parser allowance after Begemot's contribution was
saved. The internal Pilot 035 state/report reader now has the existing native
file boundary's bounded 64 MiB allowance. Untrusted model replies retain their
1 MiB limit, duplicate-key rejection, depth limit and finite-number checks.
That partial state, its four IDE contributions and working UNS/UTS remain
preserved. A fresh run uses the repaired source; no old binding was repinned.
The correction is applied in code; the interrupted attempt remains available for
inspection rather than being rewritten into a completed run.

The fresh run then exposed a reader compatibility gap at the DDC handoff: its
new bundle had a versioned `sha256:` identity, but the retained-program reader
still required the historical bare 64-character identity. The reader now checks
the exact identity syntax for the declared bundle version; unknown versions and
aliases remain refused. The six already-sealed files stayed byte-identical.
The saved run resumed at the DDC action, with its previous role contributions,
candidate and successful finite check retained; its later learning continuation
limitation is recorded above. The reader repair changes no candidate/checker
binding and requires no native rebuild.

## Focused checks

Use an independently copied native host for captures, and keep that copy stable
until replay is complete. On restricted Windows hosts, select a writable `TEMP`
and `TMP` directory for the existing file bridge. Tests use temporary output;
they do not revise a historical capture to fit current source bindings.
Build the executable as well as its tests: test-only dependencies can hide a
missing runtime dependency. The checkpoint writer uses the existing `tempfile`
dependency in normal builds for atomic publication.

```powershell
cargo build --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_symbol_game --bin omega_symbol_game -j 1
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_engines --test prompt_density --test semantic_geometry_1024_test -j 1 -- --test-threads=1
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_prompt_civilization --lib forge -j 1 -- --test-threads=1
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_symbol_game --lib prompt_geometry -j 1 -- --test-threads=1
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_woland --test reporting_projection --test persistence_parity --test novella_parity --test complete_bout_parity --test skill_run -j 1 -- --test-threads=1
python -B -m pytest -o addopts='' -q --basetemp .scratch/geometry-checks omega_engine_woland/tests/geometry omega_engine_woland/tests/test_teamwork_reporting.py omega_engine_woland/tests/test_ddc_program_reuse.py
python -B -m omega_engine_operations.use_cases.packaging.sync_cross_host_skills --check --skills woland
```

Focused verification passed: 18 density/legacy numerical cases, five protected
Forge cases, eight native observation/checkpoint cases, eight reporting
projection cases and ten complete-bout cases. Python batches cover shared
reporting and digestion (60 cases), Forge/PFP capture (24), configuration and
checkpoints (13), graph reporting/replay (7), final-host graph capture and its
existing bound-proposal control (9), and the internal-history/parser boundary
(7). The versioned DDC reader passed 22 cases after reproducing the live refusal.
The coordinator/public-replay batch passed 19 cases. Four focused follow-up
controls cover recovered learning handoffs, missing readback and new findings.
After incorporating updated main's additive Woland declarations, all 18
reporting-projection and complete-bout cases passed again. The normal executable
build also passed after repairing references to main's relocated custody table
in the Rust include, Python reader and package resources. The table's bytes and
digest are unchanged; all three targeted IC-routing checks passed.
Legacy narrative, persistence and skill controls also passed. These are
scoped results, not a claim that the whole monorepo suite was run.
