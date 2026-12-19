# OEOS Reconstruction 001 — Status

## Directory discrepancy (stated plainly)

The assignment names `omega_engine/OS/`. The actual directory at main
`d3e0726a8d1c272a0f560a0513f7f22af3bb5121` is lowercase
`omega_engine/os/`, containing only the two merged sources. On a
case-sensitive filesystem the uppercase path would create a separate
directory, so all deliverables are in `omega_engine/os/` beside the
sources. CHECKED.

## Line counts (mechanically generated, `wc -l`)

| File | Lines |
|---|---:|
| `mergedpython.py` (original, untouched) | 25,697 |
| `mergedmarkdown.md` (original, untouched) | 146 |
| `OS.lean` (new kernel) | 932 |
| `Tests.lean` (new executable fixture) | 214 |
| `RECONSTRUCTION.md` | 271 |
| `ARCHIVE.md` | 240 |
| `lakefile.lean` | 12 |
| `lean-toolchain` | 1 |

Original blob SHAs recomputed from fetched bytes and matched main:
`mergedpython.py` 969,539 bytes, blob
`64c2428be410637f76677afc6b87f527f0edd2ee`; `mergedmarkdown.md`
7,460 bytes, blob `e5996a202776cef43439be719dab43f3532dd60f`. CHECKED.
The assignment's "approximately 25,700 / 147" is 25,697 / 146 by
newline count.

The executable kernel plus its tests is 1,146 lines against 25,697
lines of concatenated Python — but that ratio is **not** a compression
ratio and is not claimed as one: only 3,258 of the Python lines
(KEEP 1,325 + COMPRESS 1,933) were kernel material at all. The rest was
displaced (MOVE 7,123), deferred (9,030), external (4,419), forgotten
(1,776), or unresolved (91), with knowledge preserved in `ARCHIVE.md`.
Source retirement is not earned by this iteration and is not proposed:
the merged files stay exactly as they are.

## Capabilities

- **Retained (KEEP, 2 segments / 1,325 lines)**: governed task domain
  and driven ports — 11-state lifecycle, exact allowed-transition
  graph, terminal set, five capability facets, executor/verifier
  disposition separation. IMPLEMENTED in `OS.lean`; distinctions
  PROVED where listed below.
- **Compressed (10 segments / 1,933 lines)**: task service transitions,
  executor catalog capability binding, shadow host/receipt models,
  fixture adapters, two plain CAS contracts (contract only), and the
  distilled test controls. IMPLEMENTED as `admit`, `step`, `replay`,
  `Queue`, `receiptOf`/`checkReceipt`, and `Tests.lean`.
- **Displaced (MOVE, 26 segments / 7,123 lines)**: Prompt Civilization,
  immune/antibody system, solver arena and routing, experience memory,
  route/skill records, PacketSeat, WDP/theory wire builders, native
  exact-math carriers, classifier evaluation. Not OEOS. Contracts in
  `ARCHIVE.md`; no code moved in this iteration (outside authorized
  directory). CHECKED as inventory; migration NOT_RUN.
- **Deferred (29 segments / 9,030 lines)**: daemon/HTTP API/CLI,
  checkout lease, persistence shell (idempotency, outbox, recovery),
  native Rust host seam, genesis report episodes, IC custody
  migration, and their tests. Contracts in `ARCHIVE.md`. NOT_RUN.
- **External (9 segments / 4,419 lines)**: SHA-256 binding, encrypted
  CAS, DPAPI key protection, Windows DACL/job isolation, native
  process seam, event-chain native verifier. Kernel fails closed:
  `requestExternal` always returns a typed
  `Refusal.externalUnavailable`. PROVED (`external_always_refuses`).
  No placeholder authorization, no substitute hash.
- **Forgotten (26 segments / 1,776 lines)**: retired higher-operad
  stubs, lazy Python package machinery, SQLite migration framework,
  Python-only guards and duplicate retirement tests. Reasons in
  `ARCHIVE.md`.
- **Unresolved (1 segment / 91 lines)**: `auto-review-agents` skill
  adapter owner (L10100-10190). UNRESOLVED — Jeremy to assign.

## Kernel design (`OS.lean`, one file, Lean core only, no Mathlib)

Closed inductives: `TaskState` (11), `HostCapability` (8), `Facet`,
`ExecutionDisposition`, `VerificationDisposition`, `Outcome`,
`ExternalKind`, `Refusal` (typed failures, no strings), `Event`,
`VerificationStatus`, and `AuthorityEffect` with sole constructor
`none` — there is no type converting host capability to semantic
authority. Distinct identity wrappers `TaskId`/`ExecutorId`/
`VerifierId`. Exact-natural `Budget` with componentwise `charge`.
Pure deterministic `step` transition function; `replay` fold;
bounded FIFO `Queue` with no eviction; admission requiring every
required capability *available* (all five facets observed-true), not
merely registered. Completion only via `verify` by a verifier distinct
from the executor, bound to the exact successful execution record.
Receipts verify only via `checkReceipt` binding to the exact task
record; a fabricated `verifiedBy` receipt fails (checked in tests).

## Theorems — PROVED (34, axiom audit reconciled 34/34)

Budget: `charge_zero`, `charge_steps_add`, `charge_wall_add`,
`charge_cost_add`, `charge_none_of_steps_over`.
Capability: `available_registered`, `available_authorized`,
`registered_not_available`.
Graph: `terminal_no_allowed`, `completed_only_from_verifying`,
`finish_target_ne_completed`, `unknown_distinct_and_recoverable`.
Outcome separation: `budgetExhausted_ne_obstruction`,
`cancelled_ne_failed`, `statusUnknown_ne_failed`.
External: `external_always_refuses`.
Admission/queue: `admit_refuses_unavailable`, `admit_ok_submitted`,
`enqueue_preserves_existing`, `enqueue_full_refuses`.
Transitions: `step_terminal_refuses`, `step_preserves_identity`,
`step_budget_nonincrease`, `step_allowed_or_same`,
`step_invalid_refused`, `step_completed_only_via_verify`,
`executor_success_not_completed`, `cancel_distinct`,
`cancelRequested_monotonic`.
Replay: `replay_append` (deterministic replay composition).
Receipts: `receipt_authority_none`,
`receipt_unverified_without_verification`, `checkReceipt_sound`,
`checked_verified_receipt`.

Axiom audit: `#print axioms` run for all 34 theorems (audit file kept
outside the deliverable directory). Result: 11 depend on no axioms,
the rest only on standard `propext` and/or `Quot.sound`. No `sorryAx`,
no invented axioms, no `Classical.choice`. CHECKED. Grep confirms no
`sorry`/`axiom`/`admit` tactic in `OS.lean`/`Tests.lean` (the word
"admit" occurs only as the admission function name). CHECKED.

These proofs establish properties of the pure transition function
only. They do not establish correctness of any external service,
operating-system effect, native compiler behavior, or the Python
implementation. ASSUMED: nothing beyond Lean core semantics.

## Compilation and tests — actually executed

Toolchain: repository root and `fm/lean/lean-toolchain` both pin
`leanprover/lean4:v4.33.0` (CHECKED via connector); that toolchain is
installed locally and is pinned again in `omega_engine/os/lean-toolchain`
so the directory builds standalone. Local elan also has v4.10.0 and
v4.35.0; neither was used. Minimal `lakefile.lean` (12 lines) inside
the authorized directory only: `lean_lib OS`, `lean_exe Tests`.
No Mathlib, no other dependencies.

Commands run in `omega_engine/os/` (clean tree, `.lake` removed first):

```text
$ lean --version
Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)
$ lake build
Build completed successfully (6 jobs).        # exit 0
$ ./.lake/build/bin/Tests
PASS admission+execution+verification completes
... (24 PASS lines) ...
receipt: task=1 state=OEOS.TaskState.completed outcome=some (OEOS.Outcome.completedVerified) verification=OEOS.VerificationStatus.verifiedBy { raw := 9 } authorityEffect=OEOS.AuthorityEffect.none
24/24 checks passed                          # exit 0
```

CHECKED. The 24 checks include negative controls: invalid transition,
terminal-state refusal, budget exhaustion, registered-but-unavailable
and absent capability admission refusal, same executor/verifier
refusal, fabricated verified receipt failing `checkReceipt`,
cancellation ≠ failure, unknown ≠ failure with recovery, obstruction ≠
budget exhaustion, external crypto/database fail-closed, queue-full
no-eviction. Controls can fail: a mutated copy (expected remaining
cost 971 instead of 970) printed `FAIL budget charged exactly …`,
`23/24 checks passed`, exit 1. CHECKED (mutant kept outside the
deliverable directory).

Not run: no HTTP server, database, live model call, shell execution,
or filesystem mutation was performed or is implemented. The native
executable is a deterministic fixture (`Tests`), not `omega_engine.exe`
and not a production service. Production readiness is not claimed.

## Unresolved dependencies and remaining obstructions

- UNRESOLVED: `auto-review-agents` adapter ownership (above).
- UNRESOLVED: `final_omega_engine_system_architecture_20260812.md`
  named as baseline in mergedmarkdown.md; not in this directory, not
  fetched (outside authorized scope).
- External adapters owed before any live use: SHA-256/event-chain
  binding with pinned tip, encrypted CAS + DPAPI (Windows) or
  equivalent key protection, process isolation/sandbox, PostgreSQL
  persistence shell (idempotency/outbox/recovery), loopback daemon/API
  if still wanted, native host seam to
  `src/omega_engine/symbol_game_runtime/`. Each fails closed until
  built. `src/omega_engine/` existence and crate listing CHECKED;
  its contents were not read and the Rust workspace was not modified.
  `omega_engine/crates_rs/` does not exist at main (CHECKED); no
  reference to it exists in the merged Python (0 hits).
- fm/lean mathematics was not modified; no new mathematical
  abstraction was needed, so none was invented. The kernel's
  `Outcome.mathematicalObstruction` is a reported disposition, not a
  mathematical object.
- Budget model covers steps/wall/cost ceilings from `ActionLimitsV1`;
  enforcement of wall-clock and cost against real effects is external
  and NOT_RUN. `mutating` is carried on the task; the checkout-lease
  semantics that gave it force are DEFERred (ARCHIVE.md).
- Identity/provenance handles are naturals in the kernel; binding them
  to repository/HEAD/policy digests (Python `TaskEnvelopeV1`) requires
  the external custody/crypto adapters and is NOT_RUN.
