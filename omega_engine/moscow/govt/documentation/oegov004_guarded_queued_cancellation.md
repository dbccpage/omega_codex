# OEGOV004: guarded queued cancellation prerequisite

AuthorityEffect: None.

Base: `8b8040f6459c56a82adce63d8e07276e6fd387b7`.

`TaskService.cancel_queued` adds the OEOS execution boundary needed by a future
scoped warrant consumer. It accepts one task ID, its expected queued version,
its immutable envelope digest and a caller-supplied request digest. The envelope
already binds the repository, submitted head, policy and action limits. This
method does not authenticate a human or validate a warrant; it has no new HTTP
route and does not enable Blackrod deployment.

On a fresh request, the task must still have the exact expected version and be
`QUEUED`. The service commits `QUEUED -> CANCELLED` using the existing SQLite
version and event-prefix checks before removing the in-memory queue entry.
Another worker can race outside the service lock: its committed transition wins
or loses the same store comparison. A failed cancellation save does not discard
the queue entry. No running task receives cooperative cancellation through this
method. The existing general cancellation interface is unchanged.

The `TASK_CANCELLED` lifecycle evidence digest binds `cooperative: false`,
`expected_version`, `expected_envelope_digest` and `request_digest`. An exact
retry verifies that event at sequence `expected_version + 1`, including its
queued source, cancelled destination, type and payload digest, while the current
task remains cancelled. Later operator outcome records do not prevent historical
readback. A matching retry adds no event and can remove a queue entry left by an
interruption after the durable commit. An ordinary unbound cancellation or a
different request cannot qualify as that retry.

The result proves a scheduler state transition retained in the task store. It
does not prove termination of a running process, the current live Git head,
fresh human authorization, or a completed governance incident. The future
warrant workflow must authenticate admitted host delegation, retain intent and
request bytes, and independently read the owning store before claiming an
observed effect. Cancelled tasks cannot be resurrected; authorized recovery uses
a new task.

## Targeted verification

The initial real-SQLite service test failed because `cancel_queued` was absent
(Python 3.12.10 / pytest 8.3.5, exit 1). The completed targeted file passed all
34 cases, exit 0:

```text
py -3.12 -m pytest omega_engine_operating_system/tests/test_guarded_queued_cancellation.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-guarded-cancel-green-20261011
```

The tests independently compute the literal lifecycle evidence hash and reopen
the SQLite database to compare tasks, events and outbox rows. Controls cover
malformed inputs before storage reads, exact scope/version/state refusals,
historical replay after outcome records without clock or save calls, an ordinary
unbound cancellation, a matching payload in the wrong event, rollback from an
outbox trigger and interruption after commit before queue removal. Both race
orderings use deterministic interleavings over two real SQLite connections;
they establish store CAS behavior, not threaded process containment.

An in-memory mutation of the actual `TaskService.cancel_queued` method replaced
its `_save_transition(...)` call with `updated = task`. The positive service
test failed because the returned task remained queued, exit 1. A first mutation
harness invocation stopped on its source-pattern indentation check before
executing a test; the corrected invocation produced that intended failure.

```text
py -3.12 C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/queued-cancel-mutation.py
py -3.12 -m pytest omega_engine_operating_system/tests/test_guarded_queued_cancellation.py::test_guarded_cancel_persists_one_bound_event_and_preserves_other_task omega_engine_operating_system/tests/test_task_store_service.py::test_input_requeues_and_queued_cancel_is_durable_and_idempotent omega_engine_operating_system/tests/test_task_store_service.py::test_running_cancellation_is_observed_cooperatively -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-queued-cancel-recovery-20261011
```

The fresh recovery plus two adjacent cancellation controls passed (3 passed,
exit 0). The production file SHA-256 remained
`8369fc1a320b3e1d0b753a81d2898292d2e68158f2fb917d60c9118db84e22bc`.
Scoped Ruff `F,I,C901` checks (maximum complexity 10) and `git diff --check`
passed. Two independent Codex reviewers reported no actionable production,
test or scope findings. No full canonical CI, hosted dispatch or provider run.
