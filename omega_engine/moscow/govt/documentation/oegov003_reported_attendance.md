# Reported attendance for configured council sessions

AuthorityEffect: None.

Configured sessions can record an operator's attendance reports without treating
the frozen roster, submitted ballots, attributed statements or invitations as
proof that anyone attended. Each subject is explicitly reported `PRESENT`,
`ABSENT` or `UNKNOWN`. A subject with no report remains unknown.

## Public flow

`POST /api/councils/meetings/{session_id}/attendance`, also available as
`/attendance?session_id=...`, uses the existing operator credential and accepts:

```json
{
  "context_digest": "<frozen context SHA256>",
  "request_id": "attendance-1",
  "target_type": "SEAT",
  "target_id": "<exact frozen seat ID>",
  "presence": "PRESENT",
  "previous_report_sequence": null,
  "note": "Operator supplied report."
}
```

`target_type` is `SEAT` or `INVITED_GUEST`. Seats must belong to the frozen
context. Version `standing-invitations-v1` supplies four guest report subjects:
`blackrod`, `woland-retinue`, `yeshua-ha-notsri`, and `god-open-invitation`.
These labels identify subjects of reports; they authenticate no individual,
provider run, guest appearance or divine presence. Seat and guest namespaces
remain distinct, without inferring identity from a seat's role.

The server fixes provenance to `OPERATOR_REPORTED` and identity verification to
`UNVERIFIED`. A bearer credential admits the operator request but does not
identify an individual reporter. Caller-supplied principal, verified, source or
weight fields are refused. Notes retain exact UTF-8 text up to 8192 bytes.

The decision read includes `attendance.entries` and a derived `attendance.current`
view for every frozen seat and defined guest subject. Unreported subjects have
`presence: UNKNOWN`, `report_sequence: null`, and `note: null`. An explicit
unknown report retains its sequence and note. The browser displays both latest
reports and correction history, using literal text rendering, separately from
recorded ballots and attributed statements.

## Correction, replay and storage

The first report for a subject requires a null predecessor. A correction names
that subject's latest `previous_report_sequence`; stale or missing predecessors
refuse. Corrections append to the history, preserving the prior report. Sequence
numbers describe persistence order within attendance only. They do not establish
wall-clock event order or a unified chronology with observations.

Required request IDs and command digests bind each report to its exact command,
session and frozen context. An identical key replays the current stored view
without writing, including after later corrections or a terminal session result.
Changed reuse conflicts. A new report after resolve, veto or rejection refuses.
The existing `BEGIN IMMEDIATE` unit of work serializes predecessor checking and
the write; rollback consumes no durable sequence or request ID. This is a
subject-specific predecessor check, not general aggregate version enforcement.

The existing session row gains nullable `attendance_json`; historical NULL is
an empty report history. A strict `oegov-attendance-v1` envelope binds session,
context, guest vocabulary version and ordered entries. Decode checks exact
fields/types, unique keys, contiguous sequences, command digests, valid subjects
and every predecessor link. Duplicate JSON keys and inconsistent/transplanted
content refuse loading. The latest view is derived, not separately persisted.

Reports leave session status, ballots, voting eligibility, quorum, derived
outcome, decision receipt, observations and finalization metadata unchanged.
They are outside the decision receipt and confer no action authority. The
custody checks assume trusted local storage; they do not authenticate a coherent
rewrite of that storage. Legacy advisory meeting-runner attendance claims are
not inputs to this configured-session record.

This slice exposes recording through HTTP and viewing through the existing
browser. Agenda adoption, amendments, action assignment, actual participant
authentication and an interactive attendance-entry form remain separate work.

## Targeted evidence

The new attendance integration file exercises public writes and SQLite restart,
unknown subjects, correction/replay and refusal, receipt preservation, rollback,
corruption and serialized competing corrections. The existing browser file
covers literal history display and explicit uncertainty.

Executed on 2026-10-11 against base
`d33721a27c9d2d5a496b6862f523ad1b2153649e`: Python 3.12.10,
`py -3.12 -m pytest -o addopts= -q` with external scratch `--basetemp`
directories. `test_council_attendance.py` passed 30 cases. Four selected adjacent
cases passed: the keyed terminal replay control in
`test_council_finalization_retries.py` and the historical terminal retry control
in `test_council_rejected_finalization.py`. Each has two parameter cases; their
full files were not repeated.

`node --test omega_engine_governance/tests/frontend/council_decisions.test.cjs`
passed 28 cases under Node 25.3.0. Before implementation, the public attendance
control failed with HTTP 404, and four new browser controls failed while the
24 existing cases passed. The added migration and serialized two-writer controls
ran against actual local SQLite; they do not claim protection for detached
writers outside the application transaction.

An in-memory mutation removed attendance retry equality. Reusing a key with a
changed note then returned HTTP 200, and the required HTTP 409 conflict control
failed, exit 1. The run confirmed unchanged aggregate source bytes. A fresh normal
process passed the same control, exit 0.

Changed Python passed Ruff 0.14.13 `F,I,C901`; the unit-of-work file passed `F,I`
with its unchanged `_apply_schema` complexity of 11 outside this slice's constant
addition. Independent Codex backend and full-slice reviews found no actionable
issues. No full canonical CI, hosted check dispatch, native build or provider was
used.
