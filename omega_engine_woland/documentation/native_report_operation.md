# A finite report operation through Woland, PFP and Rust

AuthorityEffect: None. Reviewed 2026-10-14.

This operation installs a sufficient report for a declared finite Genesis
admission-history task. It uses Woland's existing `TeamworkAction` and PFP
preparation/replay boundary, the OS native host, the WDP report checker, the real
policy `ActionLicense`, and an engine that commits only a detached licensed
state. It is a worker operation callable from the public Woland CLI. It does
not replace the 22-role coordinator or establish that a live model swarm ran.

```mermaid
flowchart LR
  P[Retained PFP proposal bytes] --> W[Woland action and shape replay]
  W --> R[Native WDP original-task check]
  R --> O[Copy checked partition]
  O --> L[Policy licenses detached state]
  L --> E[Rust engine commits]
  E --> V[Native commit replay]
  V --> S[SQLite state and trace CAS]
```

## ENGINE-CONTRACT-COMPOSITION -> WOLAND_REPORT_INSTALL

The manifest in `omega_pipelines::report_route` binds every stage to the same
source/history carrier, questions and continuation language, entire request,
and embedded operation contract. Each edge has an exact input/output type and
effect. Altered identities, extra stages or widened effects refuse.

The structural operator only copies a checked partition. It neither searches
nor licenses. The host runtime sequences the check, operator, policy and
engine. `omega_engines::licensed_commit` never solves, evaluates merit or
mints a license: it checks target, task, contract, version and exact pre/post
digests before its single assignment. The private Rust capability never
deserializes from model or Python data. A serialized trace is evidence, not
a capability. Licensing reports `AuthorizesTransition`; the engine reports
`StateTransition`.

The general engine and operator doctrines remain partial specifications.
Their selected finite profile is executable; those results do not certify
every legacy engine or operator. Pipeline manifests describe routing while
the runtime performs sequencing. The strict v1 machine descriptor and
declarative obligations are now separated instead of claiming unsupported
descriptor fields are enforcement.

## ENGINE-WOLAND-PFP-NATIVE -> WOLAND_REPORT_INSTALL

A proposal selects only `repair_prefix`. Histories, source, questions,
continuations, old report and global task remain host-retained. PFP validates
the actual submitted envelope and preserves its bytes; its shape-only
observation still says `UNVERIFIED` and `installed_changes: false`.

The native host independently reconstructs the original WDP task, replays its
result, requires zero remaining report rank, and rejects any continuation
collision. If a global fact was requested, its original-history fiber must
certify one available answer. An empty fiber, ambiguous answer or unavailable
answer remains a refusal even after the report partition becomes sufficient.

The policy receipt's `phi` fields contain the exact finite report rank. The
legacy `gamma2_is_zero` policy field records passed finite descent/global
admission in this profile; no numerical cochain Gamma2 is inferred. Rank-zero
is accompanied by the replayed repair witness and original-task checks.

Native commit replay reconstructs the whole transition and checks its state,
trace, result and route before the trusted application requests persistence.
There is no missing-binary Python fallback. The original Genesis Python model
is an independent test oracle, not the production mathematical implementation.

## ENGINE-WOLAND-REUSE -> WOLAND_REPORT_INSTALL

An episode binds its request, operation bytes and allowance once. Preparing a
turn reserves one of at most four attempts in an on-disk SQLite transaction.
Submitting claims that ticket once. A crash after reservation or claim does
not refund it; later processes continue from the same ledger. Failure records
retain PFP bytes and the refusal. Concurrent successful computations compete
for one compare-and-swap against the same pre-state. The state and its native
trace are written atomically; the losing attempt records a conflict.

The reuse test changes the history table, protected question family and
continuation language while retaining the same native binary and declared
Python implementation bytes. A changed binary, source, task or allowance
cannot continue the old episode. This assumes the trusted Python application,
installed dependencies and retained database have not been replaced or
externally edited. SQLite custody does not authenticate a hostile host.

## Public invocation

Use the normal Woland entrypoint with an already built native host:

```bash
python -m omega_engine_woland report-operation --native-host /path/to/omega_symbol_game --db reports.sqlite prepare --episode example --request request.json --allowance 4
python -m omega_engine_woland report-operation --native-host /path/to/omega_symbol_game --db reports.sqlite submit --episode example --attempt 1 --reply reply.json
python -m omega_engine_woland report-operation --native-host /path/to/omega_symbol_game --db reports.sqlite inspect --episode example
```

`request.json` follows `omega.genesis.report-request.v1` and pins the bundled
original `model.py` and `observe.py` bytes. The prepare response contains the
PFP prompt and exact response schema. A reply's answer is the string
`{"repair_prefix":1}` when one native repair step suffices. A failed selection
may reserve another turn within the original allowance. No provider is called
by these commands.

Focused verification lives in `test_report_operation.py`, the existing native
Genesis report tests and PFP workflow tests, and the Rust engine/policy tests.
The operation's new integration is not Lean verified. It establishes neither
arbitrary-history closure nor physical quantum reconstruction, and it grants
no permission to mutate repositories, publish papers or invoke external tools.

## Contract pruning

Both YAML corpora were examined by `usage_audit.py`: source bindings, explicit
code/test/document references, symbolic boundary names and transitive contract
dependencies determine retention. Historical receipts and census lists are
not callers. Unrooted declarations and an identical operator copy were deleted;
the identity-keyed review is `omega_engine_governance/receipts/contract_usage_20261014.jsonl`.
Git retains their original bytes. Generated v1 descriptor images now represent
declarations independently of implementation bindings: a policy marker no
longer needs a fictitious crate to keep its compile-time restrictions. The
binding checker parses Rust syntax and rejects comments, strings, wrong owners
and missing declarations. The v1 gate requires zero unresolved bindings.

The census does not certify the behavior of retained contracts. Unreconciled
projections and non-v1 documents remain separately reported; descriptor images
are metadata, not executable implementations.
