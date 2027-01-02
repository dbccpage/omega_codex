# OEGOV003: appeal evidence in fixture input

AuthorityEffect: None.

Base: `455e8391b9e7babc8936cc26aaf751da92ddec6f` (merged PR #775).

New scripted fixture observations of an appeal now carry the full retained
appeal into the existing governing-councils specialization. This closes the
gap where an appeal's source decision, raw dissent and available source fixture
bytes stayed in the session but the fixture received only their digest packet.
The original session and appeal decision remain unchanged by observation.

## Versioned input and validation

An ordinary meeting still produces `oegov-fixture-input-v2`. An appeal produces
`oegov-fixture-input-v3`: the same complete meeting snapshot, including current
child statements and ballots, plus the immutable `appeal_link` payload. This
retains the source snapshot and any earlier appeal ancestry, rather than a
summary or a lookup that depends on the original source row remaining present.
The command's evidence text remains the existing composite packet. Exact new
evidence text and ancestral evidence/dissent are carried inside the link.

Capture validates the typed session appeal, including route and principal
invariants, before calling the runner. A small domain validator recomputes the
raw source, command, link and context binding hashes and checks child identity,
topic, motion and composite evidence bytes. This standalone input validator
proves those custody bindings; it does not independently authenticate historic
signatures, re-adjudicate a route or confer authority. Retained fixture history
also compares the complete captured link with the validated session link.

The strict command payload decoder is shared by the appeal persistence codec
and the fixture validator. Domain code imports no infrastructure decoder. Its
deferred import handles the existing relationship between appeal source snapshots
and their retained fixture records without introducing another store or runtime.

The existing runner passes the complete snapshot through `carrier_context` to
`OmegaEngineGoverningCouncilsSwarm`. The returned summary must contain exactly
that input, and the existing six-artifact custody checks and receipt verification
remain in force. The unchanged-session check after the bout also includes the
full appeal payload. Result admission cannot substitute a different capture.

## Compatibility and limits

Historical v1 and v2 captures remain byte-identical and replayable. This includes
v2 captures made after appeal support first shipped. Such old records do not
gain captured appeal content from the current session. History may advance from
v1 to v2 to v3; once v3 appears, a v1 or v2 suffix refuses. The existing captured
statement-prefix rule applies to v3, so later speech does not rewrite old inputs.

The existing fixture input limit remains 262,144 canonical JSON bytes and a
container depth of 32. An appeal may be valid under its separate four-MiB limit
yet exceed the fixture limit. It then refuses before runner dispatch; no source
content is clipped or summarized to fit. This slice does not enlarge native
budgets, add provider authorization or rebuild the executable.

The browser displays the exact retained `input_json` string, never a parsed and
reserialized substitute. Large signed integers therefore retain their original
tokens. A separate label distinguishes v3 appeal capture from the historical
absence in v1/v2; missing or unknown input versions remain unknown. Raw content
uses literal DOM text. Scripted dialogue and obligations remain explicitly
scripted and do not become conclusions derived from the supplied evidence.

This is fixture evidence custody through the existing native-backed route.
The planned compiled council-decision admission consumer, live provider
participation, browser appeal creation, appeal resumption, root human queue,
agenda/procedure and other epic requirements remain separate work. Frozen epic
plans are unchanged.

## Targeted local evidence

The initial public regression created a source with an actual native fixture,
finalized it, appealed it and captured a fixture for the child. Both fixture
requests succeeded, but the child's input omitted the retained appeal link.
The full-link assertion failed: one failure in 6.86 s. This is an observed
production-bound missing-evidence failure, not an unavailable-runner surrogate.

The new focused file passed seven cases in 13.49 s. The additional nested-appeal
case passed separately in 3.71 s: a first appeal takes a real v3 fixture, records
an independent signed decision, then becomes the retained source of a second
appeal. That second appeal reopens, takes its own native fixture and reopens
again with both ancestor rows unchanged. These eight cases cover:

- Complete source and current-child speech/vote custody through an actual native
  fixture, with raw artifact hashes and independently retained source bytes.
- Later speech and another capture without rewriting an earlier input, followed
  by terminal replay with the source row removed and runner/current grants absent.
- An actual native legacy v2 appeal capture, byte-identical reopening/replay,
  upgrade to v3, and rejection of a separately valid native v2 suffix.
- Missing, changed and foreign links with recomputed outer input hashes; stored
  corruption refusal on read and exact retry; strict scalar bindings and the
  existing byte/depth limits. Oversized valid appeal input reaches no runner.

The existing appeal and statement-fixture compatibility files passed 50 tests
in 36.09 s. Browser fixture/decision-view checks passed 87 tests in 243.18 ms;
after softening the coverage label to describe declared provenance, the four
affected cases passed in 78.69 ms. Raw input JSON is displayed directly, including
integer tokens that would be rounded by parsing and reserialization.

The decisive mutation removed only the schema-order predicate from
`validate_fixture_history` in memory. The native migration control then returned
200 on reading the v3-to-v2 downgrade instead of refusing with 500: one failure
in 5.93 s. Original code in a fresh process passed that same control in 3.53 s.
Production source was not edited by the mutation. A first harness attempt failed
before pytest because its compiled function lacked deferred annotations; the
corrected harness produced the behavioral failure above. Scoped Ruff F/I/C901
with complexity ceiling 10 and whitespace checks passed.

The pinned executable is
`fa456585069e3866824257b2fb5e332c4985371c576ed7f65793846879467505` (SHA256), built
from `af813b4f4388a1073d3a0064e0fce714512ff310`. Its current hash was verified;
there are no Rust or Cargo changes from that build through this candidate.
All runs use isolated fixture output roots and make no paid provider calls.
No full canonical CI or hosted workflow was dispatched. Two Codex agents
independently reviewed the implementation, migration and readback boundaries.
