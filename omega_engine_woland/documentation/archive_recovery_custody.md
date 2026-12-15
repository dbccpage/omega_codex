# Archive recovery custody

AuthorityEffect: None.

The OEGOV intelligence archival epic uses the existing Woland digestion service
and native intelligence lifecycle adapter. Recovery must inspect cold bytes
before using them to reconstruct an archive projection or retire collection
work. A destination directory or a terminal journal label alone is insufficient.

## Recovery boundary

The prepared record binds the source ID, original locator, expected archive
location, and sealed source manifest. Verification enumerates the actual cold
files and asks the configured lifecycle adapter to seal those entries with the
original producer, class, and locator. The resulting manifest must match the
retained source manifest. Verification does not rewrite that retained evidence.
Changed, missing, additional, or transplanted bytes must refuse recovery.

An interrupted move can leave either an intact hot source or a complete cold
bundle. A pre-move retry retains the original preparation. A completed move can
reconstruct a missing archive projection, including when a matching terminal
event was already appended. The durable projection precedes a new recovery event;
a second recovery does not append a duplicate. Partial destinations and collisions
remain for inspection and are never merged or overwritten.

A corrupt main archive manifest is preserved. Its separate recovery projection
contains only validated journal-bound archives, with residuals for refusals.
Missing native verification leaves the transition unresolved. Collection
completion for an absent hot source requires the same cold-byte verification.
Its queued producer must match the retained source identity. Different producers
at one locator cannot share completed work, and ambiguous archived versions refuse
automatic completion.
The protected `_ic/nara/historical`, `_ic/odni/migrations`, and
`_ic/odni/migration` trees, and ancestors enclosing them, cannot be moved by
digestion. Checking existing cold bytes remains read-only.

This is a filesystem custody check under trusted journal, retained manifest, and
native-adapter configuration. It does not authenticate a malicious storage writer
who consistently replaces every record. It does not provide a lock or transaction
against concurrent filesystem mutation; operators must serialize archival and
keep source evidence stable. Native lifecycle eligibility and retention remain
separate decisions. ABSORBED still retains its transferred open obligation;
archival does not admit an antibody, rule, skill, or policy and grants no deletion
permission. The older harvest-snapshot miner is outside this repair.

## Local evidence scope

Validation uses temporary estates and targeted test files only. Filesystem fault
controls use a declared lifecycle double; native acceptance uses the real local
host through `NativeIntelligenceLifecycle` with an independently framed manifest
oracle.

The baseline is `6bb0f9ddff03a27efa459fa3006827b9bb5c7f1b`. Loading that original
service module in memory made all five selected custody controls fail: empty,
partial, changed, and extra cold bytes were falsely registered, and a corrupt
main manifest produced a recovery projection accepting changed bytes. Candidate
source files were not altered for this comparison.

The native acceptance executable is the explicitly selected existing
`C:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs/target/debug/omega_symbol_game.exe`,
SHA-256 `70e90235311421dda175bddc76b6c848171edb638b36dbef2eab1995422ef4b9`.
The test checks the binary hash before and after use. This identifies evidence
from that existing binary; it is not evidence of a fresh candidate build. No Rust
source changes are included in this repair. The service test independently
frames the five-file source manifest and source ID, then compares them with the
real native result, stored manifest, archive bytes, and restart behavior.

Python 3.12.10 targeted commands (repository root; writable external basetemps):

```powershell
$env:OMEGA_SYMBOL_GAME_HOST = '<selected binary above>'
$env:OMEGA_INTELLIGENCE_TEST_HOST_SHA256 = '70e90235311421dda175bddc76b6c848171edb638b36dbef2eab1995422ef4b9'
py -3.12 -m pytest -o addopts= -q omega_engine_operations/tests/intelligence_digestion/test_digestion_recovery_controls.py omega_engine_operations/tests/intelligence_digestion/test_digestion_service.py
py -3.12 -m pytest -o addopts= -q omega_engine_operations/tests/intelligence_digestion/test_ic_routed_producers.py -k 'discovery or locator_ids or bound_historical_recorder_bundle'
py -3.12 -m pytest -o addopts= -q omega_engine_operations/tests/intelligence_digestion/test_native_lifecycle.py
```

Results: 50 service/recovery cases, six selected routing cases, and one existing
native-port case passed, each command exit 0. The existing service suite initially
failed 13 of 17 cases because its fixtures used retired active paths; these now
use production routing. A historical routing double now supplies the actual
manifest schema and authority field; it remains a declared double.

Two independent Codex reviewers checked the production changes. Four controls
first exposed false completion across producer identities, and one exposed an
uncaught malformed journal kind. They pass after repair. Independent append-fault
probes also preserved pending work and recovered exactly once. Disabling only the
actual-byte comparison in memory caused all three selected partial/changed/extra
controls to fail on false archive registration (pytest exit 1); the final fresh
process passed all 50 service/recovery cases. Source bytes were unchanged by the
mutation. Changed-file F/I, helper/test C901 and diff checks pass. The service
retains four independently compared baseline C901 findings; its main method's
complexity decreased from 17 to 16.

Two separately attempted native-writer compatibility cases remain unverified:
the pinned existing executable rejects `woland_output_dir` before reaching the
digestion service. They are not counted as passing lifecycle evidence. A current
native-writer build and real-native transfer/retention negative controls remain
separate work. This repair does not complete the archival epic. Full canonical CI,
hosted checks, live providers, a broad build, and live archival were not run.
