# Level Engine relocation validation

AuthorityEffect: None.

The cutover relocates all 1,647 files from `research/level_engine` and retires
12 remaining MSS-N reach modules. Every original file has an immutable archive,
a recorded Git revision and path, and a disposition with source and destination
SHA-256 values. Both legacy source directories are physically absent.

Baseline B is `0f39f69a19777766aff39d639a9a1d5c6fa24563`, protected by
`level-engine-pre-split-20260925`. Prerequisite PR #93 is merged. The initial
archive/contract commit precedes the implementation commit, which precedes the
legacy deletion. The shared checkout's unrelated changes were preserved.

## Acceptance evidence

| Check | Result |
| --- | --- |
| Original Python 3.14 baseline | 700 tests and freeze passed |
| Relocated suite | 716 tests; 99.14% line and 97.91% branch coverage |
| Expanded strict typing | 257 source files passed |
| Fixture parity | 93 specifications; 808 identical serialized results |
| Full artifact comparison | 837 artifacts; 464 identical, 373 metadata changes |
| Post-cutover historical replay | 84 receipts; zero refusals; exact ledger replay |
| Lean 4.34 | 52 payload modules; complete 1,019-declaration axiom census |
| Selected mutation injections | I3, I8, I14, I19 and I97 fired and recovered |
| Installed wheel outside repository | CLI, build, parity and refusal checks passed |
| Custody | All 1,647 destinations and archives plus 12 reach modules checked |

`../migration/validation.json` binds the tested source files and acceptance
receipts by SHA-256. Detailed logs are under `../migration/receipts`.
The installed build reproduces all 837 active artifact files. Missing Git history
returns `HISTORICAL_BYTES_UNAVAILABLE`; occupied output directories remain intact.
The wheel exposes both `symbol-game level-engine` and the one-release
`level-engine` alias, with no importable `research` package.

The original pins and typing checks failed before relocation; those failures
remain recorded in `baseline.json`. Intermediate failed attempts are retained.
`relocated-tests-final.log` and `relocated-types-final.log` are the superseding
successful gates. Four test modules subsequently received typing-only fixes;
19 focused cases and the expanded strict gate passed after those edits.

The changed education inventory, crosswalk, manifest and source-audit notebook
are regenerated after these evidence files are frozen. Their scoped execution
receipt lives at
`omega_engine_education/the_symbol_game/lessons/system_integration/level_engine_cutover_receipt.json`.
The previous whole-curriculum receipt retains its original scope.

## Claim boundary

Python remains a research implementation. The backlog identifies 326 modules
pending native Rust ports and classifies six additional infrastructure modules.
No production verification authority or broad mathematical theorem follows from
this relocation, fixture parity, or Lean compilation. Original rulings and
`reach-receipt/1` bytes remain unchanged. New v1 issuance is refused; active v2
bindings do not claim a new v2 reach-certification theorem.
