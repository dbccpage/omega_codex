# OEGOV003: retaining the governing fixture's supplied context

AuthorityEffect: None.

Base: `af813b4f4388a1073d3a0064e0fce714512ff310`.

The governing-councils fixture previously ignored `WolandBoutRequestV1.carrier_context`.
A caller could supply a complete motion, evidence and dissent, but the persisted
summary contained only the fixture's own scripted carrier. This slice retains the
whole supplied context under `carrier_final.input_context` before running the acts.
The existing evidence hash and native content-addressed receipt consequently bind
that context through the final carrier and summary.

Input remains supplied material. Its namespaced fields cannot overwrite the
fixture's authority, vote count, obligations or execution markers. Provenance
distinguishes retained input from the script: the dialogue and obligations are not
evidence-derived council findings. A successful fixture remains advisory, casts
zero votes, and grants no execution or promotion authority.

The input boundary accepts a detached tree of exact JSON values, refuses cycles,
non-string object keys, nonfinite numbers and invalid Unicode, and bounds nesting
and compact UTF-8 JSON size (32 container levels including the root; 262,144
bytes). Python JSON encoding limits also apply. It refuses an oversized input instead of truncating
evidence or dissent. Validation precedes the use case's native calls, dialogue and
artifact writes; composing a swarm still performs native specialization validation.
Object key order and original JSON formatting are not retained-byte claims.

The named specialization uses the existing two-step composition:
`build_woland_spine(swarm_type=SwarmTypeV1.GOVERNING_COUNCILS, repo_root=...)`,
then `build_woland_swarm(OmegaEngineGoverningCouncilsSwarm, spine=...)`.
Passing `swarm_type` directly with the named subclass currently conflicts with
the constructor's instance-profile restriction. This slice does not change that
API. A scratch intelligence root contains the fixture and ancillary estate writes.

This is the Woland prerequisite for the persisted council consumer. It does not
add a council API operation, prove that supplied evidence is true, authenticate
dissent authors, or make scripted observations independent reviews. Persisting the
returned raw artifacts against a council session remains the next slice.

## Targeted verification

The native host was rebuilt from the base above using Cargo/Rust 1.98.0:
`cargo build -j 1 --manifest-path omega_engine/crates_rs/tests/Cargo.toml -p omega_symbol_game --bin omega_symbol_game --locked --offline`
exited 0. The resulting `omega_symbol_game.exe` has SHA-256
`fa456585069e3866824257b2fb5e332c4985371c576ed7f65793846879467505`.

Under Python 3.12.10, the new
`omega_engine_woland/test_governing_councils_input_binding.py` passed all
14 cases (`py -3.12 -m pytest <file> -o addopts= -q --basetemp <external-scratch>`),
exit 0. Each process selected the fresh binary above with
`OMEGA_SYMBOL_GAME_HOST`, and tests isolated intelligence writes in temporary roots.
Coverage includes the real named specialization, exact nested values (including
large integers, signed zero and distinct Unicode forms), detached aliases,
namespace collisions, native receipt changes after motion alteration/truncation,
an independently constructed evidence hash, and refusal before use-case effects.
The direct use-case retention case first failed against the unchanged base after
real native persistence: the supplied motion was absent, exit 1.

Two adjacent named cases in `test_governing_councils_bout_use_case.py` passed:
`test_governing_councils_fixture_execution` and
`test_governing_councils_claim_hygiene`, exit 0. The existing test file was not run
in full.

An in-memory mutation replaced the use case's input detachment call with an empty
object. The full-motion/evidence/dissent control failed on the missing context,
exit 1. Production source remained byte-identical (use-case SHA-256
`54e9d0c710c05c2f186cb38482fefed95a3ab67c90a64741988926baaa9cbc1b`).
A fresh normal process passed that same case, exit 0.

Scoped Ruff `F,I,C901` at complexity limit 10 and `git diff --check` passed.
Independent Codex review found no actionable production/test/documentation issues.
No full canonical CI, hosted check dispatch or live provider run was used.
