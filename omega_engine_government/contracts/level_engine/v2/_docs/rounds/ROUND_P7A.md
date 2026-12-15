# Round P7A after the relocation: research-tree witnesses

AuthorityEffect: None. This file records a round's rulings, outcome and open
items in the v2 layout. It grants nothing.

Round P7A's engine landed on `main` before the relocation, through pull
requests #87 (`515c6131`) and #90. Its sources and records therefore sit in
the relocated packages, and its original README section is preserved in the
v1 archive (`omega_engine_symbol_game/infrastructure/tower_evidence/level_engine/v1/README.md`,
"Round P7A"). This file carries what landed after that: the later repins,
the rulings text, the scoring, and the state of the replay under the v2
layout.

## Rulings applied (the author's, 2026-09-25)

- **tree-witness.** "Yes, admit all 13." A witness from a 19L57G1 research
  tree, read only through the vendored pinned clone, is admissible evidence
  for a replay under the `19L57G1` key. The engine applies it as the
  historical `RULINGS.md` records: a second record per level (tag `T`), the
  custody booked in every such record's loss ledger (`source.witness_custody`,
  WEAKENED) and non-claims, `witness_not_sealed` retired
  (`RULED_ADMISSIBLE`), and `tree_witness_off_class` for a tree witness
  outside its checker's input class.
- **Thirteen or fourteen.** The ruling says "all 13"; the list it answered
  names fourteen levels (023, 027, 041, 044, 055, 058, 059, 060, 061, 062,
  065, 066, 071, 072), exactly the registrations then blocked by
  `witness_not_sealed`. The ruling is applied to all fourteen as listed. The
  count is recorded as a discrepancy for the author, not resolved by the
  engine.
- **Repins.** 19L57G1 is repinned to its then-current `origin/main`: `35e680ec`
  (only `CLAUDE.md` moved since `535fb553`), `ff584d44` (rung eight's merge),
  `77ad2a78` (rung nine's merge; research trees' READMEs, manifests and
  verifiers, `research/second_profile`, `ci`, `docs` and one test), and now
  `01876f3a` (the continuation ruling, #266: `CLAUDE.md`, the prose
  watchlist, `research/second*`, `ci`, `docs`). No sealed path moved, and no
  research-tree file the engine reads; the hygiene scan stays clean under the
  new watchlist. The pin is
  `PINS.json` in this directory; the active records in
  `tower_evidence/level_engine/v2` are regenerated at it.
- **Embargo.** Three items joined the list, pinned by digest (`f71756be`):
  `shortest_class_matched_witnesses` (rung eight's leftover candidate Y-1)
  and `census_undecided_rows_x6` (the undecided rows of the second
  derivation's census: two-ness, observational classes, adjacency, reach,
  branching and exhaustion, for its regimes, histories and stakes). Rung ten,
  now running, takes X-6 again (adjacency, reach, branching and exhaustion);
  those rows stay under the same item. The third,
  `second_derivation_engine_class`, covers the continuation the author ruled
  (19L57G1 #266): declaring the second derivation's engine class, enumerating
  minimal engines from its surviving stakes, its two continuation rules and
  validity rules, counting capabilities, running those engines forward
  (Challenges 3 and 4), and every FORCED column of its census. The level
  engine's own stage-change machinery is not that class. Nothing about any of
  the three items is computed; no level of the round needs one.

## Outcome

| level | outcome | research tree |
| --- | --- | --- |
| 023 | replayed (`observer_glue`) | `g014_observer_descent` |
| 058 | replayed (`shared_labels`) | `natural_sections` (the named p208b witness has no positive family) |
| 059 | replayed (`row_margin`) | `p208b_contextuality_nonlocality` |
| 060 | replayed (`site_checks`) | `p209c_stabilizer_codes` |
| 061 | replayed (`walk_relabels`) | `convention_price`, `sign_slice` |
| 062 | replayed (`face_walk_products`) | `natural_sections` |
| 065 | replayed (`register_squares`) | `native_bridge` |
| 066 | replayed (`pairing_certificates`) | `natural_sections`, `fresh_characters` |
| 072 | replayed (`chord_square_rim`) | `natural_sections` (NS-6 has squares and no rim) |
| 027, 041, 044, 055, 071 | blocked, `tree_witness_off_class` | see the registry's `missing` text |

## The replay under the v2 layout

The nine tree replays were replayed at R1 (`EVIDENCE_ONLY` each) by the
receiving side's `check_record` before the relocation, at harness commit
`b85800a1` on branch `claude/p7a-replay`, and that ledger computed
`19L57G1`: C = 20, A = 2, D = 0. Those receipts are not ported here:

- the v2 layout refuses new reach certification
  (`REACH_V2_GENERATION_UNAVAILABLE`: historical `reach-receipt/1` is
  verification-only), and
- the historical receipt store (`tower_research/reach/data/v1/receipts`) is
  immutable under the relocation ruling and pinned at 84 receipts by
  `omega_engine_operations/tests/test_level_engine_commands.py`.

So the v2 ledger still computes `19L57G1`: C = 11, A = 2, D = 0 and
`19L57G1+harness`: C = 61, A = 10, D = 0. Certifying the tree replays in the
v2 ledger needs an author decision: a v2 receipt path, or a ruling that
extends the historical store.

Pull requests #100 and #101 then merged the pre-relocation branches
(`claude/p7b-engine`, `claude/p7a-replay`) into `main`. Their receipts and
ledger landed in the legacy directory `research/mssn_sn_tower/reach/`, which
now computes `19L57G1`: C = 20, A = 2 and `19L57G1+harness`: C = 67, A = 19.
The reach gates do not read that directory; they read
`tower_research/reach/data/v1/`, which still computes 11 and 61. The same
merges routed the old layout's engine files, by rename detection, into the v1
archive (`tower_evidence/level_engine/v1/`). Neither is changed here; both
are findings for the author. One consequence is repaired here: the v1
archive now lists `FROZEN_P7B.json`, and the freeze step could not find the
commit that added it, because the branch reached `main` through a merge
whose result no longer holds the pre-relocation path. The step now reads
full history, and finds it (`17a29a88`, before any record).

## Guards

- I162 drops the new embargo item and the embargo step names the drift.
- The injection panel's anchors I62 and I93 named registry lines the ruling
  changed; they are re-anchored (I62 re-blocks 041; I93 targets the binding
  rule with tree custody). The relocation left three more anchors unmatched,
  and they are re-anchored too: `_replace` matches an LF anchor on the
  relocated CRLF sources (I94 among others), I38 names the v2 certificate
  lookup and the test that still guards it, and I39's adapter path maps to
  the v2 `adapters/` folder, guarded by the structure-map test.
- I36 expects the code as the v2 ledger check prints it, and I46 edits the
  frozen expectation where the v2 freeze step reads it (the v1 archive, in the
  injector's disposable copy). Both fire and recover.
- I58 expects the failing test's name without the pre-relocation path. I92's
  guard had gone vacuous in the relocation: the named-source test looked only
  at absolute `payload.` imports, and every relocated spec imports its
  helpers relatively; it now reads relative imports too, and I92 fires again.
- Still failing in the injector's disposable copy, as on `main` before this
  round: I35, I38 and I39 run record tests that take every path relative to
  the workspace, which the copy is not; the Lean injections (I15-I17, I37,
  I98) need a Lean root the Lean build accepts, which the copy's is not.
  Their anchors now match; the harness around them is the open item.
- `outward/reach.py`'s `lean_source_rel` names a module outside the packaged
  Lean closure with `KeyError`, as its contract says, not a context refusal.

## Left open

| item | what stands in the way |
| --- | --- |
| the nine tree replays in the v2 ledger | `REACH_V2_GENERATION_UNAVAILABLE`, and the pinned historical store (above) |
| 027, 041, 044, 055, 071 | `tree_witness_off_class`; each keeps its harness record |
| 012, 020 | embargo items (growth, removal, `duration_under_changing`) |
| 022 | `no_sealed_replay` |

## After main's integration (2026-09-26 to 2026-09-28)

`bb3dcf79` ("integrate reach receipts & contracts", the author's) moved the
receipts #100 and #101 had put in the legacy directory into the historical
store the reach gates read (`tower_research/reach/data/v1/`). The v2 ledger
now carries all nine tree replays: `reach replay` verifies 108 receipts,
none refused, and the ledger computes `19L57G1`: C = 20, A = 2, D = 0 and
`19L57G1+harness`: C = 67, A = 19, D = 0. The two paragraphs above describe
the state before that commit and are kept as written.

One consequence is repaired and one named here and not changed:
`omega_engine_operations/tests/test_level_engine_commands.py` repins
the store at 108 receipts; and the reach gates'
`target-checkers` step fails on `main` in
`test_packet_17_checksum_is_sha256_as_grammar_17_specifies`, which reads a
grammar file the tower's decomposition removed.

`ff295c01` ("keep one score, encoder, and level engine") moved the engine
into `omega_engine_operations/use_cases/level_engine/research_engine/`. Three
of its regressions broke the level engine's gate on `main`, and are repaired
by the follow-up pull request:

- `load_spec` resolved payloads beside the moved engine, where none exist, so
  `bind`, `bootstrap` and the gate's `pins` and `records` steps failed; it
  loads them from the research package they stayed in.
- The `tower_research/level_engine/engine` shims copied the implementation's
  globals into a second module object, so tests that patch an attribute
  patched the copy (eight failed) and the type checker saw no names (1664
  errors); each is now an alias of its implementation module.
- The spliced checker preamble rewrote the checker registry's digests, so
  every binding and record on `main` was stale; they are regenerated.

19L57G1 is repinned to `b368f28c` (the genesis closeout: `research/second*`,
`research/alpha_engine`, `ci`, `docs`, `.claude`, `.github`, `CLAUDE.md`).
No sealed path moved, and no research-tree file the engine reads.
