# Moscow Operads → Omega Engine v0: Determination

Date: 2026-12-25. Base main: `795509558df07db8b6c81b45d4a8e40039e436e1`.
Question put by Jeremy Carroll: determine whether the contents of
`code/rust/omega_engine/moscow/operads/src` can or need to be designed into
`src/omega_engine_v0`, and integrate what is needed.

**Determination: no code integration from `operads/src` is warranted.** Every
component is already owned in `_v0`, is a re-export façade over external
crates, or is bound to the PolyForm-licensed canon crate. The one genuine
operadic gap (a generic coloured-operad composition algebra) is **not
implemented in `operads/src` either** — it lives in that crate's dependencies.
Detail and evidence below. Nothing was copied from the Moscow crate into
`_v0` in this pass.

## License (checked first, in-repo)

- `code/rust/omega_engine/moscow/operads/Cargo.toml` declares
  `license = "PolyForm-Noncommercial-1.0.0"`. The crate directory contains no
  separate LICENSE file (directory census: `Cargo.toml`, `src/`, `tests/`
  only); the Cargo declaration is the operative license statement found.
- `src/omega_engine_v0/Cargo.toml` declares `license = "MIT OR Apache-2.0"`
  and **zero dependencies**.
- Consequence: code from the Moscow operads crate must not be copied into
  `_v0`; doing so would contaminate `_v0`'s MIT/Apache licensing. Design
  ideas may be reimplemented clean-room as original zero-dependency code.
  This pass needed no reimplementation, so the distinction is recorded here
  and in the PR body rather than exercised.

## Census (reconciled)

`code/rust/omega_engine/moscow/operads/src` — 4 files, 43,700 bytes:

| File | Bytes | Contents |
|---|---|---|
| `lib.rs` | 2,616 | Re-export façade over 7 external crates |
| `parity.rs` | 2,373 | Parity harness vs `experiments/pfp/.../parity_vectors.json` |
| `subcolours.rs` | 13,416 | OP-18 subcolour refinement, erasure, lifecycle facets |
| `woland_swarm_operad.rs` | 25,295 | Swarm validator bundle (see sub-rows) |

Crate `tests/` (outside the assigned `src/`, noted for completeness):
`parity_vectors.rs` (5,244), `woland_swarm_operad.rs` (12,591) — both bound to
the same external dependencies.

The crate's `Cargo.toml` depends on `omega_operad_canon`,
`engine_operad_theory`, `omega_operads`, `pfp_operads`,
`omega_obstruction_transfer`, `engine_symbol_host_runtime`, `engine_types`,
plus serde/serde_json/num-bigint/num-rational/sha2/hex. `_v0`'s charter is
zero-dependency; none of these may enter `_v0`.

## Per-component determination

| Component | Verdict | Evidence / owner |
|---|---|---|
| `lib.rs` re-exports | NOT INTEGRATED | A façade/shim over 7 crates by construction; `_v0` zero-dep charter and the no-shims rule both refuse it. Nothing in it is an algorithm. |
| `parity.rs` | NOT INTEGRATED | World-B canon parity check against an external JSON file, bound to `omega_operad_canon` constants via serde_json. `_v0` owns its own verification surface (`measure`/`observe`, fixtures, Rust test suites). No `_v0` consumer exists for PFP parity vectors. |
| `subcolours.rs` — `PortColour`, erasure, `refines`, OI2/OI5 checks | NOT INTEGRATED | Bound to `omega_operad_canon::{OperadColour, SUBCOLOUR_SCHEMAS}` (the C_10 colour vocabulary, owned outside `src/`). `_v0` has no C_10 colour surface; importing the vocabulary would create a second owner inside `_v0`. |
| `subcolours.rs` — `LifecycleFacets` (5 axes) | NOT INTEGRATED | Moscow-specific lifecycle axes overlapping `_v0`'s `domain::status` / `domain::verification` territory with different semantics; no named `_v0` need. Duplication, not a gap. |
| `woland_swarm_operad.rs` — 5-seat blind handoff (`SeatId`, `validate_blind_handoff`) | ALREADY OWNED / SUPERSEDED | `_v0` `domain::retinue` carries the 22-employee retinue under the operating law (Hella-first, Begemot constructs exactly three, Koroviev opposes, Woland adjudicates); `domain::opposition` and `domain::stage_graph` own opposition and ordering. The 5-seat protocol is the older, smaller protocol. |
| `woland_swarm_operad.rs` — 7-stage sequence validation | ALREADY OWNED | `domain::stage_graph` owns stage ordering in `_v0`. |
| `woland_swarm_operad.rs` — DDC trace/motif validation | NOT INTEGRATED | The DDC alphabet's single owner is `omega_types::ddc_op::DdcOp` (re-exported here via `engine_types`). Duplicating the 8-letter alphabet in `_v0` would create a competing owner. |
| `woland_swarm_operad.rs` — `SwarmSpecialization::narrow_to` | NOT INTEGRATED | Subset-narrowing over wings/ports/`OperadColour`; the colour binding is canon-owned, and `_v0` expresses its narrowing through `domain::budget` / `domain::gate` predicates. No current `_v0` consumer names this need. |
| `woland_swarm_operad.rs` — bounded skill-operand selection (OBS-04/05) | ALREADY OWNED | `_v0` `domain::antibody` (capped injection, candidate-terms gate) and `app::sieve` / `app::forge` own operand/antibody selection and bounds. |
| `woland_swarm_operad.rs` — immune screen adapter | ALREADY OWNED | `_v0` `app::immune` + `domain::antibody`. |
| `woland_swarm_operad.rs` — `BudgetLedgerState` (micro-USD) | ALREADY OWNED | `_v0` `domain::budget` owns budget states and the three budget predicates (Slices 1–2). |
| `woland_swarm_operad.rs` — `WolandOperadReceipt` | ALREADY OWNED | `_v0` `domain::trace` (custody-bound records) and `domain::verification` own receipts; `_v0`'s discipline (digest is an index, not proof; authority only from a checker actually run) is the stricter standard and already in force. |

## The genuine gap, named honestly

The retinue operating law says operads/antibodies are learned from
conversations and permanently connected to the prompt and its family. In
`_v0` that requirement is currently realized as:

- `domain::antibody` — learned antibodies: capture → canonical signature →
  deterministic synthesis → append-only registry → capped injection, with a
  candidate-terms gate tying candidates to prompt/response/trace sources;
- `domain::template` — prompt families/templates with seat roles and
  antibody-permission contracts;
- `app::gardens` — learning candidates, mutagen proposals, trace replay
  levels;
- `app::narrative` + `domain::retinue` — the conversation record the
  learning is bound to.

What `_v0` does **not** have is a generic coloured-operad composition
algebra: typed operations with arity, substitution/composition, and
associativity/identity checks. **Neither does `operads/src`.** The
composition types live in the Moscow crate's dependencies —
`engine_operad_theory::{PlanarColoredOperad, SymmetricColoredOperad}`,
`engine_symbol_host_runtime::operad::{OperadTree, ColouredOperadPrompt}`,
`omega_operad_canon` — which are outside the assigned folder and under the
same licensing umbrella.

Therefore there is nothing in the assigned folder to steal for that gap.
Filling it is a fresh, clean-room design slice in `_v0`'s domain layer,
sourced from the *ideas* in those crates (license-checked separately), and
it should be commissioned explicitly rather than smuggled into a salvage
pass. Recommendation: **no integration now**; commission the composition
slice separately if Jeremy wants operad composition as a `_v0` primitive.

## Verification

No `_v0` code changed in this pass, so no new cargo receipt is claimed;
`_v0`'s standing receipts (162/162 debug+release at PR #1658's tree) are
unchanged by this document. This file is documentation only.
`AuthorityEffect: None` throughout; no authority was minted by this
determination — it is a review record, not a checker result.
