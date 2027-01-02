# Omega Engine operational acceptance — run 003 (second AMBER corrective pass, PR #2044)

Run 003 executes the run-001/002 scenarios plus the new corrective
controls on the engine corrected after the AMBER review of PR #2044
(head `5359e141`). Runs 001 and 002 and their receipts are unchanged
historical evidence; nothing in this directory alters them.

Entry point (existing binary, `ops` subcommand), Rust 1.90
(`cargo +1.90.0`; the 1.85 default toolchain cannot compile the
runtime crates). Eleven invocations, all exit 0:

```
# main store (this directory)
omega-v0 ops --demands runs/ops_engine_acceptance_003/demands.txt \
  --store runs/ops_engine_acceptance_003 \
  --bridge ops_bridge.py --aleph-ir-bin <aleph-ir>
omega-v0 ops --demands runs/ops_engine_acceptance_003/demands_partd.txt \
  --store runs/ops_engine_acceptance_003 \
  --bridge ops_bridge.py --aleph-ir-bin <aleph-ir>
# three-invocation carry-forward store (store_corpus3/), one invocation each:
omega-v0 ops --demands .../demands_corpus3_1.txt --store .../store_corpus3 ...
omega-v0 ops --demands .../demands_corpus3_2.txt --store .../store_corpus3 ...
omega-v0 ops --demands .../demands_corpus3_3.txt --store .../store_corpus3 ...
# ambiguity store (store_ambig/):  demands_ambig.txt
# ineligible-prior store (store_ineligible/): demands_ineligible_1.txt, then demands_ineligible_2.txt
# budget store (store_budget/): demands_budget_seed.txt, then demands_budget_refused.txt --max-ops 0
# budget competition store (store_budget1/): demands_budget_compete.txt --max-ops 1
```

Every receipt in every store: LLM calls 0, tokens 0, cost 0
microusd. All receipts written by this run are canonical form
**v3** (`"canon":"v3"`).

## Dispositions against the AMBER review of PR #2044

### P0-1 — Receipt integrity: FIXED

- Canonical form v3 is the repository's existing canonical JSON
  implementation — `jcs_subset.rs` (RFC 8785 subset,
  `omega.canon.jcs-utf16.v1`) — `include!`d into `ops.rs`. No new
  serialization framework was invented. The v3 digest binds every
  material field as a typed JCS object: arrays keep their element
  boundaries, strings keep their exact contents; the expenditure
  triple, both Woland decisions, the certificate, the obligations,
  and the new `reuse_kind`/`source_receipt` fields are all bound.
  Deliberately unbound (as in v2): `elapsed_ms` (timing is not
  evidence) and `persistence` (a fact about the write itself).
- The review's counterexample is now a unit test
  (`canonical_v3_preserves_boundaries_v2_forgot`): `["OP-A;OP-B"]`
  vs `["OP-A","OP-B"]`, and a field-boundary shift across `|`,
  canonicalize identically under v2 (asserted, for the record) and
  **differ** under v3.
- Receipt validation is strict typed JSON parsing
  (`parse_receipt_line`): duplicate keys, missing required fields,
  wrong field types, unknown dispositions, malformed JSON, and a
  non-null `authority_effect` (an immutable schema value, enforced)
  are all refused. No material field is reconstructed by substring
  extraction anywhere in the module (the `extract` family is gone).
  Negative controls are unit tests
  (`receipt_validation_refuses_bad_lines`) plus the live tamper
  controls OE-011/OE-011B (both TAMPER_REJECTED under v3).
- **Historical-evidence limitation, stated plainly:** v1/v2 receipts
  (runs 001/002) still verify through their own delimiter canonical
  forms so the historical record stays checkable, but their
  integrity guarantee is weaker — the v2 form provably forgets the
  distinctions above. They are evidence of what the engine recorded
  then, under the integrity of the form then in use; they were NOT
  rewritten or re-sealed.

### P0-2 — Reuse semantics: FIXED

- Two different operations are now distinguished in code, in the
  receipt fields (`reuse_kind`, `source_receipt`), and in this log:
  - **Verified-result caching** (`reuse_kind =
    "verified_result_cache"`): the identity path. An eligible prior
    receipt's statement record matches the freshly retrieved
    statement, the checker name, and the current checker config
    hash. Statement/config matching alone does **not** verify the
    identity mathematically, and the receipt text now says so:
    authority rests on the prior receipt's verified disposition
    plus store digest integrity. (Runs 001/002 called this
    "certificate verification"; that label was wrong and is
    corrected here and in the code.)
  - **Mathematical certificate verification** (`reuse_kind =
    "certificate_verification"`): the CODA path only (OE-010). The
    stored certificate is rechecked by its own verifier
    (`verify_coordinate_certificate`) with no packet reconstruction.
  - A store hit where the checker re-executes in full is recorded
    as `reuse_kind = "retrieval_recompute"` — retrieval happened,
    computation was not avoided, and the record says so.
- **Eligibility gate:** reuse of either kind requires the prior
  receipt to carry a successful verification disposition
  (VERIFIED / REUSED_VERIFIED / REPAIRED_VERIFIED /
  LIFTED_VERIFIED) with a valid digest. A certificate attached to a
  REJECTED or otherwise ineligible receipt is never reused
  (unit test `reuse_eligibility_requires_success_disposition`,
  including a digest-valid re-sealed REJECTED receipt; live control
  IN-1/IN-2 below).
- **Carry-forward:** a reuse receipt carries the original statement
  record/certificate AND the original source receipt reference
  forward (`source_receipt` names the first receipt that produced
  the evidence, not the previous one). Demonstrated live in
  `store_corpus3`: CD-1 VERIFIED (executes, persists the record),
  CD-2 cache hit sourced from CD-1, **CD-3 — the third consecutive
  invocation — still a cache hit, certificate present,
  `source_receipt = CD-1`** (not CD-2).
- PD-2 in the main store is the same cache path (source PD-1,
  11 ms vs PD-1's 17 ms; no speedup is claimed from two samples).
  OE-010 certificate verification: 74 ms vs OE-003's 108 ms; the
  avoided computation is the `coordinate_packet` solver run, not
  wall-clock — no speedup is claimed.
- **AlephIR name resolution refuses ambiguity:** resolution tiers
  (full name → dotted suffix → bare suffix) refuse any tier with
  more than one candidate. Live control AMB-1 (`name=cubes`):
  REFUSED before execution — "ambiguous AlephIR name match for
  \"cubes\": 2 declarations match (OpsCorpus.corpus_diff_cubes,
  OpsCorpus.corpus_sum_cubes); refusing to select one silently".
  Unit test `pick_hit_refuses_ambiguous_suffix_matches` covers the
  tiers including the live `_cubes` collision shape.

### P0-3 — Budget: FIXED

- The ignored post-execution reservation in `finish()` is removed.
  Ordering is now **Reserve → Execute → Settle** for every demand:
  `execute_one` reserves one global unit (1 call / 1 op / 1 token)
  before ANY branch executes — identity, CODA, repair, lift,
  report, Kan, tamper check, corpus, unknown kinds alike. A failed
  reservation returns a STALLED receipt recording the refusal; no
  mathematics executes. (Settle remains the Woland terminal gate in
  `finish()`; repair attempts keep their per-attempt global
  accounting from the previous pass.)
- **Declared policy:** the tamper check is an executable branch
  like any other and consumes one budget unit; under an exhausted
  budget it is refused before execution, exactly like a computation
  demand.
- Live controls: `store_budget` — B-0 seeds a verified receipt
  (default budget); under `--max-ops 0`, B-1 (identity) and B-2
  (tamper_check against B-0) both come back STALLED_BUDGET with
  **zero executed operads** and a `[budget]` refusal at admission —
  B-2 is refused, NOT tamper-rejected, because the check never ran.
  `store_budget1` under `--max-ops 1`: BC-1 VERIFIED, BC-2 refused
  before execution. Unit test `budget_reserved_before_execution`
  covers all three shapes. One gate refinement came with this:
  exhaustion caused by a demand's own reservation consuming the
  final unit no longer converts that demand's completed
  verification into a stall — exhaustion blocks the NEXT demand.

### P1 — Prime 002 predicates: FIXED (four predicates corrected to false)

The canonical contracts were read at
`atlas/ANA-009-PRIME-ALGOS/docs/residual_aware_can_continue.md`
§1.1 and `levels/level_05_prime_002_continuation_and_can_continue.md`
§2. Measured against them, the run-002 observations do **not**
witness four of the predicates, which are now sent **false**:

- `next_carrier_declared` — conjunct 3's sealed evidence is a
  BoundCarrierManifest (carrier digest and d₀ boundary operator
  declared). The loop constructs the next graph but declares
  neither. **false.**
- `adapter_sound` — conjunct 4 requires an adapter check
  certifying soundness **with an explicit loss ledger
  L_adapter**. One host-checker Pass on one certificate is instance
  correctness, not a booked loss ledger. **false.**
- `detector_adequate` — conjunct 5 requires DetectorAdequacy
  evidence (a detector configured for the target carrier
  separating claim from counterclaim). `identify()` merely running
  exhibits no such evidence. **false.**
- `skeleton_preserved` — conjunct 7 requires the certified lower
  data preserved (or the loss booked in a LossLedger).
  Protected-sign and H₁-dimension equality are two *selected*
  invariants, not the certified skeleton, and no loss ledger is
  booked. **false.** (The receipt still reports the selected
  invariants' equality as an observation, labelled as such.)

`has_witness` stays certificate-derived: conjunct 2 in the
reconciliation document reads "a dual witness certificate χ **or
replay certificate** certifies the current step", and the repair
certificate is exactly that. `minimal_lift` stays false
(unwitnessed, as before). In run 003's OE-012 the payload sent was
`has_obligation=true, has_witness=false` (no certificate was
produced), the four contract predicates false, `budget_remains`
as computed; `CanContinue = false`. Unit test
`prime002_payload_keeps_unwitnessed_predicates_false`.

### Owner item 1 — jcs_subset.rs consolidation: DONE

Census (every `include!`/reference to either copy, repo-wide):

- Byte-identical copies (md5 `311eae39285cc8ec9d4bf4dfaf101c89`):
  `omega_engine/crates_rs/jcs_subset.rs` and
  `src/omega_engine_v0_runtime/crates/jcs_subset.rs`.
- Build consumers of the crates_rs copy, all via the identical line
  `include!("../../../../../omega_engine/crates_rs/jcs_subset.rs");`:
  `omega_kernel`, `omega_woland`, `omega_symbol_game`,
  `omega_policy` — all four at
  `src/omega_engine_v0_runtime/crates/<crate>/src/jcs.rs`.
  (Correction, same pass: the first push of this pass briefly
  placed the woland/symbol_game rewires at non-existent
  `omega_engine/crates_rs/...` paths; the error was caught on
  read-back, the two spurious files were deleted, and the rewires
  were re-pushed at the real paths above, verified byte-identical
  to main except the include line.)
- Sole build consumer of the runtime copy: `omega_types`
  (`include!("../../jcs_subset.rs");`). As of this pass, `_v0::ops`
  is a second consumer of the runtime copy (the v3 canonical form).
- Non-build references: the governance contract twin
  `omega_engine/moscow/govt/_law/50_os/omega_kernel_jcs_subset_contract.py`
  (+ `.contract.yaml`) records `"file": "crates_rs/jcs_subset.rs"`;
  `omega_engine/pmo/plans/crates-rs-inventory.md` and
  `atlas/ANA-001-OEOS/docs/engine_contracts.py` mention the path;
  historical DAG receipts name it. These are records, not build
  inputs.

**Canonical owner: the runtime copy**
(`src/omega_engine_v0_runtime/crates/jcs_subset.rs`) — it lives in
the active runtime workspace that actually builds, its existing
consumer geometry (`../../jcs_subset.rs` from
`crates/<crate>/src/`) is the one the live tree already uses, and
the crates_rs tree is the one being exhausted (PR #2033). All four
crates_rs consumers are rewired to the identical include line
`include!("../../jcs_subset.rs");` — the same relative geometry
`omega_types` already used, valid from both crate homes. The
crates_rs copy is **deleted** on this branch (deletion explicitly
authorized by Jeremy for this item).

Build evidence: `omega_kernel`, `omega_types`, and `omega_policy`
compile against the canonical copy in the staging workspace (all
three are members of it). `omega_woland` and `omega_symbol_game`
are not members of the buildable staging workspace; their rewired
lines are byte-identical in form and geometry to the three that
do build, but their compilation is **not** verified here — named
residual, not hidden.

Named residual (records, not build inputs): the governance
contract twin above still records the old `file:` path. It is a
generated governance record; regenerating twins is the governance
engine's job, not this pass's, and the file was not hand-edited.
The PMO inventory and ANA-001 contract doc mentions are likewise
historical/descriptive records left as-is.

### Owner item 2 — canonical Symbol Game wiring for OE-007: BLOCKED

OE-007 in run 003 remains the `kan::left_kan` fixture, explicitly
labelled fixture scope in `demands.txt`, in the receipt, and here.
The canonical SG runtime was examined in source
(`omega_symbol_game_runtime`: `lib.rs`, `interface.rs`,
`driver.rs`, `symbol_game_host.rs`, `cochain.rs`, and the `symgam`
binary). The concrete blocker, two independent parts:

1. **No admissible dependency path.** `_v0` is zero-dependency by
   crate contract (empty `[dependencies]`, "zero-dependency Omega
   Engine v0", RN-030 ledger). `omega_symbol_game_runtime` depends
   on ~15 crates including `omega_prompt_civilization`,
   `omega_wdp`, `omega_engines`, `omega_quantum_physics`,
   `omega_homology`, `omega_holonomy`, and `serde`. A direct
   dependency would void the crate contract. The bridge precedent
   was checked next: the runtime's binary surface is `symgam
   --describe` / `classify-board` / `detect` (stdin JSON) — none of
   these evaluates a quotient-descent/enabledness criterion.
2. **No such criterion exists in the canonical runtime to wire
   to.** Its library is a round-loop host: packets, F2 gauge
   boards, rational LP, rewriting obligations, and a prompt-turn
   driver whose descent contract operates on prompt artifacts and
   DDC step rows — not on the OE-007 demand shape (a finite arrow
   category collapsed by a left Kan coend quotient), and it
   exposes no enabledness + result-consistency (MSS-N) descent
   evaluation over anything like it.

Wiring either surface into OE-007 would relabel the fixture as SG;
per the commission, that is a failure of this item, not a
completion. The item stays **RED** until either the SG runtime
grows a descent-criterion entry point over quotient data, or a
demand kind is defined whose shape the existing SG driver
actually consumes.

### Operational continuation — corpus: residual stands

Re-checked: no larger committed ExportIR corpus exists in the
repo. The only committed ExportIR corpus remains
`omega_engine/alephir/tests/fixtures/dag_parity_sample.jsonl`
(6 declarations), which this run ingests (see below). The full
fm/lean corpus ingest remains blocked on the oleans exporter
(`corpus_export.py` needs the Windows/olean machinery, not
runnable in this VM). Nothing was fabricated.

AlephIR persistent corpus, main store: invocation 1 ingested 18
declarations (12 generated seed/OpsCorpus records + 6 ExportIR
sample), 0 duplicates; invocation 2 saw 32 (26 generated + 6
sample), 14 inserted, 18 duplicates — the corpus database persists
across invocations in the store.

## Main-store results (18 receipts)

| ID | Disposition | reuse_kind | source | elapsed |
|---|---|---|---|---|
| OE-001 | VERIFIED | — | — | 6 ms |
| OE-002 | VERIFIED | — | — | 5 ms |
| OE-003 | VERIFIED | — | — | 108 ms |
| OE-004 | REPAIRED_VERIFIED | — | — | 0 ms |
| OE-005 | LIFTED_VERIFIED | — | — | 0 ms |
| OE-006 | REJECTED | — | — | 9 ms |
| OE-007 | VERIFIED (kan fixture scope — SG wiring BLOCKED, above) | — | — | 0 ms |
| OE-008 | VERIFIED | — | — | 0 ms |
| OE-009 | RESIDUAL_UNRESOLVED (admission refusal) | — | — | 0 ms |
| OE-010 | REUSED_VERIFIED | certificate_verification | OE-003 | 74 ms |
| OE-011 | TAMPER_REJECTED | — | — | 1 ms |
| OE-011B | TAMPER_REJECTED | — | — | 1 ms |
| OE-012 | STALLED_BUDGET | — | — | 99 ms |
| OE-013 | RESIDUAL_UNRESOLVED (admission refusal) | — | — | 6 ms |
| PD-1 | VERIFIED | — | — | 17 ms |
| PD-2 | REUSED_VERIFIED | verified_result_cache | PD-1 | 11 ms |
| PD-3 | REJECTED | — | — | 17 ms |
| PD-4 | VERIFIED | — | — | 17 ms |

Control stores: CD-1 VERIFIED → CD-2 cache (src CD-1) → CD-3 cache
(src CD-1, certificate carried); AMB-1 REFUSED (ambiguous);
IN-1 REJECTED → IN-2 REJECTED by re-execution (no reuse);
B-1/B-2 STALLED under zero budget (nothing executed);
BC-1 VERIFIED, BC-2 refused under a one-unit budget.

## Tests

`cargo +1.90.0 test --offline -p _v0`: **142 lib tests passed**
(134 at run 002, +7 new corrective tests, +1 from the included
JCS file's own test module), 18 + 9 integration tests passed,
0 failed. `omega_engine_v0_runtime` test suites pass. New tests:
`canonical_v3_preserves_boundaries_v2_forgot`,
`receipt_validation_refuses_bad_lines`,
`historical_v2_line_still_verifies`,
`budget_reserved_before_execution`,
`reuse_eligibility_requires_success_disposition`,
`pick_hit_refuses_ambiguous_suffix_matches`,
`prime002_payload_keeps_unwitnessed_predicates_false`.

## Still RED after run 003

- Canonical Symbol Game descent for OE-007 (blocked, above).
- Full fm/lean corpus ingest (oleans exporter unavailable here).
- `omega_woland` / `omega_symbol_game` compilation against the
  canonical JCS copy (rewired, geometry-identical, not built here).
- Governance contract twin for `omega_kernel:jcs_subset` still
  records the pre-consolidation path (generated record; left for
  the governance engine).
- General operad selection, autonomous learning, measured reuse
  speedups: not attempted, as before.
