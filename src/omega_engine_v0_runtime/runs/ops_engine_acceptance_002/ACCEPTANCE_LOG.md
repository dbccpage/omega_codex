# Omega Engine operational acceptance — run 002 (AMBER corrective pass)

Run 002 executes the twelve run-001 scenarios plus three corrective
additions (OE-011B, OE-013, and the Part D set PD-1..PD-4) on the
engine corrected after the AMBER review of PR #2037. Run 001 receipts
are unchanged historical evidence; nothing in this directory alters
them. Entry point (existing binary, `ops` subcommand), two
invocations against ONE persistent store (this directory):

```
omega-v0 ops --demands runs/ops_engine_acceptance_002/demands.txt \
  --store runs/ops_engine_acceptance_002 \
  --bridge ops_bridge.py --aleph-ir-bin <aleph-ir>
omega-v0 ops --demands runs/ops_engine_acceptance_002/demands_partd.txt \
  --store runs/ops_engine_acceptance_002 \
  --bridge ops_bridge.py --aleph-ir-bin <aleph-ir>
```

Toolchain: Rust 1.90 (`cargo +1.90.0`); the 1.85 default toolchain
cannot compile the runtime crates. Both invocations exited 0. Every
receipt: LLM calls 0, tokens 0, cost 0 microusd. Receipts are
canonical-form **v2**: the digest binds every material field,
including the expenditure triple, both Woland decisions (admission
and terminal), the certificate, and the obligations; run-001 v1
receipts still verify through the v1 fallback path.

## What the corrective pass changed (Part A dispositions)

1. **Receipt persistence.** `Store::append` failures are surfaced on
   the receipt (`persistence = "FAILED: …"`), printed to stderr, and
   make the CLI exit 1 — a verified receipt is never silently
   non-durable. `Store::load` distinguishes no-store-yet (NotFound =
   empty) from unreadable/corrupt (any other read error, or any line
   whose digest fails, aborts the run naming the line). Append
   re-reads the store and writes via temp file + rename.
2. **Typed bridge verification.** Bridge responses are parsed by a
   strict JSON parser; verification requires the top-level
   `verified` field to be a JSON boolean. Unit test
   `bridge_verification_is_typed`: nested, mistyped (`"true"`),
   string-embedded, and null `verified` values do NOT verify.
3. **Digest binding.** Unit test `digest_binds_every_material_field`
   mutates verification, disposition, obstruction, repair_or_lift,
   woland_admission, woland_terminal, woland_reason, can_continue,
   demand, kind, and llm_calls; every mutation breaks the digest.
   OE-011 / OE-011B demonstrate the same against the stored OE-003
   receipt in the live run (verification and disposition fields).
4. **Budget.** The repair loop's effective cap is
   `min(local demand budget, global remaining)` and every attempt
   reserves on the GLOBAL `BudgetAccountant`; the demand-local
   accountant from run 001 is gone. Unit test
   `local_budget_cannot_bypass_global`; live OE-012 below.
5. **Witnessed Prime 002 predicates.** The six continuation
   predicates are computed from witnessed run results only.
   `minimal_lift` is not witnessable by the repair loop and is
   reported `false (unwitnessed)`. OE-012's CanContinue consult
   returned `false` on the witnessed predicate set (see below).
6. **Woland admission.** A pre-execution admission step (retrieval →
   obstruction identification → candidate operads → Woland gate) runs
   before any mathematics; its decision and candidates are recorded
   on every receipt next to the terminal gate. Negative controls:
   OE-009 (unknown kind) and OE-013 (malformed identity) were REFUSED
   at admission with zero operads executed.

## AlephIR corpus (Part C)

Persistent database at `<store>/alephir/corpus.db` (SQLite via the
real `aleph-ir` binary; ingest/query/inspect only — AlephIR was not
rebuilt and no second retrieval engine exists). Ingested per run
from: the 4 seed identities, 8 checker-admitted corpus identities
(module `OpsCorpus`, generated `corpus.jsonl` records — these are
engine knowledge records, NOT Lean-corpus declarations), prior
receipts, the committed ExportIR sample
`omega_engine/alephir/tests/fixtures/dag_parity_sample.jsonl`
(6 real Aleph declarations), and any `--corpus` files.
First invocation: 18 declarations seen (12 inserted from
corpus.jsonl + 6 sample). Second invocation against the same store:
32 seen, only 14 inserted (the new receipts) and 18 duplicates —
the database persists across runs. Retrieval is consumed
STRUCTURED: `aleph-ir query`/`inspect` envelopes are parsed typed,
and the retrieved declaration's statement (recovered from its
`type_tree`) is what executes and what admission selects the checker
from. Residual: the full fm/lean corpus requires the oleans exporter
(`corpus_export.py`, Windows/olean machinery) and was not produced
in this environment; only the committed ExportIR sample was
ingested from the Lean side.

## Per-scenario results (from receipts.jsonl, this run)

| ID | Disposition | Evidence |
|---|---|---|
| OE-001 | VERIFIED | seed retrieval hit (`seed_binomial_square`); RationalIdentityChecker Pass, normal forms equal over Q^n |
| OE-002 | VERIFIED | commuted reformulation; checker Pass on its own merits |
| OE-003 | VERIFIED | CODA `coordinate_packet`; `verify_coordinate_certificate` True (norm == bound == phi); full LinearCertificate stored on the receipt as exact strings |
| OE-004 | REPAIRED_VERIFIED | signed repair certificate Pass against the original graph; fresh `identify()` audit |
| OE-005 | LIFTED_VERIFIED | `admit_lambda` on the fixture edge. **Scope: this specific Λ admission on the bowtie fixture, not a general structural-lift engine.** |
| OE-006 | REJECTED | checker Fail; counterexample at x=2 |
| OE-007 | VERIFIED | `kan::left_kan` coend quotient; independent union-find recomputation agrees. **Scope: the kan fixture (arrow-category collapse), NOT the general Symbol Game MSS-N descent criterion — the canonical SG runtime (`omega_symbol_game_runtime`) is not a dependency of the zero-dependency `_v0` crate, and wiring it needs a new dependency edge plus a build.rs code-generation audit; not done in this pass.** |
| OE-008 | VERIFIED | `identify()` syndrome recomputed in-run. **Scope: signed-graph example of the local-to-global defect shape.** |
| OE-009 | RESIDUAL_UNRESOLVED | admission REFUSED (no candidate operad, no retrieval hit); bounded-assistance obligation recorded (max_calls=1, max_tokens=2000, proposal would return unverified); nothing executed |
| OE-010 | REUSED_VERIFIED | **certificate reuse**: stored CODA certificate from OE-003 verified by `coda_verify_cert` → `verify_coordinate_certificate` only; `coordinate_packet` NOT re-run. Reuse categories demonstrated: retrieval + certificate + computational (packet solver skipped). Operad/structural reuse not demonstrated here. Elapsed 74 ms vs OE-003's 72 ms — at this scale wall time is bridge-process overhead; the avoided computation is the packet reconstruction, not measurable wall time. |
| OE-011 | TAMPER_REJECTED | verification-field mutation of OE-003's stored line: digest mismatch |
| OE-011B | TAMPER_REJECTED | disposition-field mutation of OE-003's stored line: digest mismatch |
| OE-012 | STALLED_BUDGET | repair infeasible; loop stopped at attempt 3 of 8 requested: cap = min(local 3, global remaining 9987); CanContinue = false on witnessed predicates [has_obligation=true, has_witness=false, next_carrier_declared=false, adapter_sound=false, detector_adequate=true, minimal_lift=false (unwitnessed), skeleton_preserved=true, budget_remains=false] |
| OE-013 | RESIDUAL_UNRESOLVED | admission REFUSED: identity statement has no ` == `; nothing executed (admission negative control) |

## Part D — corpus-driven execution (headline)

| ID | Disposition | Evidence |
|---|---|---|
| PD-1 | VERIFIED | `corpus_identity name=corpus_diff_cubes` — not a seed. AlephIR hit `OpsCorpus.corpus_diff_cubes`; inspect returned the statement `(x-y)*(x**2 + x*y + y**2) == x**3 - y**3`; admission selected RationalIdentityChecker BECAUSE of the retrieved record; checker Pass; certificate (statement + checker config hash) persisted on the receipt |
| PD-2 | REUSED_VERIFIED | equivalent demand: stored certificate verified against the current checker config hash and the freshly retrieved statement; checker NOT re-executed. Reuse categories: retrieval + certificate + computational (checker skipped). 11 ms vs PD-1's 14 ms (overhead-dominated; the avoided work is the checker execution) |
| PD-3 | REJECTED | negative control: same declaration name, demand claims a different (false) statement `… == x**3 + y**3`. The mismatch was recorded, no certificate was reused, the claimed statement executed on its own merits and was rejected with counterexample at x=2, y=2 |
| PD-4 | VERIFIED | second fresh corpus declaration (`corpus_binomial_four`) end-to-end, same path as PD-1 |

## Tests

`cargo +1.90.0 test --offline -p _v0`: 134 lib tests (incl. the 5
new corrective tests: digest binding, typed bridge verification,
global-budget bypass, persistence/corrupt-store surfacing,
admission refusal) + 67 integration tests — all pass.

## Not established by this run

- General operad selection (admission candidates are computed per
  demand kind from retrieval + payload shape; there is no general
  operad registry or learned selection).
- Autonomous learning / antibody acquisition beyond ingesting
  receipts and corpus records into the persistent AlephIR database.
- The general Symbol Game MSS-N descent criterion (OE-007 scope
  note above).
- Full fm/lean corpus ingest (exporter machinery not available in
  this environment; committed ExportIR sample only).
- Wall-clock speedups from reuse: at these problem sizes, process
  overhead dominates; reuse is demonstrated as avoided computation,
  not as measured time saved.
