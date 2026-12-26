# LFIR R0–R5 / F01–F14 — Mapping into the Existing Aleph IR Schema

AuthorityEffect: None. Stage A+B deliverable: **mapping only**. No new
code schema is implemented here, no second IR is introduced, and no
competing Aleph enumeration is proposed. The existing schema surfaces
mapped onto are, at pin `6fa8c1ce`:

- Python: `omega_engine_one_aleph_ir/aleph_ir/` (`ir.py` `DeclRecord` +
  `Interner`, `inventory.py`, `index.py`, `detect.py`, `generalize.py`,
  `reconstruction.py`, `verify.py`, `evaluate.py` `evidence_status`,
  `obstruction.py`, `transport_ir.py`, `distinction_contract.py`
  `STATUSES`, `conditions.py`, `corpus.py`) and `llr/` + `aleph_ir/llr.py`.
- Rust: `src/alephir/` (`outcome.rs` `MathematicalOutcome`, `inventory.rs`
  canonical-module assignment, `store.rs`, `expr.rs`).
- Lean: `fm/lean/AlephIR/` (`ReconstructIR`, `DemandCheck`, `ExportIR`,
  `KernelCongruence`, `SubstDemand`) as the replay/checking backend.

## Reconstruction levels R0–R5

| Level | Meaning (charter) | Existing surface | Verdict |
|---|---|---|---|
| R0 Indexed | Source declaration identified | `ir.py` `DeclRecord`/`Interner`; `inventory.py`; Rust `inventory.rs` + `store.rs` | **Covered.** No new machinery. |
| R1 Classified | Assigned canonical Aleph path(s) | Rust `inventory.rs` canonical-module assignment against `_aleph_tree` (schema `aleph_address_tree_v1`); `index.py` | **Covered**, with the fence that classification is assignment to the enumeration, not decomposition. R1 ≠ R2. |
| R2 Structurally decomposed | Decomposition into declared Aleph constructions | `detect.py` (candidate/law detection), `generalize.py`, `conditions.py`, `transport_ir.py` decomposition records | **Partial.** Candidate decomposition exists; there is no per-declaration record field that states "R2 achieved" distinctly from R1. Stage C adds that field to the existing record, not a new schema. |
| R3 Definitionally reconstructed | Definitional equivalence under a specified Lean environment | `reconstruction.py` (`reconstruct_shard`, exact-source replay `_replay`/`_replay_inputs`); Lean `ReconstructIR`/`KernelCongruence` | **Covered as a procedure.** Receipts exist in the replay path; the R3 label is a name for its success outcome, not a new checker. A failed `rfl`/replay does not establish inequivalence. |
| R4 Mathematically reconstructed | Independent mathematical equivalence established | `verify.py` + `evaluate.py` `evidence_status` levels (`historical` < `toolchain-compatible` < …) gate what may be claimed | **Partial.** The evidence ladder exists; no existing surface mints "R4" — Stage C must bind R4 to a named evidence level in `evaluate.py`, and anything below that level stays R3 or lower. |
| R5 Foundation-relative reconstruction | Justified from the declared ALEPH primitive basis, external assumptions disclosed | Nothing in the existing schema carries a basis-relative justification record. `distinction_contract.py` statuses and DemandCheck's demand-relative checks are adjacent, not equivalent | **Genuinely new — as a record field, not a system.** Stage E/F work: an R5 claim requires (basis, remaining assumptions, checker receipt) attached to the existing declaration record. R3/R4 never imply R5. |

## Failure classes F01–F14

Existing failure surfaces: Rust `MathematicalOutcome::{Obstructed,
Refused, Unresolved, BudgetExhausted}` with `ObstructionWitness` /
`RefusalReason` / `UnresolvedReason` / `PartialReceipt`; Python
refusal records (`production.py` `"status": "refused"` + refusal class),
`conditions.py` / `generalize.py` `"unsupported"` statuses,
`obstruction.py` `ObstructionResult`.

| Code | Class | Existing surface | Verdict |
|---|---|---|---|
| F01 | Source parsing failure | `corpus.py` expression-parse errors; inventory scan failures | Covered |
| F02 | Elaboration failure | LLR `compiler_audit` / `canonical_check`; replay input failures in `reconstruction.py` | Covered |
| F03 | Missing environment/dependency | Rust `store.rs` dependency queries (resolved / stale / external-missing distinction, unit-tested) | Covered |
| F04 | Unsupported Lean expression | `conditions.py` `"unsupported"`, `generalize.py` `"unsupported-fragment"`, `corpus.py` `unsupported expression` | Covered |
| F05 | Missing Aleph classification | `inventory.rs` unassigned-canonical-module outcome | Covered (as an outcome; Stage C names it in the record) |
| F06 | Missing decomposition rule | `detect.py` no-candidate outcome | Partial — exists as absence, not as a typed code |
| F07 | Missing reconstruction rule | `reconstruction.py` no-construction outcome (`_candidate` empty) | Partial — same |
| F08 | Reconstruction mismatch | Replay/digest mismatch refusals (`production.py` digest-only and changed-shard refusals) | Covered |
| F09 | Missing mathematical assumption | DemandCheck demand failures (Lean); `evaluate.py` evidence incompleteness | Partial — demand-side covered, assumption-side named only |
| F10 | Candidate missing primitive | **No existing surface — deliberately.** See fence below | New, gated |
| F11 | Ambiguous/incomparable decomposition | `transport_ir.py` ambiguity handling; `ObstructionResult.by_class` multi-witness records | Partial |
| F12 | Resource exhaustion | Rust `BudgetExhausted(PartialReceipt)` | Covered |
| F13 | Unresolved equivalence | Rust `Unresolved(UnresolvedReason)` | Covered |
| F14 | Unaccounted host commitment | `evaluate.py` environment-manifest binding (`FULL_ENVIRONMENT_KIND` in `transport_ir.py`) | Partial — manifest exists; per-claim host-commitment accounting is Stage §14 work |

**Fence (binding):** F04, F06 and F07 do **not** establish F10. A parser
gap, a missing decomposition rule, or a missing reconstruction rule is
an implementation deficiency until the Stage I/J search (existing corpus
searched structurally, candidate equivalences tested, reconstruction
attempted with the existing vocabulary) has run and left a residue.
F10 may only be recorded with that search attached.

## Closure-ledger statuses

Charter statuses vs the existing claim-word set
(`distinction_contract.py` `STATUSES = {PROVED, FINITELY CHECKED,
MEASURED, CONJECTURED, REFUTED, OPEN}`, plus `evaluate.py` evidence
levels):

- Already present: PROVED, FINITELY CHECKED, CONJECTURED, REFUTED.
- Charter additions with no existing word: VERIFIED (bind to a named
  `evidence_status` level at/above toolchain-compatible with a checker
  receipt — never to caller-asserted records), ASSUMED, UNDERDETERMINED
  (≈ existing OPEN, but not identical: OPEN is a work state,
  UNDERDETERMINED is a conclusion about the demand; keep both, do not
  merge), IMPLEMENTATION BLOCKED / RECONSTRUCTION BLOCKED /
  RESOURCE BLOCKED (map to F-class + `BudgetExhausted` for RESOURCE;
  the two BLOCKED words are ledger states, not new claim words).
- The closure ledger itself is a Stage M artifact; this mapping fixes
  its vocabulary against the existing sets so Stage M does not invent a
  third status language.

## Residuals for Stage C onward

1. Add R-level and F-code fields to the existing declaration record
   (`ir.py`/`store.rs`) — one schema, extended; R2/R4/R5 and F06/F07/
   F09/F11/F14 partial rows above are the work list.
2. Full-tree rerun of the Python suite (524 tests) in a complete
   checkout, with the 37 failing/erroring tests from Stage A+B
   classified as sparse-environment artifacts vs genuine defects.
3. Full `fm/lean` lake build and `build_aleph_dag.py --check` /
   `check_import_boundary.py` runs at the Stage C pin.
4. Phase 2 FSet port remains a separate commission; LFIR records it as
   F04/F06-class residue, never F10.
5. Mathlib pin and ingestion are Stage H; denominators are defined in
   the Stage A+B inventory, §Coverage denominators.
