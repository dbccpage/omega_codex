# Five-Gate Scoring Record — `omega_woland::woland_swarm_operad` (corrected)

**AuthorityEffect:** `None`.
**Date:** 2027-01-02 (America/New_York).
**Rubric:** SCORING.md v2.0.0 (code scoring), five sovereign gates, weakest-link composite, unassessed discipline, conservative mutation accounting `R = K/(K+S+I+U)`.
**Governing corrective scope:** PR #2043 L4 RED review, as re-scoped by the AMBER §5 addendum and the superseding refined corrective prompt (REVIEWING.md v0.1.0 dual-reviewer calibration). Where the three scopes differed, the refined prompt governs.
**Artifact:** `src/omega_engine_v0_runtime/crates/omega_woland/src/woland_swarm_operad.rs` (living implementation after the corrective pass), with its suite `tests/woland_swarm_operad.rs`.
**Profile:** Exact (integer micro-USD accounting; SHA-256/JCS digests; finite protocol validation). No floating point anywhere in the module.
**Pinned at:** branch `arlo/oe-woland-composition-recovery`, corrective-pass commits (see the pass report for the final head).

## Capability level

**L3 (provisional).** The module is a bounded, non-trivial domain protocol validator — five-seat declared-blind handoff, seven-stage perimeter, specialization narrowing, bounded operand selection, two-signal immune screening, budget observation, evidence-bound composition receipts — with exact arithmetic and structured domain modelling. It is not L4: no runtime integration exists (recorded connection finding, obligations item 3) and its verification is a single-crate suite, not a production lifecycle. It is not L5 (no proof-carrying architecture). The review's own capability assessment (L3 provisional) is sustained.

## Execution status — read first

**UNASSESSED.** Under the refined verification protocol the only execution attempt is `cargo test --manifest-path src/omega_engine_v0_runtime/Cargo.toml -p omega_woland --test woland_swarm_operad` (plus `rustfmt --check` and manifest parse checks); its outcome is recorded in the pass report. The estate compilation chain is blocked by stale manifest paths outside this branch's commission (the `general_relativity → engine_holonomy` chain into the nonexistent repo-root `code/rust/math/` tree, recorded in obligations item 3), and no estate manifest repair is carried on this branch. Consequently **every campaign outcome is UNRUN**: the targeted controls in the suite are written, not executed; the exhaustive finite oracles (325 seat sequences / 16 admissible; 127 stage subsequences / 127 admissible) are specified by the review but not executed in this pass; the M01–M20 mutation campaign is not executed and **no mutation ledger exists on this branch** — any earlier draft reference to one is superseded by this record. Gate G4 is therefore `null`, and under the rubric's unassessed discipline the composite is `null` with the ceiling stated below.

## Gate assessments

| Gate | Grade | Evidence |
|---|---|---|
| G1 — Provenance, claim mapping & authority | **C** | Atlas origin cited in the module header with the classification references (crates-rs-inventory R03, obligations item 3); the header now states plainly that the corrective fixes are intentional hardening deviations from the Atlas source. `AuthorityEffect: None` explicit and enforced (checked at the immune adapter, receipt issuance, and receipt verification; `authorized_by` must remain `None`). Advertised claims were corrected where they exceeded the implementation: declared (not witnessed) blindness, four-state budget observation record, integrity-vs-composition receipt separation. Not B: no runtime consumer exists yet (recorded connection step), and no bidirectional requirement↔symbol map beyond the reviews' finding IDs is maintained. |
| G2 — Semantic correctness & numeric discipline | **C** | Static evidence: the established defects are repaired in the living implementation — effective specialization (P0-001), budget invariant on all admission paths (P0-002), evidence-bound composition receipt with no public issuance (P0-003), digest contract on all admission paths (P0-004), prefix/terminal separation, immune-artifact binding, issuer/verifier agreement — each with a targeted control written in the suite (UNRUN, see above). Exact integer micro-USD throughout; no floats. Not B: correctness rests on inspection plus unexecuted tests; operand-selection bounds are inherited from `omega_symbol_game_runtime::operand` and were not independently re-derived; the immune port's two-signal semantics are consumed, not re-verified. |
| G3 — Failure behavior & safety | **C** | Fail-closed typed refusals (`WolandSwarmError` with stable codes) on every validator; invalid states are unrepresentable or refused at admission (private fields + validated constructors + validated deserialization, RULE_RS_003); no `unsafe` in the module. Not B: panic-freedom is inspected, not proven; no fuzz campaign was run. |
| G4 — Verification adequacy & mutation accounting | **null** | UNASSESSED: the suite could not be executed under the refined protocol (estate compilation blocker, above). The T-case outcomes, the exhaustive-oracle comparison, and the M01–M20 mutation accounting are all UNRUN; `R` is undefined (no executed campaign), and an empty campaign is not a successful campaign. |
| G5 — Structure & operational cost | **D** | The corrected module is a single large file (~1,900 lines) with long validator functions; the top-level composition function and receipt validation exceed comfortable cognitive-complexity bands, and no complexity metrics were tool-measured in this pass. Resource behaviour is linear in the input slices (plus BTreeSet membership), no unbounded recursion; operand bounds are capped by the selector (≤3 operands, ≤1200 tokens). Not E: no exponential behaviour on standard inputs. Not C: metric ceilings were not measured, so a C claim would be unevidenced. |

## Composite

- **Ceiling:** L3 with engineering ceiling **D** on the assessed gates (G5 = D is the weakest assessed gate), and the pre-repair established grade ceiling was **E** (the RED review's certification posture: withheld).
- **Composite:** `null` — G4 is unassessed, so under SCORING.md v2.0.0 the composite is null with the ceiling stated: **at most L3D, and only once G4 is executed and passes**; if execution, when a separate commission unblocks the estate build, shows failures on the repaired invariants, the affected gates fall back toward the E ceiling.
- **Score token:** none issued. An honest `null` (ceiling L3D) is recorded instead of an inflated token.

## What this record does not claim

- No test, oracle, or mutation result: everything executable is UNRUN in this pass.
- No runtime integration: the composition remains unwired into both execution paths (obligations item 3, connection finding unchanged).
- No witnessed blindness: the module establishes declared blindness only; the evidence a future witnessed-blindness intergate would need is specified as obligations item 9 (digest-bound Discriminate input manifest + exclusion protocol) — documentation only, nothing manufactured.
- No reservation lifecycle enforcement by `BudgetLedgerState`: it is an observation record; lifecycle uniqueness belongs to the existing accountant layer.
- No assessment of the Atlas historical source (byte-untouched) or of any other crate.
