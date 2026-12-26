# Terry-Tao 10-Claim Attack & Codex v002 Audit Addendum

**AuthorityEffect:** None.
**Status:** Review and stress-test artifact only. No implementation outside `omega_engine/moscow/pmo/plans/` has been executed.
**Pinned Revision (`HEAD`):** `0f9863741a3d2344439e8faa27432c5f9d47b900` (Codex initial `v002` reviewed `8605fed24ffc9d41a37953c580b0317db2ebd7ef`; subsequent merges `#1680`–`#1682`).
**Companion Files:** [Plan v001](moscow_govt_sap_cogops_plan.md) · [Plan v002 (corrected)](moscow_govt_sap_cogops_plan_v002.md) · [Adversarial review prompt](moscow_govt_sap_cogops_adversarial_review_prompt.md)

---

## 1. Your Goal in My Own Words

You accepted the defaults on `v001`, held execution, and asked Codex to act as an adversarial outside reviewer ([v002](moscow_govt_sap_cogops_plan_v002.md)). Now you want two things done thoroughly before a single repo implementation slice runs:

1. **Audit and repair Codex's own `v002` review** — catch and fix any factual, path, test, or precision errors Codex introduced while preserving every valid finding Codex raised against `v001`.
2. **Isolate the 10 load-bearing claims or goals in this plan that you would defend to Terence Tao at UCLA** — arguing that these 10 are the core worth building — and then **attack each one ruthlessly** on mathematical, logical, cryptographic, complexity, proof-status, and live-code grounds, stating the exact bar each must clear to count as ready for serious implementation.

Before starting that exercise, you also asked for **3–5 goals or claims I would change if allowed to do so**, and why.

---

## 2. Five Goals or Claims I Would Change (If Allowed) — and Why

1. **Make "Slice 0: Repair Broken Test Entry Points" mandatory before any prose or governance slice.**
   - *Why:* Live execution at `0f9863741a` showed **all 7 Python stop-gate tests** in `v002` §5 fail collection (6 with `ModuleNotFoundError` for pre-rename `omega_engine_governance` / `omega_engine_epistemic_immune_system`; 1 — `test_contract_corpus_divergence.py` — with `ImportError: cannot import name 'anomalon_councils'` at [`omega_engine_government/__init__.py#L13`](../../../../omega_engine_government/__init__.py#L13)), `test_corpus_location.py` fails both assertions, and `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_epistemic_immune_system ...` fails workspace validation because [`code/rust/Cargo.toml#L77-L82`](../../../../code/rust/Cargo.toml#L77-L82) lists `code_manipulation` in `default-members` without listing it in `members`. Any plan that starts with README edits while the verification harness cannot even collect tests is rearranging signage in front of an unrunnable suite.

2. **Replace `v002` §5's trivial 2-element / 3-node toy controls with repository-backed mathematical witnesses.**
   - *Why:* A mathematician like Tao will dismiss a hand-authored 3-node contradiction fixture as sanity-check unit testing, not evidence for a governance or verification architecture. Keep tiny finite controls as smoke tests, but bind the actual claims to (a) real dependency/contract graphs from this repo, (b) exact-rational dual/Farkas infeasibility certificates where positive-extension failure is claimed, and (c) explicit denominator/bit-length bounds on `BigRational` arithmetic in [`clonal_selection.rs`](../../../../code/rust/protocol/epistemic_immune_system/clonal_selection.rs#L132-L207).

3. **Move SAP / Moscow satirical lore directories completely out of `fm/lean/`.**
   - *Why:* `fm/lean/OmegaEngine/Moscow/Govt/SpecialAccessPrograms/Matroshka/README.md` sits inside the formal mathematics root (`fm/lean/`) while containing prose claiming real-world destruction of international shell companies. Keeping any satirical or fictional "Special Access Program" namespace inside `fm/lean/` invites reviewers to conflate formal Lean 4 theorems with role-play prose. Put verified math in `fm/lean/`; put narrative/mnemonic notes in a separately fenced non-math docs folder (or delete unreferenced empty dirs).

4. **Replace open-ended deferral of the 9,840-file `_law/` (8,451) + `contracts/` (1,389) sprawl with an automated consumer-reachability census.**
   - *Why:* `v002` rightly refused blind deletion, yet deferring `_law/` indefinitely leaves the core ambiguity unresolved (`test_contract_corpus_divergence.py` notes 94 drifted shared basenames out of 143). Run a read-only import/path reachability pass classifying every file into `active_runtime`, `test_only`, or `unreachable_archive`, then freeze or retire only the proven-unreachable tranche under a separate PR.

5. **Replace permanent `unresolved` status on the 8 divergent COGOPS JSONL pairs with a deterministic reconciliation protocol (and allow removing the 0-byte `.gitkeep`).**
   - *Why:* Marking divergent basis corpora `unresolved` with no exit rule creates permanent dead inventory. Define a stable-key merge/conflict rule that computes row-level symmetric diffs, excludes `quarantine_offense_shaped/` bytes unconditionally from default loaders, and records each kept/rejected row with its SHA-256 and source provenance. Separately, a 0-byte [`.gitkeep`](../../cogops/documentation/.gitkeep) inside a 35-file directory is dead metadata, not historical evidence — keeping it "under the preservation rule" blurs placeholder hygiene with evidence custody.

---

## 3. Audit of Codex's `v002` Review — Errors Fixed & Valid Catches Retained

### A. Confirmed Errors & Omissions in Codex `v002` (Now Fixed in [v002](moscow_govt_sap_cogops_plan_v002.md))

| # | `v002` Section | What Codex Wrote / Missed | Verified Reality at `HEAD` `0f9863741a` |
| :--- | :--- | :--- | :--- |
| 1 | `R07`, `§4.3` | Claimed missing `036_a_checked_media_protocol_with_zero_articles/paper.md` exists inside `003_`. | **False conflation.** [`036_bell_positive_extensions_and_projection_residuals.md`](../../../../atlas/ANA-006-COGOPS/003_bell_positive_extensions_and_projection_residuals/036_bell_positive_extensions_and_projection_residuals.md#L1-L20) is **Paper 003** (*Bell's Theorem as a Positive-Extension Obstruction*, retaining an older `036_` filename prefix). `036_a_checked_media_protocol_with_zero_articles/paper.md` is **absent** at `HEAD` alongside `011_`–`035_`. |
| 2 | `§4.1`, `§5` | Claimed the three Blackrod skill hosts have "different depths" requiring external GitHub URLs for byte-identical links. | **False.** `.agents/skills/blackrod/SKILL.md`, `.codex/skills/blackrod/SKILL.md`, and `omega_engine_operads/skills/blackrod/SKILL.md` are **all depth 3** (`references/*.md` are all **depth 4**). Identical relative links resolve from all three hosts. Codex also missed live **LF vs CRLF drift**: `.agents/.../SKILL.md` is LF (8,622 B, sha256 `9fc0a5ff1fa9`) while `.codex/` and `omega_engine_operads/` are CRLF (8,759 B, sha256 `d437a4109bd9`). |
| 3 | `R04`, `R07`, `§5` | Listed 7 Python stop-gate commands as runnable "when the repository's Python runtime and imports are available." | **Incomplete / misleading at `HEAD`.** Executed directly with `py -3.12`: 6 fail collection with `ModuleNotFoundError` (`omega_engine_governance` or `omega_engine_epistemic_immune_system`); `test_contract_corpus_divergence.py` fails collection with `ImportError: cannot import name 'anomalon_councils'` at [`omega_engine_government/__init__.py#L13`](../../../../omega_engine_government/__init__.py#L13); `test_corpus_location.py` fails both assertions. Also [`test_council_notice_port.py#L42`](../../../../omega_engine_woland/tests/spine/test_council_notice_port.py#L42) and [`council_canon.rs#L10`](../../../../src/omega_engine/tests/omega_contracts/council_canon.rs#L10) still reference `omega_engine_governance/anomalon_councils/documentation/councils.yaml`. |
| 4 | `R08`, `§4.4`, `§5` | Said "Record the target name from the active manifest" for Rust EIS and missed a stale path in `oeeis_residual_obligations.md`. | **Verified exact targets** in [`code/rust/protocol/epistemic_immune_system/Cargo.toml`](../../../../code/rust/protocol/epistemic_immune_system/Cargo.toml): `clonal_selection::tests::test_stimulate_exact_rational_addition` (`--lib`), `--test regulation_exact_boundaries`, `--test authenticated_custody`. Also [`oeeis_residual_obligations.md#L42`](../../../../omega_engine_eis/documentation/oeeis_residual_obligations.md#L42) cites deleted path `omega_engine/crates_rs/omega_epistemic_immune_system/src/clonal_selection.rs`. Furthermore, `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_epistemic_immune_system ...` currently **fails workspace validation** because [`code/rust/Cargo.toml#L77-L82`](../../../../code/rust/Cargo.toml#L77-L82) lists `code_manipulation` in `default-members` without declaring it in `members`. |
| 5 | Header, `R05` | Said `omega_engine_government/.codex/` has no tracked files without noting commit history. | `v001` referenced `omega_engine_government/.codex/` at pre-`#1679` commit `1e7195f138`; `#1679` relocated `.codex/` to `omega_engine/moscow/govt/anomalon_councils/.codex/`. `v002` header now tracks both `8605fed24f` (Codex base) and `0f9863741a` (`HEAD`). |
| 6 | `R03`, `§4.3` | Under-cited `UAWD-SPK` and Paper 003's `CF/N_min` theorem; treated 0-byte `.gitkeep` like frozen evidence. | Tightened `R03` to cite `UAWD-SPK` (3 pairwise non-isomorphic `M0Model`s) and Paper 003's smoothed-Gram `CF/N_min` unboundedness theorem; separated 0-byte [`.gitkeep`](../../cogops/documentation/.gitkeep) from frozen evidence (`mutation_bridge/`, `quarantine_offense_shaped/`, `.canonical_historical_documents/`). |

### B. Valid Findings Codex Caught Against `v001` (Retained Unchanged)

- `v001` miscounted 17 machine-consumed files as 16.
- `v001` repeated stale debt claiming `DetectorRule.affinity_score` uses floats — current Python uses `Fraction` ([`value_objects.py#L313`](../../../../omega_engine_eis/domain/value_objects.py#L313)) and Rust uses `BigRational` ([`clonal_selection.rs#L140-L152`](../../../../code/rust/protocol/epistemic_immune_system/clonal_selection.rs#L140-L152)).
- `v001` kept `aletheia` under `logos/` while [`councils.yaml#L2423-L2434`](../../govt/anomalon_councils/documentation/councils.yaml#L2423-L2434) records `parent: nous`.
- `v001` described `curious/` as a tracked 2×4 tree with 8 subdirs — Git tracks only `curious/logos/thanatos/README.md`.
- `v001` missed that [`Matroshka/README.md`](../../../../fm/lean/OmegaEngine/Moscow/Govt/SpecialAccessPrograms/Matroshka/README.md#L1-L5) makes an operational real-world claim ("destroying international shell companies") that must be stripped.
- `v001` missed broken `011_`–`036_` top-level links in [`atlas/ANA-006-COGOPS/README.md`](../../../../atlas/ANA-006-COGOPS/README.md#L3-L19).

---

## 4. The 10 Most Important Claims & Goals — Defended to Terry Tao & Ruthlessly Attacked

> **Grading posture:** Every item states (a) the exact claim/goal and `v002` anchor, (b) the honest pitch to Terry Tao, (c) the sharpest attack Tao (or a formal-methods/security referee) would make, and (d) the concrete bar required before calling the claim ready for world-class implementation.

### Claim 1 — Report-Fiber Obstruction Core (`O π q a b ⇒ ¬ Factors π q`)

- **`v002` anchor:** §1, `R03`, `§5` (Finite research controls). Source: [`ANA-000-ONE-ALEPH/paper.md`](../../../../atlas/ANA-000-ONE-ALEPH/paper.md#L24-L115).
- **Pitch to Terry Tao:** The single reusable mathematical kernel across `ANA-000` and `ANA-006`: on declared `Terms`, `O π q a b := π(a) = π(b) ∧ q(a) ≠ q(b)` blocks every total decoder `d` with `q = d ∘ π` (`O_blocks_factors`, axiom-free in Lean 4.35.0), and fiber constancy gives the converse only with explicit surjectivity or nonempty-codomain-plus-choice (`empty_source_fiber_constant_not_factors`).
- **Tao-Level Attack:**
  1. *Elementary tautology risk:* As a pure set-theoretic statement, `π(a) = π(b) ∧ q(a) ≠ q(b) ⇒ ¬∃d, d ∘ π = q` is a two-line contradiction from `congrArg d`. Calling it a "foundational theorem" inflates a crisp sanity lemma unless the non-trivial work is in **characterizing obstructions in structured categories** (normed/polytope/computational/resource-bounded decoders).
  2. *Missing instantiation map:* Neither `v001` nor `v002` constructs an actual `(X, π, q)` instance on Moscow government or COGOPS data. A lemma without an explicit bridge map has zero engineering force.
  3. *Deterministic total decoders only:* Real systems use randomized, approximate, or partial decoders with abstention (`Option`/`Result`). `O` blocks exact total functions, not probabilistic classifiers with bounded error.
- **Readiness Bar:** Keep `O` honestly labelled as the *elementary fiber-obstruction lemma*; implement one non-trivial repository instance (with real `(X, π, q)`, finite enumeration, and quantitative error/abstention extension) backed by a verified Lean receipt.

---

### Claim 2 — Four-Way Governance & Repair Separation (`AB32`, `AB33`, `AB34`, `AB36`)

- **`v002` anchor:** `R01`, `§5`. Source: [`paper_claim_ledger.md#L776-L793`](../../../../atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md#L776-L793).
- **Pitch to Terry Tao:** Four distinct concepts routinely conflated in AI governance and software CI are formally separated in Lean 4.35.0 (axiom-free / `[propext]`): refusal ≠ negation (`AB32`), warrant ≠ authority (`AB33`), removing an obstruction ≠ changing the demand (`AB34`), and the 5-way hierarchy sufficient / locally irreducible / inclusion-minimal / cardinality-minimum / least repair (`AB36`).
- **Tao-Level Attack:**
  1. *Finite Boolean-profile witnesses:* The Lean countermodels live on small finite Boolean-profile classes. They refute *unconditional* implications ("warrant does not entail authority in general"), which is legitimate — **not** that a particular concrete system lacks a bridge under extra institutional premises.
  2. *No operational type enforcement yet:* In Python/Rust governance code, `AB32`–`AB36` are prose names referenced in plans, not enforced by a single unified type system across `omega_engine_government/` and `omega_engine_eis/` (e.g., `blackrod_active_interceptor.py` checks 3 local predicates without importing any `AB33` authority token).
- **Readiness Bar:** Build one end-to-end Rust/Python contract test demonstrating that a valid *finding/warrant* type is rejected by the *execution/ratification* signature without a distinct *authority* capability token, and map `AB34` explicitly to diff checks that forbid silently weakening a failing test/demand to clear an error.

---

### Claim 3 — Local-to-Global Obstruction & Positive-Extension Failure (Paper 003 Bell Polytope)

- **`v002` anchor:** `R03` (Paper 003), `§3` (`patriarchs_ponds`), `§5`. Source: [`036_bell_positive_extensions_and_projection_residuals.md`](../../../../atlas/ANA-006-COGOPS/003_bell_positive_extensions_and_projection_residuals/036_bell_positive_extensions_and_projection_residuals.md#L1-L45), [`docs/formalization.md`](../../../../atlas/ANA-006-COGOPS/003_bell_positive_extensions_and_projection_residuals/docs/formalization.md#L38-L42).
- **Pitch to Terry Tao:** The single deepest quantitative mathematics in `ANA-006-COGOPS`: separating four distinct questions (product state vs. overlap compatibility vs. positive global extension vs. nonzero cohomology), certifying `CF > 2 N_min` (3×3), `CF > 4 N_min` (5×5 rational), and unbounded `CF / N_min` across complete finite quantum Bell scenarios via a smoothed Gram construction with finite Clifford realization (656 named Lean theorems).
- **Tao-Level Attack:**
  1. *Category error when ported to councils:* A Bell polytope violation requires marginal compatibility over *mutually exclusive measurement contexts* with setting-independent hidden weights. A council workflow where three rows pass independently and fail a joint constraint is ordinary SAT/CSP unsatisfiability or inconsistent database joins — invoking "Bell" or `I(s) > 0` adds zero explanatory power unless you exhibit a genuine marginal-probability polytope and negative-mass LP dual.
  2. *`v002` §5 downgrades the theorem to a 3-node toy:* Testing a 3-node contradictory join checks nothing about Paper 003's LP duality, exact rational `Q(sqrt(3))` / rational 5×5 certificates, or Clifford realization.
  3. *Missing exact-certificate boundary:* `docs/formalization.md` explicitly notes which analytic steps remain outside Lean (and the Python simplex is not Lean-verified). Any summary must preserve that split.
- **Readiness Bar:** Keep Paper 003 strictly in quantum/marginal-extension scope; for repository governance/dependency auditing, use an honest CSP/graph/LP infeasibility checker with an explicit exact-rational Farkas dual certificate — never borrow Bell or `I(s) > 0` metaphors without the matching polytope hypotheses.

---

### Claim 4 — Self-Certification Impossibility & External-Pin Custody

- **`v002` anchor:** `R03` (Paper 001), `R08`, `§4.4`, `§5`. Sources: [`contextual_prediction_monograph.md#L288-L307`](../../../../atlas/ANA-006-COGOPS/001_contextual_prediction_and_self_certification/contextual_prediction_monograph.md#L288-L307), [`authenticated_custody.md#L104-L117`](../../../../omega_engine_eis/documentation/authenticated_custody.md#L104-L117).
- **Pitch to Terry Tao:** Internal hash-chain verification cannot detect suffix truncation (`ResultIII.prefix_verifies`), and an arbitrary digest function breaks even external pins (`Bridge.pinned_tip_can_collide`). Real custody therefore pairs Ed25519 signature verification (`omega_epistemic_immune_system`) with an externally retained expected tip and length.
- **Tao-Level Attack:**
  1. *Cryptographic gap between toy countermodel and security claim:* `Bridge.pinned_tip_can_collide` uses a constant digest to refute an unconditional theorem, and Python/Rust assume SHA-256/BLAKE3 collision resistance plus Ed25519 unforgeability without formalizing them. That is fine — just state the cryptographic hardness assumption explicitly alongside the key-compromise model.
  2. *Crash-consistency & split-brain:* As `authenticated_custody.md` honestly notes, there is no atomic cross-store commit between SQLite append and external-pin persistence, only single-writer custody, and no rollback-resistant hardware key store. Calling it "tamper-proof" would fail audit immediately.
  3. *Broken test harness:* At `0f9863741a`, [`test_authenticated_admission.py`](../../../../omega_engine_eis/tests/integration/test_authenticated_admission.py) **fails collection** (`ModuleNotFoundError: omega_engine_epistemic_immune_system`), and Cargo workspace validation fails on `default-members = [..., "code_manipulation"]`.
- **Readiness Bar:** Fix Slice 0 imports + `code/rust/Cargo.toml`, run `test_authenticated_admission.py` and `--test authenticated_custody`, add an explicit crash-recovery reconciliation test (simulating crash between SQLite commit and pin write), and keep every trust assumption (key enrollment, independent pin store, single writer, collision resistance) printed next to the verdict.

---

### Claim 5 — Bounded Pre-Ratification Predicates vs. Scoped Queued-Halt Warrants

- **`v002` anchor:** `R01`, `§3` (Blackrod), `§4.1`, `§5`. Sources: [`blackrod_active_interceptor.py`](../../../../omega_engine_government/domain/council_deliberation/services/blackrod_active_interceptor.py), [`oegov004_blackrod_predicate_evidence.md`](../../../../omega_engine_government/documentation/oegov004_blackrod_predicate_evidence.md), [`oegov004_queued_halt_warrants.md`](../../../../omega_engine_government/documentation/oegov004_queued_halt_warrants.md).
- **Pitch to Terry Tao:** The repo already replaced inflated "10 Prime Rules / JSOC strike" prose with honest code reporting: the pre-ratification interceptor evaluates **exactly 3 local predicates** (quorum, literal forbidden-term screen, prior veto absence) and marks all 10 canonical Prime Rules `NOT_CHECKED`; separately, `QueuedHaltWorkflow` commits an immutable intent record before dispatch and resolves status only via fresh readback from an independent OEOS store connection.
- **Tao-Level Attack:**
  1. *Symmetric HMAC ≠ non-repudiable delegation:* `QueuedHaltWorkflow` uses host-configured HMAC keys. Any compromised host process holding the verifying key can forge a mandate — there is no asymmetric separation between human signer and verifying daemon, and revocation ordering is single-process only.
  2. *Literal-regex screen is brittle syntax:* The forbidden-term screen (`blackrod-forbidden-terms-v1`) flags literal words even when quoted or negated, and misses every paraphrase or synonym. It is a lexical linter, not an epistemic or claim-hygiene check.
  3. *Test suites uncollectable at `HEAD`:* `test_blackrod_audit_evidence.py`, `test_blackrod_queued_halt.py`, and `test_blackrod_queued_halt_api.py` all fail collection with `ModuleNotFoundError: omega_engine_governance`.
  4. *Stale `BLACKROD` prose still contradicts the code:* The three Blackrod skill hosts still talk about "Four-Lock Thanatos Protocol" and "JSOC Delta Force Sandbox Security" and suffer LF/CRLF drift.
- **Readiness Bar:** Repair Slice 0 imports and run all 3 Blackrod integration tests; document asymmetric signing (or explicit trusted-host single-process threat model) and cross-process revocation limitations; rewrite the 3 Blackrod `SKILL.md` mirrors to describe only the 3-predicate interceptor + queued-halt workflow (with normalized line endings).

---

### Claim 6 — Exact Rational Arithmetic Parity (`Fraction` ↔ `BigRational`) Across Python & Rust EIS

- **`v002` anchor:** `R08`, `§4.4`, `§5`. Sources: [`value_objects.py#L298-L350`](../../../../omega_engine_eis/domain/value_objects.py#L298-L350), [`clonal_selection.rs#L132-L207`](../../../../code/rust/protocol/epistemic_immune_system/clonal_selection.rs#L132-L207), [`regulation_exact_boundaries.rs`](../../../../code/rust/protocol/epistemic_immune_system/tests/regulation_exact_boundaries.rs).
- **Pitch to Terry Tao:** Eliminating IEEE-754 float drift, `NaN`, `bool`-as-`int` coercion, and string/negative smuggling by enforcing exact non-negative rationals (`Fraction` in Python, `BigRational` in Rust) on `DetectorRule.affinity_score` and `TregSupervisor` false-discovery proportion comparisons (`TP/(TP+FP)` exact at `2^53` scale).
- **Tao-Level Attack:**
  1. **Unbounded `BigRational` DoS / bit-length explosion (concrete bug candidate):** Look at [`clonal_selection.rs#L195-L207`](../../../../code/rust/protocol/epistemic_immune_system/clonal_selection.rs#L195-L207). `stimulate()` performs `current_rat + boost_rat` with arbitrary-precision `BigRational` and **no numerator/denominator bit-length cap, no wire-size limit, and no step cap** — repeated additions of coprime denominators `1/p_1 + 1/p_2 + ... + 1/p_k` grow denominator size as `∏ p_i` (exponential bit blow-up in a serialized JSON string, causing memory/CPU exhaustion!).
  2. *Dead/ignored field:* `DetectorRule`'s own docstring admits `affinity_score` is *"a caller-maintained tally; no code in this package selects rules by it."* Exactifying an unused tally protects wire hygiene, not decision accuracy.
  3. *Stale signature artifact:* `stimulate(&self, boost: &Value, _exact: bool)` retains an unused `_exact` parameter, inviting callers to believe `_exact=false` permits approximate math.
  4. *Stale debt doc & broken tests:* `oeeis_residual_obligations.md#L42` cites deleted `omega_engine/crates_rs/...`; Python test fails collection (`ModuleNotFoundError`); Cargo workspace fails on `default-members = [..., "code_manipulation"]`.
- **Readiness Bar:** Enforce an explicit max bit-length (or bounded dyadic/fixed-scale denominator) with typed refusal in both Python and Rust, drop the misleading `_exact` flag in a versioned wire update, verify both `test_detector_rule_exact_fields.py` and the exact Cargo targets pass, and update `oeeis_residual_obligations.md`.

---

### Claim 7 — Carrier-Relative / Task-Relative Recovery & `Lift`/`Forget` Underdetermination

- **`v002` anchor:** `R03` (`ANA-000`, Paper 000, Paper 004). Sources: [`ANA-000-ONE-ALEPH/paper.md`](../../../../atlas/ANA-000-ONE-ALEPH/paper.md), [`carrier_relative_first_contact_claim_ledger.md`](../../../../atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/carrier_relative_first_contact_claim_ledger.md).
- **Pitch to Terry Tao:** A round-trip law `F ∘ L = id` does not determine the pair `(L, F)` (`UAWD-003`, `UAWD-SPK`). Communication and recovery are task- and carrier-relative: the joint report is the *least* common refinement (`FirstContactVerdict.joint_least_iff`), bijective relabeling is gauge (`relabel_factors`), and `CarrierBridge` explicitly distinguishes interpretation transport from acceptance-preserving lawful transport.
- **Tao-Level Attack:**
  1. *Vacuity of unconstrained admissible carriers:* In `WTFATA.no_carrier_independent_interpretation`, allowing *all* functions `Unit → Bool` makes the impossibility claim trivial (as the claim ledger's own C2 candidly admits). The mathematically serious question — **what happens when admissible carriers are constrained by a shared symmetry group, physics, or resource class?** — remains open.
  2. *Missing Lean build hygiene:* `CarrierBridge.lean` does not build from its own folder (requires assembled closure with `fm/lean/Aleph/0.2.3.0.0.ObserverBridge.lean`); syntax notes are not exact-tree Lake receipts.
  3. *Overstated bridge to SAP/COGOPS:* Neither `moskva_petushki` nor `rome` provides a formal admissible-carrier class or a morphism violating `joint_least_iff`.
- **Readiness Bar:** Narrow every citation to the exact admissible-carrier class; fix `CarrierBridge` packaging or pin an exact-tree Lake receipt; only apply `Lift`/`Forget` language to concrete serializer/parser or schema-refinement interfaces where `L`, `F`, and the task `q` are implemented in code.

---

### Claim 8 — Fail-Closed Provenance Inventory & Corpus-to-Custody Quarantine Firewall

- **`v002` anchor:** `R07`, `§4.3`, `§4.4`, `§5`. Sources: [`corpus_paths.py`](../../../../omega_engine_cognitive_operations/infrastructure/corpus_paths.py), [`test_corpus_location.py`](../../../../omega_engine_cognitive_operations/tests/unit/test_corpus_location.py), `omega_engine/moscow/cogops/documentation/`.
- **Pitch to Terry Tao:** Refusing to silently merge 8 divergent JSONL pairs or route `quarantine_offense_shaped/` and legacy dossiers into `omega_engine_eis` prevents data-poisoning across the corpus-to-custody boundary.
- **Tao-Level Attack:**
  1. *Permanent limbo is not a design:* Saying "leave 8 divergent files unresolved" with no stable-key merge spec or exit criterion ensures stale duplicated data persists indefinitely.
  2. *Path-based exclusion is weak security:* Excluding `quarantine_offense_shaped/` solely by directory path fails if a file is copied or symlinked elsewhere. Enforce content-digest denylisting or strict schema/provenance allowlisting with Ed25519/manifest signing.
  3. *Broken test & loader:* `corpus_paths.py` points to a nonexistent directory, and `test_corpus_location.py` fails **both** assertions on `HEAD`.
  4. *Missing denominator / source-independence accounting:* Even an inventory that records SHA-256 digests cannot detect 10 copies of the same correlated upstream scrape counted as 10 independent sources.
- **Readiness Bar:** Define a deterministic schema + stable-key reconciliation script emitting explicit conflict rows, enforce **default-deny allowlisting** (not just path exclusion) before any loader reads corpus data, replace the missing root `pyproject.toml` sentinel with a real tracked marker, and track upstream source lineage IDs separately from file hashes.

---

### Claim 9 — Single-Owner Roster, Frozen Jurisdiction (`oegov-council-jurisdiction-v1`), & Killing Stub Proliferation

- **`v002` anchor:** `R04`, `R05`, `§3`, `§4.2`. Sources: [`councils.yaml`](../../govt/anomalon_councils/documentation/councils.yaml), [`oegov003_frozen_jurisdiction.md`](../../../../omega_engine_government/documentation/oegov003_frozen_jurisdiction.md), [`test_contract_corpus_divergence.py`](../../../../omega_engine_government/tests/test_contract_corpus_divergence.py).
- **Pitch to Terry Tao:** Killing 192+ empty mirrored council stubs across `omega_engine/`, `src/omega_engine_v0/`, and `fm/lean/` in favor of **one** roster (`councils.yaml`) and immutable runtime scope snapshots (`oegov-council-jurisdiction-v1`, rejecting scope substitution, duplicate JSON keys, and cycles in parent edges).
- **Tao-Level Attack:**
  1. *Host-assigned scope IDs do not bind semantic content:* As `oegov003_frozen_jurisdiction.md` honestly discloses, the server checks whether the *declared* `scope_id` is in `can_decide`, not whether the motion *text* belongs to that scope. A mislabelled motion passes jurisdiction gating intact.
  2. *Duplicate ownership still lives right under the plan's nose:* `test_contract_corpus_divergence.py` documents 94 drifted contract files out of 143 shared basenames between `omega_engine_governance/contracts/` and the Rust crate; `_law/` holds 8,451 files; `test_council_notice_port.py#L42` and `council_canon.rs#L10` still hardcode the dead `omega_engine_governance/anomalon_councils/documentation/councils.yaml` path.
  3. *Bounds vs. semantics:* Capping snapshots at 128 councils / 1,024 routes is clean engineering, but there is no live check proving `councils.yaml` (79 records) round-trips losslessly into `oegov-council-jurisdiction-v1` with Aletheia's `parent: nous` preserved.
- **Readiness Bar:** Add a single automated crosswalk test verifying `councils.yaml → oegov-council-jurisdiction-v1` (preserving IDs, parents, and Aletheia), fix the stale `omega_engine_governance/.../councils.yaml` references, and run the consumer-reachability census over `_law/` + `contracts/` to drive down the 94 drifted basenames.

---

### Claim 10 — Reflexive Epistemic & Claim-Hygiene Enforcement (Paper 005's Six Permissions Applied to This Repo)

- **`v002` anchor:** `R02`, `R03` (Paper 005), `R06`, `§4.2`, `§5`. Sources: [`what_a_claim_about_intelligence_has_to_carry_monograph.md#L232-L241`](../../../../atlas/ANA-006-COGOPS/005_what_a_claim_about_intelligence_has_to_carry/what_a_claim_about_intelligence_has_to_carry_monograph.md#L232-L241), [`anomalon_the full story.md`](<../../govt/anomalon_councils/.codex/anomalon_the full story.md>), [`Matroshka/README.md`](../../../../fm/lean/OmegaEngine/Moscow/Govt/SpecialAccessPrograms/Matroshka/README.md#L1-L5).
- **Pitch to Terry Tao:** Applying Paper 005's six recurring permissions (*total ranking*, *optional law as the only law*, *opacity license*, *two-door trap*, *street as evidence*, *institution that cannot bind*) reflexively to our own docs eliminates fake classification tiers, ungrounded operational claims, and obsolete AutoP/AutoPDB/FSP hype before external mathematicians read the repo.
- **Tao-Level Attack:**
  1. **Six permissions is a heuristic checklist, not a theorem or executable gate:** As Paper 005's ledger admits, it is a review rubric (and §§7–9 are missing from the repo). Calling it an "enforcement mechanism" violates `AGENTS.md`'s own code-first law ("markdown carries `AuthorityEffect: None`").
  2. **It cuts `v002` itself:** `v002` left `classification.yaml` and `Matroshka`'s directory *inside* `fm/lean/` untouched as "out of scope," turning prose containment into an *opacity license* that still confuses outside readers browsing the Lean tree.
  3. **No machine-checkable boundary against regression:** Without a narrow CI check rejecting invented operational-power claims or dead relative links in `README.md` / `.codex/` / `SKILL.md`, the next LLM pass will re-inject spy-thriller slop immediately.
- **Readiness Bar:** Move non-math SAP/narrative lore out of `fm/lean/` completely; add a narrow, tested CI check for (a) relative-link existence & case sensitivity, (b) line-ending-normalized Blackrod host parity, and (c) explicit separation between `PROVED`, `FINITELY CHECKED`, `PROPOSED`, and `LORE` tags in top-level `README.md`s — keeping Paper 005's rubric honestly scoped as human/review editorial discipline, never as a formal proof.

---

## 5. Summary of Live Verification Executed at `0f9863741a`

| Check | Exact Result |
| :--- | :--- |
| Active `cargo`/`rustc`/`lake`/`lean` processes | None running |
| Blackrod skill host depths & line endings | All 3 `SKILL.md` depth 3 (LF in `.agents/`, CRLF in `.codex/` & `omega_engine_operads/`); text diff is empty |
| `omega_engine_eis/tests/unit/test_detector_rule_exact_fields.py` | Exit 1 — `ModuleNotFoundError: No module named 'omega_engine_epistemic_immune_system'` |
| `omega_engine_eis/tests/integration/test_authenticated_admission.py` | Exit 1 — `ModuleNotFoundError: No module named 'omega_engine_epistemic_immune_system'` |
| `omega_engine_government/tests/integration/test_blackrod_audit_evidence.py` | Exit 1 — `ModuleNotFoundError: No module named 'omega_engine_governance'` |
| `omega_engine_government/tests/integration/test_blackrod_queued_halt.py` | Exit 1 — `ModuleNotFoundError: No module named 'omega_engine_governance'` |
| `omega_engine_government/tests/integration/test_blackrod_queued_halt_api.py` | Exit 1 — `ModuleNotFoundError: No module named 'omega_engine_governance'` |
| `omega_engine_woland/tests/spine/test_council_notice_port.py` | Exit 1 — `ModuleNotFoundError: No module named 'omega_engine_governance'` (also stale `councils.yaml` path at line 42) |
| `omega_engine_government/tests/test_contract_corpus_divergence.py` | Exit 1 — `ImportError: cannot import name 'anomalon_councils'` at `omega_engine_government/__init__.py:13` |
| `omega_engine_cognitive_operations/tests/unit/test_corpus_location.py` | Exit 1 — 2 failed assertions (root `pyproject.toml` absent; `documentation/basis_cognitive_exploits.jsonl` absent) |
| `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_epistemic_immune_system --lib clonal_selection::tests::test_stimulate_exact_rational_addition -- --exact` | Exit 1 — workspace validation error (`code_manipulation` in `default-members` at `code/rust/Cargo.toml:77-82` is not in `members`) |
| `omega_engine/moscow/cogops/documentation/.gitkeep` | Present, 0 bytes |
