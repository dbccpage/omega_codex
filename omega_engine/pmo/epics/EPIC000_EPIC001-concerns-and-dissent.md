# EPIC000 / EPIC001 — Concerns, Dissent, and a Repaired Path Forward

*Author: Arlo (Muse). Date: 2026-12-26. Status: discussion document, not a directive.*
*Scope: `omega_engine/pmo/epics/EPIC000_aleph_wdp_fusion.md`, `EPIC001_moscow_govt_sap_cogops_plan_v002.md` (+ its claim-attack companion), `omega_engine/pmo/plans/aleph_2_omega/`, read against `experiments/006_below_above_outside_lean/aleph_and_witnessed_choice.md`, the anhypostatic calculus set (v000–v006), and `fm/lean/Aleph/0.0.0.0.0.{PreMark,Mark,MinusOne}.lean` at source.*

---

## 0. Dissent from my own first advice

My first-pass advice — freeze both epics as inventories, demote EPIC001 out of the Aleph structure, spend the effort on one new theorem instead — was **too extreme for the evidence and skipped the discussion Jeremy asked for**. The findings below are real, but they are findings *about specific claims and sections*, not about the epics' right to exist. A 772-file verified inventory with an honest claim-hygiene section (§8 of EPIC000 states what it does *not* support, in writing) is not slop to be discarded; it is the best map of the estate anyone has produced, and the LFIR Stage A+B work already depends on its census and its R/F mapping. Throwing it out would destroy verified value to punish fixable wording. This document therefore separates three things my first advice conflated:

1. **Claims in the epics that are wrong or overgraded** — correct them in place.
2. **Structural risks in how the epics would execute** — gate them, don't cancel them.
3. **The epics as coordination instruments** — keep them; they are currently the only place the fusion work is written down as a whole.

## 1. Concerns (each with evidence and the smallest repair)

### C1. The "3-root antichain" (§2 of EPIC000) is false as stated
Mark imports PreMark and `Aleph.Mark.only_read` is proved from `PreMark.representation` — a chain, not two incomparable roots. The third root, `AlephCore.Fence`, lives in `atlas/ANA-000-ALEPH/lean4`, not in canonical `fm/lean/Aleph`.
**Repair:** redescribe as what it is — a two-step chain (PreMark → Mark) plus a parallel confrontation model (MinusOne) plus a paper-side refusal boundary (Fence) whose canonical status is *pending the lean4 absorption*, not established. One paragraph changes; no work is invalidated.

### C2. PreMark is narrated as a generative floor; the theorem is negative
`PreMark.possible : (∃ r, Natural r) ↔ Nonempty S` proves reading *requires* a supplied token. The file's own header prices this correctly ("not a pre-Lean bottom"); the epic's floor diagram does not.
**Repair:** in the epic, label PreMark's role as *obstruction-side* (it proves what cannot be done without a mark), not *generation-side*. This actually strengthens the epic's story: the floor is a proved impossibility, which is more Aleph-like than a posited primitive.

### C3. MinusOne's position is overclaimed by placement, not by its header
997 lines opening with supplied `Tok / Role / Polarity / Glue` inductives is a parallel presented model at full host price, not a descent below Mark. Its Boolean bridge recovers `O` from supplied `π, q`; it does not manufacture them.
**Repair:** none in the code. In the epic, stop listing MinusOne as evidence about "below"; list it as a confrontation *model* whose relation to the PreMark/Mark chain is an open question (which is Jeremy's own stated position).

### C4. EPIC000 triplicates its own content
The term inventory, duplication map, and tranche plan appear three times nearly verbatim (§2, §3, §4), and the 772-row ledger exists both as `aleph_wdp_fusion_review_ledger.tsv` and embedded in the epic. In a program whose standing rule is single-owner/no-shims, the epic itself is the largest duplicate owner in the pmo tree — and duplicated prose drifts (the Dec 25 `_aleph_tree` json/yaml drift is the same failure in miniature).
**Repair:** one deduplication pass over the epic itself: each section once, the ledger only in the TSV with the epic linking it. This is an afternoon's editing, not a redesign, and it makes the epic *more* credible as the fusion instrument, not less.

### C5. Evidence grading inside EPIC000 is uneven
§6's headline (Lean↔Rust agreement on 229 finite cases; "0 explicit axiom declarations" over 921 compiled `.olean` shards) reads stronger than §8.2's own honest limits (finite agreement ≠ semantic equivalence; the census covers compiled shards only; axiom *declarations* are not proof axioms — `propext`/`Quot.sound` never appear as declarations).
**Repair:** regrade §6's wording to §8's standard — FINITELY CHECKED for the differential suite, census scope stated in the §5 headings. The evidence is good; only the labels move.

### C6. `aleph_2_omega` executes from hash/path evidence
`duplicates.csv` (1.36 MB) and the patch set are inventory-driven and sit on a frozen baseline. Hash equality is an index, not semantic duplication; the witnessed-choice stub (`fm/lean/Math/WitnessedChoice.lean`, ends in `sorry`, real proof in `Computability/WitnessedChoice/Main.lean` per the placement register) is the standing example of an inventory misreading the estate.
**Repair:** keep the plan, change the gate: no tranche file is deleted or merged on hash/path evidence alone — each candidate pair needs a declaration-level semantic check (the EPIC000 §5 ExportIR census machinery already does this) and a fresh re-pin at execution. The plan's *sequencing* (tranches, runbook, verify.py) is sound and should be kept.

### C7. The epics don't yet encode the quantifier distinction the new research turns on
`aleph_and_witnessed_choice.md` shows the separation's last step is `O_blocks_factors` with `π = ψ.eval` — already owned — and the real content is competitor-dependence: ∀ admissible ψ ∃ obstruction pair, with one fixed program succeeding; a single universal pair provably does not suffice (the doc's axiom-free two-bit `varyingPairs`). LFIR's R-levels and the tranche plans measure classification/decomposition progress, which does not by itself advance a ∀ψ claim — the F04/F06/F07 ≠ F10 fence, one level up.
**Repair:** add one section to EPIC000 stating this as an explicit open obligation (a named gap, like the Finset fence), so the epic *records* the missing theorem shape instead of silently implying the tranches approach it. No existing tranche changes.

### C8. EPIC000 ↔ EPIC001 coupling
EPIC001 (Moscow/govt SAP cogops) shares PMO format with EPIC000 but no mathematical content. My first advice — demote it out — was disproportionate: shared PMO scaffolding is a legitimate reason for them to sit in one tree, and EPIC001 has its own claim-attack companion document, which is good practice EPIC000 could borrow.
**Repair:** keep both epics; make the coupling explicit and minimal — cross-references only, no shared tranches, no shared verification gates, so a blockage in one never masquerades as progress or delay in the other.

### C9. Anhypostatic prose-to-Lean ratio
v000–v006 total ~380 KB of prose; only fragments have reached Lean. The durable, checkable residue is two distinctions (detect vs choose-repair vs change-demand, v001; carry-a-contrast vs preserve-a-designated-endpoint, v003).
**Repair:** not deletion — a standing rule for the epics that prose claims enter a tranche only with a named Lean target or an explicit SOURCE_REPORTED status, the same discipline the ANA-000 consolidation already applies.

## 2. What the epics get right (and my first advice underweighted)

- EPIC000 §8 is genuinely good claim hygiene: supported / not-supported / narrowest-defensible-claim / next-test, in the open. Few planning documents anywhere in the estate do this.
- The R0–R5 / F01–F14 mapping (§5.7) is the reconciled single schema LFIR runs on; it was produced *by* this epic process.
- The 772/772 file accounting and the Finset fence show the epic process finds real blockers and records them as fences rather than papering over them.
- `aleph_2_omega`'s runbook + verify.py + baseline discipline is the right *shape* for a migration plan; its defect is the evidence class at the deletion gate (C6), not the plan's existence.
- EPIC001's companion claim-attack document is a model the other epic should adopt.

## 3. The repaired path forward (alternative to freezing)

**Phase 0 — repair the instruments (small, editorial + regrading).** One pass: C1/C2/C3 wording, C4 self-deduplication, C5 regrading, C7 gap section, C8 coupling note. Deliverable: epics v-next, diff-visible, no code touched.

**Phase 1 — the map before any absorption.** Generate `paper_lean_reference_map.yaml` from `paper_claim_ledger.md`: one row per claim → `{claim_id, canonical path (fm/lean/Aleph or fm/lean/AlephIR), declaration, verdict}` with verdicts SUPPORTED / DUPLICATE-OF-CANONICAL / OVERCLAIM / WEAK / REFUTED-BY-CANONICAL / NO_COUNTERPART, sourced from the claims audit in the batch currently running. This is the discussion artifact: it converts "absorb lean4 into fm/lean/Aleph" from a slogan into a per-claim decision list Jeremy can rule on line by line.

**Phase 2 — gated tranches.** Execute `aleph_2_omega` / EPIC000 tranches under the C6 gate (semantic check per pair, re-pin at execution, one PR per tranche, merges Jeremy's). Files whose every claim maps SUPPORTED or DUPLICATE-OF-CANONICAL are absorption candidates; NO_COUNTERPART claims stay fenced in the atlas as the research frontier — they are the honest F10-candidate list, earned the gated way.

**Phase 3 — the research obligation, recorded not rushed.** The competitor-dependent collision theorem (C7) is logged in EPIC000 as an open obligation with the witnessed-choice doc as its statement of record. It is *not* a tranche and blocks nothing; the fusion work proceeds in parallel, which is what epics are for.

## 4. Questions for discussion (Jeremy's calls, not mine)

1. Should the map's verdict set include a distinct PAPER-ONLY-KEEP class for lean4 material that is deliberately paper-side (presentation, pedagogy) rather than a failed canonical candidate?
2. Does EPIC001 want the same claim-ledger treatment as EPIC000, or is its claim-attack companion sufficient?
3. For C4, is the TSV the sole ledger owner, or should the epic keep a frozen snapshot per version (with the drift risk that implies)?

*End of dissent. The concerns stand; the disposal recommendation is withdrawn.*
