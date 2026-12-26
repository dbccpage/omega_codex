# Slice A — build authority + crosswalk audit (PR #1531, head `81b193e2`)

AuthorityEffect: None. GenesisEffect: None. **Not pushed.** No deletions, no
sorry/admit, no new axioms, no status upgrades anywhere in this slice.
Base: `~/workspace/po_aleph/stage` (485-import staged `Aleph.lean` + 7 staged
modules + 1175-row crosswalk). Head `81b193e2` is as supplied by the parent;
no local mirror of that exact tree exists, so its identity with the staged
tree is **supplied, not verified**.

## 1. Complete-Aleph build attempt — BLOCKED (no exact-head mirror)

Exact command attempted (pinned toolchain `leanprover/lean4:v4.33.0`,
Lean 4.33.0 commit `d8b18978322de05a8f3dba51ef03cf5461676c17`):

```
cd ~/workspace/po_aleph_complete/work_a/build_tree/fm/lean && ~/.elan/bin/lake build Aleph
```

Assembly (`assemble_and_build.py`, provenance in `build_provenance.json`):
largest local `fm/lean` mirror (agg_test, 441-import `Aleph.lean`, covers
399/485 staged imports) + union-fill from every other local mirror
(preference po_aleph > discovery_po > discovery_cogops > rest) + staged
overlay verbatim (`Aleph.lean` + 7 modules). Union coverage is **435/485**
imports; **50 modules are absent from every local mirror**
(`missing_modules.txt`), first missing import #66
`Aleph.«0.2.3.1.6.Diagnostics»`, then the 0.6.4.*, 0.0.2.5.*, 0.2.4.1x.*,
0.8.6.*, Woland/* families etc. 25 union modules exist locally in ≥2 distinct
hashes (stale-mirror conflicts, listed in `build_provenance.json`), so even
the 435 present are not established identical to head `81b193e2`.

Result (`build_attempt.log`, 5452 lines): **exit 1, BLOCKED**. 845 lake jobs;
487 modules built ✔ (plus ℹ/⚠-built), including **all 7 staged modules**
(classifier, synthesis, observer, 4 gauge owners) in the assembled tree.
Every failure is a missing-import cascade from the 50 absent modules
(`error: Aleph.lean: bad import 'Aleph.«0.2.3.1.6.Diagnostics»'` etc.), plus
two present modules blocked transitively (`0.2.3.1.5.FutureFaithfulCompression`
→ missing `0.8.6.0.0.ProposalFidelityCore`; `0.3.6.0.0.HorizonCertificates`
→ `GenesisAtlas.Ch04_HorizonAndEndogenous`, whose lakefile `srcDir` is outside
the local mirror). No type errors in any present module were reported; that
is assembled-closure evidence only, on stale-mirror sources for 428/485
imports.

This is **not** aggregate verification and assembled closure ≠ aggregate:
`lake build Aleph` on the exact PR tree remains owed, together with address
collision re-verification for `0.2.3.1.8` / `0.4.1.13.11` / `0.4.2.11.0`
(staged `Aleph.lean` already imports all three: lines 68/144/159).

## 2. Crosswalk audit (every row, scripted)

`audit_crosswalk.py` → corrected TSV at stage-ready path
`fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv` (14 columns,
1175 rows, CRLF preserved), per-row `crosswalk_audit.tsv`, `audit_summary.json`.
Relation classification is syntactic (row text + disposition), not a semantic
statement-diff; `equivalence-claimed` means the row asserts a named decl in a
resolvable module with no missing hypotheses — equivalence was not re-proved.

| Check | Result |
|---|---|
| Unique source identity `(source_path, claim_id)` | 1175/1175 unique; `claim_id` alone non-unique on 80 rows (C1… across papers); `source_declaration` absent on 173 rows (paper-claim rows; identity rests on claim_id) |
| Source exists in a local mirror | 1168/1175; 7 rows cite `080…/033_certified_adaptive_quantum_dynamics_claim_ledger.md`, absent locally (mirror holds `claim_ledger.md`); path left unchanged, flagged unfetched |
| Canonical module resolvable to a local file | 358 resolvable, 4 partially, 39 unresolvable, 296 candidate, 328 candidate/TBD, 36 split-candidates, 39 imported-owners-vague, 58 empty, 11 packaging, 6 infrastructure |
| Canonical declaration named | 275/1175 (900 rows name no destination declaration) |
| Named decl found in a local copy of resolved module | all but 4 rows (predecessor/unfetched names: `order_reversal` ×2 rows, `signedPerm_iff/signedPerm_not_select`, `p4_necessity`) |
| Relation class | equivalence-claimed 10 · specialization 281 · specialization-conditional 108 · conditional 109 · thematic 210 · countermodel 13 · unresolved 211 · none-fence 233 |
| Unfetched/429/predecessor markers | 248 rows; after corrections, 0 rows claim a verified owner on an unfetched/unresolved destination |
| Remaining obligation present | 1175/1175 after filling 28 empty |

Headline: only **10/1175** rows support even an equivalence *claim* to a
resolvable canonical owner; 389 rows are finite specializations
(±conditional), 109 conditional, 210 thematic-only. DISCHARGED (308) is
overwhelmingly discharged-in-Discovery with destination unresolved
(301/308 name no canonical declaration) — the corrected TSV keeps that
fence in-row; it is not promotion.

## 3. Zero-promotions vs inherited PROMOTED — resolved: 26, neither 0 nor 28

"Zero promotions" is irreconcilable with the staged tree: three new canonical
modules are imported by staged `Aleph.lean`, and 26 rows name 42 declarations
verified present in those staged files (19 CoveringHigherSynthesis +
4 FiberDescentClassifier incl. C09 + 3 bundled ObserverDynamicsSeparation
rows). Inherited 28 overcounts by 2, both corrected:

- `OWNER-13.11.CoveringHigherSynthesis` PROMOTED→INVALID/BLOCKED: module
  registration row, empty canonical declaration (content is the W3-* rows).
- `QM-082-C1` PROMOTED→CONDITIONAL: destination is Discovery
  `AbsorbResidue` (not a canonical owner), 2×2 scaled specialization,
  general form supplied.

Gauge-owner appends (16 theorems in 11.0/12.1/12.2/6.0) carry **no** PROMOTED
rows — paper rows pointing at them stay CONDITIONAL/EXISTING_OWNER — so
row-count promotions (26) ≠ promoted theorems (42 named + 16 gauge appends).
Stale PROMOTED obligations ("Aleph.lean import registration", empty,
address-check) replaced with the exact-head aggregate obligation above.

## 4. Other corrections (125 rows changed, downgrades/fences only)

- Systematic typo `0.4.1.13.13.X`→`0.4.1.13.X` in 12 OWNER rows (Wave 6's
  claimed fix was incomplete).
- `W1-04`: canonical module WitnessExtraction→FiberDescentClassifier
  (`mistake_iff_O` lives in the classifier, not WitnessExtraction).
- Unfetched-owner verified claims downgraded: 030 claim `15`
  EXISTING_OWNER/PROVED→BLOCKED/BLOCKED (sole owner 11.4 unfetched);
  030 claim `5` and 040 `C3` →CONDITIONAL/CHECKED (partially resolvable,
  `order_reversal` predecessor name absent locally).
- `PO034-C7` INVALID+PROVED→BLOCKED; 2× BLOCKED+CHECKED→BLOCKED
  (unfetched/historical, not re-derived).
- 58 empty canonical modules / 67 empty canonical declarations / 10 empty
  receipts made explicit fences; 28 empty obligations filled by disposition;
  decl-missing fence appended on the 4 predecessor-name rows.
- Corrected counts: DISCHARGED 308 · CONDITIONAL 281 · INVALID 233 ·
  BLOCKED 130 · OPEN 81 · EXISTING_OWNER 62 · DUPLICATE 41 · PROMOTED 26 ·
  COUNTERMODEL 13. Verified: PROVED 439 · CHECKED 171 · ASSUMED 109 ·
  CONJECTURE 89 · BLOCKED 360 · REFUTED 7.

## 5. Remaining obligations (exact)

1. `lake build Aleph` exit 0 on the exact `81b193e2` tree (50 modules missing
   locally; fetch exact head first) + DAG/import-boundary/preservation checks.
2. Fetch/diff `0.4.1.11.3`/`0.4.1.11.4` bodies at exact head; disposition the
   113 predecessor BLOCKED rows and 4 predecessor-name rows only after that.
3. Confirm canonical owners for 660 candidate/TBD + 36 split rows and name
   destination declarations for 900 rows before any transfer/retirement;
   301 DISCHARGED fragments still live in Discovery.
4. Verify the 080 ledger path (7 rows) at exact head.
5. Equivalence statement-diffs for the 10 equivalence-claimed rows.

## Files

- `fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv` — corrected, stage-ready
- `crosswalk_audit.tsv`, `audit_summary.json`, `audit_crosswalk.py`
- `assemble_and_build.py`, `build_provenance.json`, `missing_modules.txt`,
  `build_attempt.log`, `build_tree/` (assembled attempt tree, not exact head)
