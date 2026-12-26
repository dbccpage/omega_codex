# Repair census — PR #1531 (PO→Aleph), part C audit

AuthorityEffect: None. GenesisEffect: None. Staged only; **not pushed**, no
deletions, no merge, no Lean module edited by this audit (Lean repair is a
parallel worker's; this document must be re-checked against that worker's
final staged sources before any push).

## 0. Inputs actually audited (provenance fences)

- Base: `~/workspace/po_aleph_complete/stage`. It contains only the **3 new**
  modules under `fm/lean/Aleph/`; the **4 extended gauge modules are absent
  from that stage**. They were audited from
  `~/workspace/po_aleph/stage/fm/lean/Aleph/` (predecessor stage), verified
  byte-identical to the copies in
  `po_aleph_complete/work_a/build_tree/fm/lean/Aleph/` and to the sha256
  values in `AXIOM_AUDIT_RECEIPT_C.md`. If the repair stage's gauge copies
  differ from those hashes, this audit does not cover them.
- The 3 new modules in base already include Slice B's 44 generalization
  theorems (byte-identical to `po_aleph_complete/work_b/stage`): their
  sha256 values therefore **differ** from `AXIOM_AUDIT_RECEIPT_C.md`, which
  audited the pre-Slice-B sources. The 93-theorem receipt is stale for the
  current base sources (see §4).
- Repair stage check (after drafting): `po_aleph_repair/stage` now contains
  all 7 modules. Six match the audited hashes exactly. `CycleQuotient`
  differs (`32189cc771cd…`): the parallel worker added one theorem,
  `Aleph.CycleQuotient.weighted_cycle_zero_edge_collapses_quotient`
  (strengthening of `weighted_cycle_zero_weight_not_faithful`, retained as
  corollary under its original name/statement), and left a stray
  `#print axioms weighted_cycle_zero_edge_collapses_quotient` at end of file
  — remove before push. Counts below are for the audited sources; add +1
  theorem/decl for the repair stage as it stands, and +1 to the §4 manifest
  target (137→138) if that theorem lands.
- PR #1531 head `81b193e2` and base main
  `3deaf5d7118b78a2363fbbbf427c6af3741238d1` are **supplied pins**, not
  re-fetched here. No exact-head mirror exists locally; aggregate
  `lake build Aleph` remains **BLOCKED** (435/485 imports present in the
  assembled union, 50 absent; Slice A). Nothing below is aggregate evidence.

| Module | Role | Lines | sha256 (prefix) | Decls (thm/def/struct) |
|---|---|---:|---|---:|
| `0.2.3.1.8.FiberDescentClassifier` | new | 953 | `a0187f262ed8` | 65 (60/5/0) |
| `0.4.1.13.11.CoveringHigherSynthesis` | new | 490 | `b6966aa36122` | 24 (24/0/0) |
| `0.4.2.11.0.ObserverDynamicsSeparation` | new | 464 | `5b39718b0072` | 47 (37/9/1) |
| `0.4.1.11.0.MaximalGaugeEndpoint` | extended | 208 | `da5523599f11` | 13 (10/3/0) |
| `0.4.1.12.1.PlanarRotationGauge` | extended | 195 | `c5697a63738c` | 22 (15/6/1) |
| `0.4.1.12.2.CycleQuotient` | extended | 277 | `efba40716fc1` | 23 (17/6/0) |
| `0.4.1.6.0.SignedCoordinateGauge` | extended | 435 | `27854faa0145` | 45 (29/14/2) |

Declaration census is grep-based (line-anchored
`theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque`,
namespace stack tracked; one doc-comment false positive, `class is` in
CycleQuotient, removed by hand). Total: **239 declarations, 192 theorems**
across the 7 files. No `sorry`, no `admit`, no `axiom` declarations, no
`private`/`alias`/`export` in any of the 7 (grep). "Mathlib" occurs only in
doc comments (MaximalGaugeEndpoint, CycleQuotient: analytic counterpart
references); no Mathlib import anywhere — core-only import profile holds at
grep level. Anonymous instances, if any, are not counted by this census.

PR-introduced subset: 3 new modules entire (136 decls, 121 theorems =
77 pre-Slice-B + 44 Slice B) + gauge appends (Wave-2 sections: 5+8+3+3 = 19
decls, 16 theorems). The other 84 gauge declarations (55 theorems) are
pre-existing owner content.

## 1. Duplicate ownership audit

**Name-level: clean.** Zero duplicate short names and zero duplicate
fully-qualified names across all 239 declarations in the 7 modules, and zero
within any single module. Classifier short names also do not collide with
any declaration in its 4 imported owners (checked against build_tree mirror
copies of `0.2.3.1.3.FiberDescent`, `0.2.1.3.1.FiberWidth`,
`0.2.1.3.2.ImageFactorBridge`, `0.3.0.2.0.WitnessExtraction`); CoveringHigher
short names do not collide with any `0.4.1.13.0–13.10` owner. This is a
grep census of the staged/mirror sources, not a kernel-environment census of
the exact PR tree (BLOCKED, §0).

**Statement-level: duplicates exist and are retained, not eliminated**
(Slice B classification, re-verified by name above; elimination count for
this repair remains **0** unless the Lean worker deletes):

- `KernelLe` is defeq to owner `FiberConstant` and `Refines` — third name
  for one predicate; `kernelLe_iff_fiberConstant`, `kernelLe_iff_refines`,
  `mistake_iff_O`, `dyn_kernelLe_iff_fiberConstant` are `Iff.rfl`.
- `selectedMap` restates `AbsorbResidue.sel`; `coarseReport`/`refinedReport`
  alias `Prod.fst`/`id`; `checkDefectBound` wraps `decide (· ≤ ·)`.
- `sqNorm_sign_blind` has a statement identical to `sqNorm_not_vector_demand`
  (same module; only the witness differs).
- Observer (import-free) re-derives Classifier content in plain form
  (`no_decoder_of_collision`, dynamical-adequacy and restricted-search
  theorems) and duplicates CoveringHigher separations in fixture form
  (`zero_residual_not_fidelity`, `projections_do_not_commute`).
  Consolidation requires adding an import + deleting plain forms — an
  owner-visible change, not done here, and not to be papered over with a
  forwarding/shim layer.
- `l1Gauge2` (PlanarRotationGauge) duplicates the ℓ¹ idea of
  SignedCoordinateGauge at `Int × Int`.
- Crosswalk-level: 41 DUPLICATE rows identified (18 current Discovery,
  23 paper), **0 eliminated from the codebase**; 301 DISCHARGED Discovery
  fragments proved in place, single-owner transfer + same-commit local
  deletion still pending (deletion is Jeremy's call). 39 duplicate crosswalk
  rows were folded in Wave 6 (1214→1175) — that is row folding, not code
  deduplication, and must not be cited as such.

## 2. Import-cycle audit

Imports (grep, exact):

- FiberDescentClassifier → `0.2.3.1.3.FiberDescent`, `0.2.1.3.1.FiberWidth`,
  `0.2.1.3.2.ImageFactorBridge`, `0.3.0.2.0.WitnessExtraction`.
- CoveringHigherSynthesis → `0.4.1.13.0` … `0.4.1.13.9` (ten owners).
  It does **not** import `0.4.1.13.10.CochainBoundary`; no declaration in it
  references that owner (grep: "cochain" occurs once, in a doc comment).
  Address `13.11` sitting after an unimported `13.10` is a numbering fact to
  confirm at exact head, not a cycle.
- ObserverDynamicsSeparation → **no imports** (deliberate isolation; the cost
  is the plain-form duplication in §1).
- MaximalGaugeEndpoint, CycleQuotient, SignedCoordinateGauge → no imports.
- PlanarRotationGauge → `0.4.1.11.0.MaximalGaugeEndpoint` (the only
  intra-set edge among the 7).

No cycle exists within the 7-module set (single edge, into an import-free
module). No back-edge from the imported owners to the new modules was found
in the build_tree mirror (grep for imports of `13.11`/`1.8`/`Observer` in
owner files: none). Full-closure cycle freedom on the exact PR tree is
**BLOCKED** with the aggregate build; Lean itself would reject a cycle at
build time, so this obligation is discharged exactly when
`lake build Aleph` exits 0 on the exact tree — not before.

## 3. Namespace audit

Each file has exactly one `namespace … end` pair, balanced:

- FiberDescentClassifier: `Aleph.Discovery.FiberDescent` — **reopens the
  owner namespace** of `0.2.3.1.3.FiberDescent` (same namespace string in the
  owner). Intentional extension, correct owner vocabulary; the risk is
  silent collision with owner names, excluded by the §1 census against the
  mirror, to be re-run at exact head. `open Aleph.Obstruction`,
  `open InstitutionalReasoning` inside.
- CoveringHigherSynthesis: new `Aleph.CoveringHigher`; its owners live in
  mixed namespaces (`Aleph.Discovery.*` for 13.0–13.4, `Aleph.ResidualDistance`,
  top-level `FiniteSupportGluing`/`RunningIntersection`,
  `CapBoundedElimination`, `ContextGraphBoundary`,
  `PairwiseGlobalObstruction`). The inconsistency is pre-existing in the
  owners, not created here; no alias added (aliasing package theorems to
  owners would misstate the conjunctions). `open Aleph.Discovery` inside —
  the broadest `open` in the set; combined with owner namespace
  `Aleph.Discovery.Pfp` shared by 13.3 and 13.4, short-name resolution
  depends on the §1 no-collision census holding at exact head.
- ObserverDynamicsSeparation: `Aleph.ObserverDynamicsSeparation`, matching
  the module name; import-free.
- Gauge four: `Aleph.MaximalGaugeEndpoint`, `Aleph.PlanarRotationGauge`
  (with `open Aleph.MaximalGaugeEndpoint`), `Aleph.CycleQuotient`,
  `Aleph.SignedCoordinateGauge` — each matches its module name; appends sit
  inside the owner namespace. No aliases needed or present.

No namespace is declared in two of the 7 files except by design (Classifier
reopening its owner's, which is outside the set). No `export` re-exports.

## 4. Axiom-audit manifest update plan

Current state: `check_axiom_audit.py` manifest `NAMES` = **93 theorems**
(31 Classifier + 19 CoveringHigher + 27 Observer + 16 gauge-append), all
pre-Slice-B. Receipt: 93/93, sorryAx 0, standard axioms only
(none 48 · propext 17 · propext+Quot.sound 13 ·
propext+Classical.choice+Quot.sound 11 · Quot.sound 3 · Classical.choice 1),
but against **pre-Slice-B source hashes** for the 3 new modules — stale.
Slice B's 44 theorems were audited separately (`work_b/axiom_audit_b.txt`,
44/44, sorryAx 0, 33 axiom-free), also not merged into the manifest or
receipt. **No single receipt currently covers the base sources.**

Update plan (for whoever lands the repair; do not hand-edit counts):

1. Extend `NAMES` by the 44 Slice B theorems (29 Classifier §6–8,
   10 Observer, 5 CoveringHigher; names exactly as in
   `work_b/axiom_audit_b.txt`) → **137 = every PR-introduced theorem**.
   Decide explicitly, and record in the script docstring, whether the
   manifest scope is PR-introduced (137) or whole-file (192, adding the
   55 pre-existing gauge-owner theorems). Recommendation: 137 for the PR
   receipt, with the 55 named as out-of-scope pre-existing owner content —
   silently auditing only 93 of 137 introduced theorems is the defect;
   absorbing 55 owner theorems into a PR receipt would overstate its scope.
2. If the Lean repair worker renames, deletes, or adds any theorem, the
   manifest must be regenerated from the final staged sources (grep census
   §0 method), not patched by memory. The script already fails (exit 1) on
   a manifest name that does not resolve — keep that negative control and
   re-run it once with a deliberately bogus name to confirm it still bites.
3. Re-run `check_axiom_audit.py` against the **repair stage** sources
   (source-root = repair `fm/lean`, which must then contain all 7 modules —
   currently the base stage lacks the gauge four, so the script cannot run
   against base stage alone). Dependency oleans from the exact PR tree for
   an aggregate claim; assembled-closure oleans support only an
   assembled-closure claim, and the receipt must say which.
4. Replace `AXIOM_AUDIT_RECEIPT_C.md` + `AXIOM_AUDIT_C_raw.txt` with the new
   run's outputs in the same commit as the manifest change; verify the
   receipt's source sha256 list equals the staged files' hashes. A receipt
   whose hashes do not match the staged sources is not evidence for them.
5. Acceptance: reported = manifest count, missing = [], sorryAx/non-standard
   = none, allowed set unchanged {propext, Classical.choice, Quot.sound}.
   Any theorem acquiring `Classical.choice` in repair must be named in the
   repair report (classical entry points are currently: subtype decoder,
   ambient boundary, descent-classifier obstruction component,
   `dyn_no_obstruction_iff` / `dyn_ambient_factors_iff`).

## 5. Status census (precise vocabulary)

PROVED = kernel-checked Lean statement, exactly as scoped (a finite
specialization proves only that specialization). CHECKED = finite/executable
exact check, not a general theorem. ASSUMED = imported/analytic Term or
supplied premise, not Lean-proved. CONJECTURE = open statement, no proof
claimed. REFUTED = false as stated, by kernel-checked countermodel or
withdrawn ledger row. BLOCKED = verification could not be completed
(unfetched body, 429 fence, no exact-head mirror) — not a mathematical
verdict. A compound claim never inherits its strongest component's status.

Crosswalk, counted directly from the staged TSV (1175 rows; this supersedes
FINAL_CENSUS_C.md's pre-correction numbers — PROMOTED 28 there vs **26** in
the staged TSV after Slice A corrections; cite the TSV, not the older doc):

- verified_status: PROVED 439 · CHECKED 171 · ASSUMED 109 · CONJECTURE 89 ·
  REFUTED 7 · BLOCKED 360.
- disposition: DISCHARGED 308 · CONDITIONAL 281 · INVALID 233 · BLOCKED 130 ·
  OPEN 81 · EXISTING_OWNER 62 · DUPLICATE 41 · PROMOTED 26 · COUNTERMODEL 13.
- BLOCKED 360 is mostly fence mass (226 INVALID-fence current-Discovery rows
  + 113 predecessor rows + paper/unfetched rows), not 360 open theorems.
  Only 10/1175 rows support even an equivalence *claim* to a resolvable
  canonical owner (Slice A syntactic classification; equivalence not
  re-proved). DISCHARGED is overwhelmingly discharged-in-Discovery
  (301/308 name no canonical declaration) — not promotion.
- Paper claims (217, 8 families): exact 19 · specialization 62 ·
  conditional 56 · thematic 80; verified_status PROVED 55 · CHECKED 22 ·
  ASSUMED 93 · CONJECTURE 24 · BLOCKED 16 · REFUTED 7. 040 has 0 exact /
  22 thematic: its analytic core is ASSUMED, not proved.
- The 137 PR-introduced theorems are PROVED exactly as stated in their
  declarations (assembled-closure kernel check, §4 receipt pending re-run);
  package/specialization character per Slice B (of 111 pre-Slice-B audited
  decls: genuinely new 26, already-owned/transfer 47, countermodels 25,
  redundant 13). Titles must not be cited beyond statements (known gaps:
  `leakage_grows_report_constant`, `quadratic_plus_linear_separates`,
  `positive_form_faithful_at_zero`, `adaptive_refinement_separates`,
  `weighted_quotient_faithful_needs_positive`'s unused hypothesis,
  `greatest_monoid_least_gauge_class` hypothesis–conclusion form).

## 6. Remaining obligations (priority order)

1. **BLOCKED** — `lake build Aleph` exit 0 on the exact PR #1531 tree
   (fetch exact head first; 50 modules absent locally) + DAG regen +
   import-boundary + preservation checks + address-collision re-verification
   for `0.2.3.1.8` / `0.4.1.13.11` / `0.4.2.11.0`. Discharges §2 full-closure
   cycle freedom and §1/§3 exact-head censuses. Do not merge on
   assembled-closure evidence alone.
2. **BLOCKED** — axiom manifest 93→137 and receipt re-run per §4, against
   final repair sources with matching hashes.
3. **BLOCKED** — repair stage must contain all 7 modules at the audited
   hashes (or this census re-run); base stage currently lacks the gauge
   four. Reconcile against the parallel Lean worker's final stage; check
   changed-file list before push (no root-level files).
4. **CONJECTURE/OPEN** — PO001-C15 generic H² promotion: missing
   flat-complex hypothesis or curved-cohomology construction + gauge
   rectification; generic quotient REFUTED (`cech_cocycle_without_generic_h2`,
   δ²δ¹=6). Plus 65 OPEN Discovery rows (FocLaterClaims 48,
   GaugeLedgerStatements 14, Foc001Claims 2, CoveringClaimGaps 1) and 16 OPEN
   paper rows incl. 020-C12b, 030-23/040-C20 reflective completion,
   080-PO033-C4 (HEURISTIC_UNCERTIFIED), 110-C32/C37/C38. Fences are not proofs.
5. **BLOCKED** — transfer 301 DISCHARGED fragments to confirmed owners +
   delete local copies same-commit (Jeremy's deletion call); dedupe
   18 current-Discovery DUPLICATE rows; split-promote AbsorbResidue;
   resolve §1 statement-level duplicates (KernelLe triple naming,
   `sqNorm_sign_blind`, Observer plain forms) by owner decision, no shims.
6. **BLOCKED** — declaration-diff the 113 predecessor
   GaugeCountermodels/MCompatibleGauge rows against `0.4.1.11.3/11.4` bodies
   at exact head; re-verify 25 Discovery/predecessor and 3 unfetched-body
   paper refs; 050 duality bodies B4/C6 unfetched.
7. **ASSUMED** — gauge analytic boundary (Mathlib-side Terms, keep out of
   core): universal SO(k) classification, Hahn–Banach endpoint,
   Haar/Minkowski, 030 Thm 3.3 Rat/real converse.
8. **ASSUMED** — LP duality at matrix scale (PO001-C18, PO001-C24);
   analytic dynamics Terms (PO034-C3 D(t) window, PO033-C1 Duhamel/CPTP,
   Helstrom selection, CPTP contractivity/quotient). Finite fragments are
   specialization only.
9. Owner defects: `0.4.1.13.8` private `archivedVertices` in public
   statements; audit/retire `13.10` trivial rows; rewire Discovery
   `M2`/`curv`/`iabsC` to canonical owners; representative-coverage
   necessity (uniform form) unproved — sufficiency + strict weakness only.

## 7. What this audit does not establish

No aggregate build, no exact-head identity, no kernel-environment duplicate
census, no semantic equivalence between crosswalk rows and canonical
declarations beyond Slice A's syntactic classification, and no coverage of
any Lean source the parallel repair worker changes after the hashes in §0.
Merge, deletion, and retirement remain Jeremy's.
