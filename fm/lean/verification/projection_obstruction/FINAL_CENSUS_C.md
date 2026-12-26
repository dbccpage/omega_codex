# Final census — Slice C, PO→Aleph (PR #1531)

AuthorityEffect: None. GenesisEffect: None. Staged only; **not pushed**, no deletions, no merge.

## Pins and build

- PR #1531 head: `81b193e2` (**supplied pin**, not re-fetched in this slice; refs below are
  verified against the staged tree / base, not re-verified at `81b193e2` — re-verify on the
  exact PR tree before merge).
- Base main: `3deaf5d7118b78a2363fbbbf427c6af3741238d1` (master-prompt pin, Waves 0–6).
- Aggregate build `cd fm/lean && lake build Aleph`: **BLOCKED** — no current-HEAD local mirror
  of the 482-import aggregate in this environment. Not claimed. DAG/import-boundary/preservation
  scripts likewise BLOCKED (absent from fetched trees).
- Assembled closure, executed this slice: the 7 staged modules recompiled from staged sources
  (Lean 4.33.0 `d8b18978…`, core-only) against wave dependency oleans, **all exit 0**;
  axiom audit 93/93 theorems, sorryAx 0, standard axioms only
  (none 48 · propext 17 · propext+Quot.sound 13 · propext+Classical.choice+Quot.sound 11 ·
  Quot.sound 3 · Classical.choice 1), raw output byte-identical to Wave-6 audit.
  Reproduce: `check_axiom_audit.py` + `AXIOM_AUDIT_RECEIPT_C.md` + `AXIOM_AUDIT_C_raw.txt`
  in this directory. Negative control: unknown declaration in manifest → exit 1.

## Status vocabulary (precise)

PROVED = kernel-checked Lean statement, exactly as scoped in the declaration (a finite
specialization proves only that specialization). CHECKED = finite/executable exact check,
not a general theorem. ASSUMED = imported/analytic Term or supplied premise, not Lean-proved.
CONJECTURE = open statement, no proof claimed. REFUTED = false as stated, by kernel-checked
countermodel or withdrawn ledger row. BLOCKED = verification could not be completed
(fetch 429 fence, unfetched body, no aggregate mirror) — not a mathematical verdict.

Crosswalk (1175 rows): PROVED 444 · CHECKED 171 · ASSUMED 109 · CONJECTURE 89 ·
REFUTED 7 · BLOCKED 355. BLOCKED 355 is mostly fence mass (226 INVALID-fence current-Discovery
rows + 113 predecessor rows + 16 paper rows), not 355 open theorems.
Dispositions: DISCHARGED 308 · CONDITIONAL 278 · INVALID 232 · BLOCKED 129 · OPEN 81 ·
EXISTING_OWNER 65 · DUPLICATE 41 · PROMOTED 28 · COUNTERMODEL 13.

## Paper–Lean correspondences (217 paper claims, 8 families)

Verified canonical refs are integrated into the 8 `paper_claim_ledger.canonical_refs.md`
snippets **only** where verified, in a `verified_ref` column; conditional/thematic candidates
sit in a separate `candidate_ref_NOT_verified` column and are not refs.

| Correspondence | Count | Meaning |
|---|---:|---|
| exact | 19 | verified ref states the paper claim as stated |
| specialization | 62 | verified finite/restricted/diagonal/scalar fragment or extra-hypothesis form; broader paper statement not proved |
| conditional | 56 | ASSUMED claim, candidate ref modulo listed missing hypotheses/Terms |
| thematic | 80 | CONJECTURE/BLOCKED/REFUTED-without-countermodel/no candidate |

81 verified refs = 76 PROVED/CHECKED with a declaration (77 PROVED/CHECKED paper rows minus
110-C25, a CHECKED absence with no declaration) + 5 REFUTED rows with kernel-checked
countermodels. By ref kind: canonical Lean 44 · canonical-but-body-unfetched (429 fence) 3 ·
Discovery/predecessor Lean, transfer pending 25 · paper-local Lean 8 · executable check 1.
Paper verified_status: PROVED 55 · CHECKED 22 · ASSUMED 93 · CONJECTURE 24 · BLOCKED 16 · REFUTED 7.
Per family (exact/specialization/conditional/thematic): 020 2/1/11/5 (19) · 030 1/2/16/8 (27) ·
040 0/2/18/22 (42) · 050 1/12/2/26 (41) · 060 1/21/1/4 (27) · 070 0/10/5/0 (15) ·
080 0/2/3/2 (7) · 110 14/12/0/13 (39). The 38 owner/new-theorem rows from the base snippets
(060: 12 OWNER + 19 W3, 050: 3 W4, 110: 4 W1) are preserved in separate snippet sections,
not counted as paper claims. Each snippet ends with its unresolved obligations in priority
order, statements verbatim from the ledger summaries.

## Genuinely new / transferred / duplicates

- Genuinely new: 3 canonical modules (`0.2.3.1.8.FiberDescentClassifier`,
  `0.4.1.13.11.CoveringHigherSynthesis`, `0.4.2.11.0.ObserverDynamicsSeparation`; 77 theorems)
  + 16 appended theorems in 4 gauge owners (`0.4.1.11.0/12.1/12.2/6.0`, append-only) +
  3 `Aleph.lean` imports (482→485). PROMOTED crosswalk rows: 28.
- Transferred: **0 declarations moved or deleted.** 301 DISCHARGED current-Discovery finite
  fragments are proved in place, transfer to canonical owners pending (single-owner move +
  local deletion in the same commit; deletion is Jeremy's call). EXISTING_OWNER rows: 65.
- Duplicates eliminated: **0 from the codebase**; 41 DUPLICATE rows identified
  (18 current Discovery, 23 paper), and 39 duplicate crosswalk rows were folded in the
  Wave-6 merge (1214→1175, folds recorded in-row). No shim/forwarding layer staged.

## Unresolved Discovery

Current Discovery: 807 declarations, all dispositioned, 0 deleted.
Verified: PROVED 351 · CHECKED 149 · ASSUMED 16 · CONJECTURE 65 · BLOCKED 226 (INVALID fences).
Disposition: DISCHARGED 301 (transfer pending) · CONDITIONAL 164 · INVALID 226 · OPEN 65 ·
EXISTING_OWNER 27 · DUPLICATE 18 · COUNTERMODEL 6.
OPEN 65 = FocLaterClaims 48 · GaugeLedgerStatements 14 · Foc001Claims 2 · CoveringClaimGaps 1
(e.g. `po001_c15_open`: "Promoting curvature to a generic H2 class requires a flat-complex
hypothesis or a curved-cohomology construction and a s[uitable gauge rectification]" — fence,
not proof). Plus 113 predecessor GaugeCountermodels/MCompatibleGauge rows, BLOCKED pending
declaration-diff against `0.4.1.11.3/11.4` bodies.

## Top remaining obligations (exact statements)

1. Aggregate: `lake build Aleph` exit 0 on the exact PR #1531 tree (`81b193e2`) + DAG regen +
   import-boundary + preservation checks. BLOCKED here (no HEAD mirror).
2. PO001-C15 (060, CONJECTURE/OPEN): "Open H2 promotion" — missing flat-complex hypothesis or
   curved-cohomology construction + gauge rectification; generic quotient REFUTED
   (`cech_cocycle_without_generic_h2`, δ²δ¹=6).
3. 65 OPEN Discovery rows (above) + 16 OPEN paper rows, incl. 020-C12b "CE5 p-power 0<p<1
   after weakening seminormhood", 030-23/040-C20 reflective completion, 080-PO033-C4
   "Residual-driven cluster merging is an executable research heuristic with causal cone
   filtering" (HEURISTIC_UNCERTIFIED), 110-C32/C37/C38. Discharge or refute; fences are not proofs.
4. Transfer 301 DISCHARGED fragments to confirmed owners + delete local copies same-commit;
   dedupe 18 DUPLICATE; split-promote AbsorbResidue to `11.4`/`13.0`/FiberDescent.
5. Declaration-diff the 113 predecessor rows vs `0.4.1.11.3/11.4`; re-verify the 25
   Discovery/predecessor and 3 unfetched-body paper refs at HEAD (429 fences).
6. Gauge analytic boundary (Mathlib-side Terms, keep out of Init): universal SO(k)
   classification, Hahn–Banach endpoint, Haar/Minkowski, 030 Thm 3.3 Rat/real converse.
   040 has 0 exact and 22 thematic rows — the analytic core is ASSUMED, not proved.
7. LP duality at matrix scale: PO001-C18 exact primal-dual distance-to-image LP;
   PO001-C24 Γ=0 iff global probability. Finite fragments are specialization only.
8. Analytic dynamics Terms: PO034-C3 `D(t) ≥ νt − 2(1+k²)g²t²` halving window; PO033-C1
   Duhamel/CPTP bound; Helstrom selection; CPTP contractivity/quotient. ASSUMED.
9. 050 duality bodies B4/C6 (MixedVectorDuality/QuantumTraceDuality): ledger-named,
   bodies 429-unfetched; re-verify at HEAD before any exact claim.
10. Owner defects: `0.4.1.13.8` private `archivedVertices` in public statements; audit/retire
    `13.10` trivial rows; rewire Discovery `M2`/`curv`/`iabsC` to canonical owners.
