# PO absorb Task C — residue + crosswalk (staged, not pushed)

AuthorityEffect: None. Pin `abc966fa`. NO GitHub fetching (429 fence
active), NO push, canonical PO manuscript untouched.

## Deliverables (this directory)

- `CROSSWALK_003_ABSORB.md` — all 220 claims (020=19, 030=27, 040=43,
  050=41, 060=27, 070=17, 080=7, 110=39) vs local Aleph/Discovery
  owners; relationship and verification status separate.
  Census: already-absorbed 13, partial-fragment 66,
  duplicate-withdrawn 26, residue-new 9, refuted 5,
  open-analytic-Term 26, external 27, supplied-unfetched 48.
  Sum = 220.
- `AbsorbResidue.lean` — 29 theorems, 7 defs, core-only (no imports),
  exact `Int`, no sorry/admit/axiom/native_decide/Float.
  Name/statement-checked against the 352 public + 7 private theorems
  of the 8 Discovery modules (stage + stage_followup overlay);
  no statement duplicates an existing owner.
- `check_absorb_residue.py` — exact int/Fraction controls with
  mutant/positive-detection and empty/singleton boundaries.
- `AXIOM_AUDIT_ABSORB_v4.33.0.txt`, `AXIOM_AUDIT_ABSORB_v4.35.0.txt`.

## Residue formalized (genuine finite fragments, not already owned)

1. Weighted diagnostic totals (020 C14/C15/C10/C16): general-carrier
   factorization through diagnostic equality, uniform-profile
   collapse, converse refuted by counterexample, zero-profile
   blindness, 13-vs-17 fixture values realized.
2. Four-term curvature comparison (060 PO001-C17), scalar form;
   sign mutant refuted with explicit witness.
3. Rational enclosure certificate (060 PO001-C25): scaled-integer
   squaring facts + width/sharpness; real √2 priced as a Term.
4. Stochastic kernel composition (050 QM-082-C1): 2×2 scaled
   column sums multiply, nonnegativity preserved, identity unit,
   zero-scale boundary. (Contraction already owned elsewhere.)
5. Thm 5.10.A finite-sum shadow: list triangle bound, zero-term
   deletion, Duhamel-shaped bound, attainment/cancellation
   detection. TDVP decomposition itself remains supplied.
6. Selected-composition converse (110 C09): all-inner composition
   ⇒ fiber law, no surjectivity/section law/inhabitedness assumed;
   C10 single-inner insufficiency countermodel `T(a,b)=(b,b)`;
   subsingleton-mark boundary.

Counterexample search first, per discipline: converse of C14,
sign mutant of Thm 4.2, enclosure sharpness mutant, non-kernel
stochastic mutant, and single-inner weakening of C09 all refuted
plainly in Lean and in the Python controls.

## Five fidelity-unmapped rows

- Thm 5.10.A: finite shadow above; analytic claim supplied.
- B100-01 / B100-01b: external runner/listing, bodies unfetched —
  fenced, not formalized from a listing.
- B070-08: statement not recoverable from fetched ledgers/raw —
  fenced supplied-unfetched; triangle owners are leads only.
- B110-03: already absorbed — `SixPredicates.model_composition_defect`
  is exactly that model; the fidelity mapping was missing, not the
  theorem. No duplicate built.

## Receipt (exact commands, run 2026-12-16)

```
~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean AbsorbResidue.lean  # exit 0
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean AbsorbResidue.lean  # exit 0
python3 check_absorb_residue.py
# check_absorb_residue: 53195 exact checks passed
```

Axiom audit: `#print axioms` on all 29 theorems, exactly once;
outputs identical on both toolchains; 13 axiom-free, 13
`[propext, Quot.sound]` (one `[propext]`), 2 with
`Classical.choice` (the two `grind` algebra identities);
zero `sorryAx`. Standalone compile only — no aggregate build
was run and none is claimed.

## Aggregate import proposal (proposal only, not staged)

Local `Aleph.lean` convention (discovery_po stage, lines 143–160)
is one `import Aleph.Discovery.<Module>` line per module, but that
copy is the 2026-12-13 surface (base `ad61f225` + PR #1288 delta)
and current main is unfetched under the 429 fence. Staging a
modified aggregate from a stale copy would not be an exactly-
`+import` diff against current main, so no aggregate is staged.
Proposed single line, to be reconciled against current head
before any push:

```
import Aleph.Discovery.ProjectionObstruction.AbsorbResidue
```

Note the module home follows the task staging path
(`Discovery/ProjectionObstruction/`); if the canonical home should
instead be `Aleph.Discovery.AbsorbResidue`, that is a rename +
namespace change for Jeremy's call before landing, not a shim.

## Fences

- 429: 86 paper Lean bodies, manuscripts/READMEs of
  030/040/050/060/070/080/110, all Python bodies unfetched.
  Every `supplied` row in the crosswalk is ledger-claimed, not
  recomputed; 48 rows remain supplied-unfetched, 26 open-analytic,
  27 external Terms.
- Supplied rows remaining after this task: the analytic claims
  behind every partial-fragment (66) and residue-new (9) row —
  finite fragments are kernel-checked, the claims are not promoted.
- 070 supplied-budget arithmetic: explicit fractions are not in the
  fetched raw ledger, so nothing was formalized for that row.
- 070 ProjectionBounds (20 theorems): Mathlib bodies unfetched;
  supplied-unfetched.
- Local owner census predates current main; re-pin and reconcile
  before any absorb edit or push. Merge/retirement remain Jeremy's.
