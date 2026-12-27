# Claim ledger — how to read it (pieces 1–9 + promotion)

`CLAIM_LEDGER.tsv` (152 rows) accounts for every entry in
`ANA-006-COGOPS/` at base `cf80c893`: 50 numbered dirs, 8 unnumbered
dirs, 9 top-level files (67 sources), plus 8 built-slice rows
(COG-145 priced refinement, COG-146 operational classification,
COG-147 handoff/retention, COG-148 warrant/mandate,
COG-149 stopping/disclosure, COG-150 darkening, COG-151 LP/Bell,
COG-152 carrier/transport).
Columns: id, source path, inventory depth, claim, class,
**proposed Aleph relationship**, **verification status** (separate
field), evidence class, owner-or-residue, notes/fences, plus
component fields `kernel_checked_component`,
`finite_exhaustive_component`, `supplied_component`,
`open_component` (COG-R2-05). Compound manuscript rows audited
(COG-039/104/105/109/111/112/115/132) carry mixed verification
status with each component classified separately; no compound
inherits the strongest component. Built-slice rows
COG-145–152 are atomic. TSV validator: 152 rows, 14 columns,
0 malformed.

## Inventory depth (per row, honest)

- `full` (46 rows): 010, 050, 060, 070, 100, 110, top-level docs
  (piece 1).
- `partial` (45 rows): 020, 030, 040, 080, 090 principal texts
  (piece 1).
- `full (paper+ledger fetched piece2)` (26 rows): 221–246.
- `partial (principal text fetched piece2)` (20 rows): 120–150,
  160–220, 247, unnumbered — principal text fetched, subdirs /
  sources / receipts unfetched; 160/180/247 single-file depth.
- 248 rows: manuscript fetched via GitHub piece 2, blob
  `d46a210e605e1e8624573a7164555e3840cc614e` (local copy hashes to
  it); `finite_witness.py` blob `3a7cbd227823adcddcc5e0772c84fdd626d3a4de`.
- 1 listing-only row remains (`verify_papers_009_010.py`).

Fetch-repair was serialized and throttled (listing, then claim
ledger + principal paper per dir, ~4 s spacing); no 429 occurred.
Corrections vs piece-1 headline rows are marked `CORRECTION:` in
notes (225 direction n−M, 160/180 fetched-object identity, 097/099);
other upgrades add exact values/scope without contradicting piece 1.
Superseded headline text is not retained verbatim — correction
notes state what changed.

## Counts (piece 7, historical; current in Piece 9 section)

By relationship: discovery-local 35, joins-owner 28,
owned-duplicate 19, extends-owner 29, index-only 13,
not-ported-institutional 12, not-ported-analytic-term 6,
unverified-lead 4, not-ported-empirical 4, refuted-framing 1.
(Piece 7: LP/Bell finite optima owned in fm/lean —
ContextualFractionCertificates/ChshRepairFloor/
CfNegativeMassFixtures/DecoderMinimax — stale supplied labels
split into owned-finite vs supplied-analytic components on
COG-012/020/024–028/034/035/047–055/097.)

By verification: supplied-manuscript 99, mixed component rows 43,
kernel-checked/recomputed built rows 8 (COG-133/145–151),
unchecked-unfetched 1.
Checking arithmetic around a supplied value was not treated as
recomputing it; manuscript estates were not rerun.

## Cross-cutting findings

1. **One theorem, many owners.** Decoder-exists ⟺ demand constant
   on report fibres (010/020/030/040/050/070/080/090/100/243/126)
   is owned in Aleph; rows are owned-duplicate / joins-owner.
2. **Least distinguishing ≠ cheapest** (piece 2, kernel-checked
   counterexample + monotone-price bridge): price is a Term with a
   cost functional and comparison class, never read off separation
   order. 225's price is n−M (M exempt), direction checked.
3. **Adequacy ≠ transition ≠ retention ≠ price ≠ admission**
   (review remediation): dichotomy is disjunctive adequacy;
   operational classification, retention, pricing, and admission
   are separate layers with separate owners/Terms.
4. **G4 is not unowned**: `AuthIncompleteness`,
   `CriterionRetention`, `ContactHandoff`, `LocalContactWarrant`,
   `ReciprocalHandoff` fetched statement-level; COGOPS priced
   comparisons are extensions to diff against them.
5. Evidence-tag collisions (090 vs 100/110 A0–A5), stale internal
   paths, and the 080 refuted-framing row carry over from piece 1.
6. **Reusable summaries need future contexts** (COG-R2-01):
   `SummaryDecidesAll` (∀ future context) is strictly stronger
   than assigned-context `SummaryDecides`; converse refuted by
   counterexample. Future-profile counting bridges 221/226/232,
   `TransformationDescent.BehavioralEquiv` (transformation-family
   indexed; diff in OWNER_RECOVERY), and priced finite-fibre
   capacity. Chain majority attribution (COG-R2-02) replaces the
   tautological two-sums-agree: majority = parity, clean none,
   single flip exactly one exceptional desk.
7. **Handoff owners own the kernel, not the counts** (piece 3):
   ContactHandoff/ReciprocalHandoff/CriterionRetention/
   LocalContactWarrant/AuthIncompleteness contain no Nat count,
   width, distance, retry, chain, rank, or inspection budget
   (statement-level diff, OWNER_RECOVERY.md). 221/226/232-K state
   counts are instances of the piece-2 priced fibre bound with
   context free to the decoder; D+f, panel distance, separating
   families, chain attribution, capacity exchange, and the
   teaching desk are residue extensions, built in
   `HandoffRetention.lean`. 228's general span/rank statement
   remains supplied prose; TeachingInterface unchecked.
8. **Admission is a predicate, not a price** (piece 4): admitted
   minimum exists at Nat prices, but cheapest adequate may be
   inadmissible and adequate ∩ admitted may be empty with both
   nonempty. 242 transfer is owned by `BenchmarkWarrant.lean`;
   only the restricted-family witness omission is residue.
   230/231 lookup prices are decision-tree DP in controls;
   adversary lower bound remains supplied prose component.
9. **Information order is a price** (piece 5): private mixture
   8/9 vs public/deterministic 2 in the two-probe game; equal-rate
   disclosure lowers regret to a floor a/(a+1) at q* and no
   further; unequal rates with the same average q give a
   different value — silence carries information the average
   erases. Ski correspondence is additive-regret equality on
   restricted seasons, not a competitive ratio.

10. **LP/Bell values were owned, units were the hazard**
    (piece 7): 020 d(e) is raw unhalved L1, 040 R_π halved
    π-weighted (uniform CHSH R=d/8), avg-TV is a third unit.
    Finite optima live in fm/lean owners; residue is bridges +
    Rat certificate soundness. Deterministic PR win count is
    1 or 3, not always 3. Analytic halves (strong duality,
    integral, Tsirelson, quantum, censuses) remain supplied.

## Piece 9

152 rows unchanged count; depth upgraded 31, corrected 7,
fenced 35; unverified-lead 4->3 (COG-009 discovery-local
supplied); unchecked 1->0. Relationship: discovery-local 36,
extends 30, joins 28, owned-duplicate 19, index-only 13,
not-ported-institutional 12, analytic-term 6, empirical 4,
unverified-lead 3, refuted 1. Verification: supplied 90,
mixed 53, kernel-checked 9, unchecked 0 (promotion recount;
piece-9 doc tally 89 corrected). Candidate 7 structured
rigidity landed piece9 (R4-02); Candidate 6 still
proposed/open. Promotion and follow-up bookkeeping: COG-075 records
the strengthened image-criterion counterexample, COG-076 distinguishes
structured rigidity from the bare-type precursor, and COG-147/151/152
reconcile built-slice evidence counts (34 thms; 99,947 controls;
35 principal + 1 helper/1,186 controls).
