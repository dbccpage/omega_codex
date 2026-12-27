# Verification receipt — pieces 1–9 + promotion pass

## Post-merge receipt review (2026-12-13)

**Evidence status:** author-reported replay on a reconstructed import closure,
not an independently replayed or byte-attested checkout. The closure base
was `cc4b1c4f40eb7a527091af6bd35452bd9ee9171a` with staged promotion and
repair overlays. PR #1282 landed at
`d622aa40ea34fa2def5b9ef361ca3fc12bc3674b`. The full closure's blob manifest,
exact overlay revision, and raw build/axiom/boundary logs are not supplied
in this documentation-only PR. In particular, 732 reused files are not
individually bound to the stated base. Do not infer a current-main clean
checkout build or a full-tree import-boundary pass from this receipt.

**Independent source-level review:** at main
`394b59687ad4de31c4ef6dbba7637c3247888197`, the repository pin is 4.33.0,
all eight Cogops imports are present in `fm/lean/Aleph.lean`, and the
following source declarations and audit commands match by name (including
`fin3_cases`). This is a static inventory, not axiom-output verification.

| Module | Theorem declarations | Distinct axiom print commands | Source blob SHA |
|---|---:|---:|---|
| RefineOrCreate | 27 | 27 | `aba98cff6ca7d88a023e8e8b091816725bd81111` |
| PricedRefinement | 20 | 20 | `be2383ad170c3a307c70b7ec0800cf74124011a5` |
| HandoffRetention | 34 | 34 | `2c8344fd76ec2c2a2bc9a7d0ec6b209a649b9046` |
| WarrantMandate | 20 | 20 | `580bcf84dcd0be0a902d9903c1d0004c177d4c25` |
| StoppingDisclosure | 31 | 31 | `0def5af009979b1353c2fbc3a8df4b685eede37b` |
| Darkening | 27 | 27 | `c278dfa99231fc9fd6efb82ce9c12f13dd0afebc` |
| LpBell | 42 | 42 | `23166d197fcdf086f99005f2f6ef20f6cdd5fe93` |
| CarrierTransport | 36 | 36 | `d9ade6e298ea86b7d9303ec05ea118bbfaa7ec47` |
| Total | 237 | 237 | |

Ledger independently checked: 152 contiguous IDs, 14 columns, zero malformed
rows, status groups 90 supplied-manuscript / 53 mixed / 9 kernel-tagged.
These are ledger classifications, not new proof checks. The control sum
339,156 is internally consistent; the reviewer did not execute controls.
The PR's pr-fast run 49179974331 failed Route and Development CI; both job
log requests returned 404. Cause of this particular run is unverified.
No code or authority changes in this follow-up.

**Remaining gate:** from an exact clean checkout, record full commit SHA,
toolchain, commands and exits, full closure blob manifest, raw logs and
hashes; run `cd fm/lean && lake build Aleph`, then run
`python3 fm/lean/Aleph/check_import_boundary.py` from repository root
and all eight controls. Keep other targets and 4.35.0 separate. Retain
historical metrics until this replay exists; do not overwrite them with
source inventory counts.

## Promotion pass (2026-12-13; author-reported)

Merge-main: update_pull_request_branch clean (expected head
785d2710 pinned; merge head d700a063). Main moved during
pass: Jeremy merged Pfp (000c184e) and Cogops pieces1-9
(ff1ddfa8) to main, head cc4b1c4f; branch contains cc4b1c4f,
promotion delta delivered as follow-up PR vs current main. Wiring: fm/lean/Aleph.lean +8 import
lines 155-162 after Pfp ChannelsFrontier (branch blob pre-edit identical
to main 9e68f2b3); no lakefile change. Consolidation: Handoff
profile_counting_bound alias deleted (34 thms), callers
qualified to Priced owner; RefineOrCreate Obstructed/Factors
now abbrevs of Aleph.Obstruction.O/Factors + owner import,
obstructed_blocks_factors wraps owner theorem (identity
verified Iff.rfl/rfl at main; Adequate/Refines/Joint verdicts
in PLACEMENT_MAP). Defects found by wiring: none in Cogops
(no collisions, no toolchain-only names; isolated-project
olean mismatch was harness artifact, owner chain recompiled
per toolchain, RefineOrCreate exit 0 both, sorryAx 0).
Build: isolated lake build 8 modules 10 jobs PASS Lean
4.33.0 and 4.35.0, 0 warnings; joint import PASS both;
co-import 8 Cogops + 10 Pfp + 5 Discovery-root (21-module
closure fetched at main) PASS both, warnings only in extra
modules. Promotion reported an axiom audit of 237 declarations (236 principal + 1 helper) on both toolchains: axiom-free 90,
propext 38, Quot 3, propext+Quot 22->20, Classical trio
84->86 (Darkening.joint_ban_local_not_global,
Stopping.public_price_attained gain choice on 4.35.0);
sorryAx 0. COG-P-01..03 repair (landed pre-merge): explicit
`#print axioms CarrierTransport.fin3_cases` (237 audit
commands = 237 decls; fin3_cases [propext]); ledger
COG-075/076/147/151/152 and README COG-145-152 corrected.
Aggregate compilation + boundary reported post-merge on
fetched closure tree (PO closure copy + staged Aleph.lean/
Cogops overlay; missing GenesisAtlas Ch01-04 + checker/
lakefiles fetched at base cc4b1c4f, no 429; staged
Aleph.lean = base + exactly 8 Cogops imports): closure
758 modules = 745 local + 13 core, 0 missing. lake build
Aleph PASS pinned Lean 4.33.0 clean .lake (747 jobs,
745/745 modules incl. root + 8 Cogops, 0 errors,
0 sorryAx, 66 warning lines 0 in Cogops; Cogops #print
axioms outputs exactly 237, per author; the earlier distribution
above is historical and raw outputs are not attached). Lean
4.35.0 aggregate FAIL pre-existing base only: 736/745
built, failures Aleph.0.3.1.0.0.MemoryRecall +
Aleph.0.3.4.0.0.LearnerRun (`recall` reserved in 4.35),
9 unbuilt incl. root; all 8 Cogops built, 0 Cogops
warnings. Import boundary CI invocation
(python fm/lean/Aleph/check_import_boundary.py) on closure
tree PASS exit 0: Checked 652 Aleph sources and 93 local
dependencies, 0 violations/unavailable. Fences: 732 PO
closure files not individually re-fetched at cc4b1c4f
(identity verified lakefile/toolchain/Aleph.lean/checker);
boundary scan is closure subset, not full repo; other
libs/defaultTargets not built. Controls rerun all 8 PASS
339,156 (338,947 finite-exhaustive/192 witness/17 sanity).
Ledger 152/14/0, IDs contiguous; verification supplied 90,
mixed 53, kernel 9, unchecked 0. Historical CI tree evidence:
omega_engine/ absent at the earlier main, pr-fast references it;
lib/workbench/zip.ts only at anomalon path; pre-existing,
disjoint from this diff. Totals: 236 principal + 1 helper
theorems. AuthorityEffect: None. Merge Jeremy's.

Historical receipts below (base cf80c893 era) retained.

Base: `main` `cf80c893245e0de65906f4d519d406d766444569`
(re-verified at remediation; reviewed head
`218585ba6fe1259becd8275456cc7a305178956e`, branch unmoved
before push). Additive under `fm/lean/Aleph/Discovery/Cogops/`
only. AuthorityEffect: None.


## Piece 9 (depth repair + fourth review)

Fetch: 209 serialized get_file_contents at base cf80c893, no
429 (one transient 503 retried). 67 rows: upgraded 31,
corrected 7, fenced 35. Skipped large/binary listing-only:
PDFs (090 sources, 200, 210), zips, transfer graph/map/claims
(1.6MB/2.4MB/321KB), darkening prompts 169-417KB, 160
disk-failure log, lean_verification.json 49364, findings.json
68817. Archived receipts not rerun; verifier COG-009 not run.

LggrVIII blob 2cc19f21 fully read (429590B, 6458 lines, 199
decls, no imports/sorry); TeachingInterface blob a01084ca;
Relation blob 27798fce owns CriterionRefines; Muse003 blob
e673f8d7 stays ANA-005. None compiled piece9 (statement-level).

Counts recomputed from files: theorems grep ^theorem 238 decls
incl. 1 helper fin3_cases = 237 principal (Refine27 Priced20
Handoff35 Warrant20 Stopping31 Darkening27 LpBell42 Carrier35
principal/36 decls). Controls all 8 suites rerun exit 0:
339,156 (priced146643 lp99947 warrant44077 stopping22068
handoff15941 refine6492 darkening2802 carrier1186).
Ledger 152 rows 14 cols 0 malformed IDs unique contiguous;
relationship discovery-local36 extends30 joins28 owned19
index13 not-ported-inst12 analytic6 empirical4 unverified3
refuted1; verification supplied89 mixed53 kernel9 unchecked0
(COG-009 now supplied). Discrepancies fixed: PLACEMENT 227
overclaim, COG-145 stale 19 tally; inventory_depth free-text
variants retained, labelled.

R4 remediation evidence: checkers reject review example +
18 unsupported-sense + 15 dimension + 14 type cases, <= both
ways, 9000 malformed fuzz 0 exceptions; carrier enumeration
0/1, 1/3, 1/3 lawful. Compile 8 modules x {4.33.0,4.35.0}
16/16 PASS no warnings; new axioms identical both toolchains;
pieces5-6 two footprints gain Classical.choice on 4.35.0.
CI: pre-existing at base (tree evidence pieces1-8), not
repaired, equivalence to re-establish at promotion.

## Piece 8 (carrier/transport + 080 residue)

Head before: `cc41f2d4` (20 files, +7,893 vs base `cf80c893`,
stage sync verified, PR mergeable_state unknown/unstable = CI
not conflict). Manuscripts 080/090 fetched at head `131ebb8b`,
blobs pinned in OWNER_RECOVERY piece 8; base identity
unverified (short-SHA ref unresolvable). No 429.
Owner recovery statement-level: factorization/joint/join-halves/
obstruction-transport/descent/fixtures owned (FiberWidth,
ObserverBridge, Refinement, RestrictionTransport,
TransformationDescent, WTFATA fixture-grade), cited not
rebuilt; Pfp PR #1276 + 003 PR #1278 diffed at patch state.
Residue `CarrierTransport.lean`: 24 theorems (+1 helper),
Init-only, no Mathlib/sorry/admit; compile PASS exit 0 no
warnings Lean 4.35.0 and repo-pinned 4.33.0, `#print axioms`
identical both: 15 axiom-free, 6 propext, 1 Quot.sound,
1 propext+Quot, 1 standard Classical trio (nonconstant-common
iff, Classical decide on Join). Candidate verdicts: adequacy
transport proved under both alignment squares + surjectivity;
nonsurjective / report-only / demand-only / injective-only
refuted minimal; Candidate 11 image-level refuted (restated),
corrected global-extension open; Candidate 7 rigid bridge
proved; Candidate 6 convergence NOT recomputed (round protocol
unpinned; refinement-chain bound controls only); Candidate 5
generalized. Controls `controls_carrier_transport.py`: 1,173
checks (1,159 finite-exhaustive, 12 witness, 2 sanity) PASS,
exact int, positive detection (nonsurj/one-square/misaligned/
acceptance-blocked fixtures fire; 080 counts 6/6, 84/120,
6/16, 90/196 recomputed over ordered nonconstant partition
pairs; join-total iff no nonconstant common invariant brute
Bool readout |S|=3,4). Totals: 226 theorems, 339,087 controls,
ledger 152 rows 14 cols 0 malformed (COG-069–081 component-
split/corrected, COG-152 built slice).
Fences: alignment squares+surjectivity supplied Terms;
syntactic/dimensional/gauge transport unmechanized; general
acceptance/operations criteria, collapse quantification,
full-lawfulness sender-insufficiency open; owner files read
statement-level not recompiled; canonical estate build not
established; CI inherited from base, current-head CI not
observed via connector. Queue: depth repair, promotion
(Jeremy's call).

## Piece 7 (LP/Bell recompute)

Owner recovery at main `49e1c47d` (OWNER_RECOVERY.md piece 7):
finite optima already owned in fm/lean, cited not rebuilt.
Residue `LpBell.lean`: 42 theorems, Init-only Rat, no Mathlib /
sorry / admit. Compile PASS exit 0 no warnings, Lean 4.35.0 and
repo-pinned 4.33.0; `#print axioms` all 42, identical output both
toolchains: 1 axiom-free (`pr_win_count_odd`), 41 standard
[propext, Classical.choice, Quot.sound] via grind/Rat, disclosed.
Kernel `decide` on Rat sums/equalities fails both toolchains
(normalization wf-recursion does not reduce; checked piece 7), so
concrete certificates discharge by `grind` hypotheses and the
exact Python checker; Bool checker soundness is generic.

Refuted en route: deterministic PR win count is 1 or 3, not
always 3 (a=(0,0), b=(1,0) wins once) — kernel + controls
distribution {1:8, 3:8}.

Controls `controls_lp_bell.py`: 99,891 checks (99,836
finite-exhaustive, 50 witness, 5 sanity) PASS, Python 3.12.3,
Fraction only. Exact two-phase Bland simplex + vertex enumeration
+ independent certificate/Farkas/ray checker (separate code
path); mutations rejected (perturbed x/y, suboptimal, zero/
negative/scaled dual, bogus/sign-flipped Farkas, zero ray,
ray without base, L=2 TV, perturbed PR cell); budget exhaustion
= refusal control; 100 seeded random LPs vertex-vs-simplex
agreement, all certificate-verified (28 optimal / 39 infeasible /
33 unbounded). Fixtures from manuscript definitions: classical
d=0, PR d=2/R=1/4, full-support d=4/5/R=1/10/S=14/5, boundary
d=1/25000000/R=1/200000000, triangle d=2, isotropic grid,
p*/5×5/3×3/cycle/envelope arithmetic, TV grid, minimax 112/143,
short-ray grid. Totals: 202 theorems, 337,914 controls, ledger
151 rows (supplied-manuscript 115→99, mixed 27→43, built 8).

Fences: owner statements recovered at main, not recompiled here;
manuscript estates not rerun (vendored Mathlib LFS absent);
strong duality/attainment, integral model, Tsirelson/POVM,
quantum realizability/unboundedness, real-parameter lines,
censuses supplied. Canonical estate build not established
(Cogops not in Aleph.lean/lakefile). PR base cf80c893, main moved
(~49e1c47d), mergeable_state unstable = CI failing, not conflict;
paths disjoint from merged sibling work. No merge/rebase.

## Piece 6 (darkening comparison classes 234–246)

- Head before piece 6: `5446be81` (16 files, +5,340/−0 vs base
  `cf80c893`), stage sync verified. Main has moved to `49e1c47d`
  (PR #1274 merged; FiberDescent/FiberWidth canonical at
  Discovery root, no `Discovery/Cogops/` on main). PR #1275
  mergeable_state `unstable` (CI failing, not conflict/dirty);
  additive Cogops paths do not intersect merged paths — checked
  against main Discovery listing. No rebase/merge of main
  (Jeremy's call).
- Owner recovery statement-level at main `49e1c47d` (22 serialized
  searches + 10 fetches, no 429; OWNER_RECOVERY piece 6):
  234–244 owned — InstitutionalCorrectionModel (234/235/237/238
  fixtures, Aleph LEDGER R6 PENDING), ObserverCompletion
  (239 panel iff/ban, 240 path/support, 241 marginals),
  InstitutionRecovery decodability, FiberDescent/FiberWidth
  monotonicity/exact side width (no panel ban, no path/union
  bill — not duplicates). Residue: 236 publication independence,
  234 three-case minimality (Rust search only), 235 grid counts
  (Rust/manuscript), 240 numeric union bill, 241 distributional
  extension, comparison-class flips. Manuscript fetches: slice A
  from main `49e1c47d` (ref pin failed; seeds match, base identity
  unverified), slice B at base `cf80c893`; no 429.
- `Darkening.lean` 27 thms, Init-only, exit 0 no warnings Lean
  4.35.0 and repo-pinned 4.33.0 (11 axiom-free, 1 propext,
  3 propext+Quot, 12 standard Classical trio via Classical
  recoverable count, disclosed; #print axioms in file).
- Controls `controls_darkening.py` 2,802 exact (2,781
  finite-exhaustive, 19 witness, 2 sanity), Python 3.12.3 exit 0:
  decoder-search vs fibre criterion, coarsening count
  monotonicity, windows, pins, legality families, bills,
  marginal weight grid, scorer ranking flips, grid arithmetic.
- Totals: 160 theorems, 238,023 controls. Ledger 150 rows,
  14 cols, 0 malformed; COG-117–124/128/129/140 component-split
  mixed, COG-150 built slice. Relationship: discovery-local 41,
  joins-owner 24, extends-owner 25, owned-duplicate 19,
  index-only 13, not-ported 23, unverified-lead 4, refuted 1.
- Class flips established: multiplicity (duplicate question
  counts twice), window (leaked coordinate breaks equality),
  pin (colliding digest accepts wrong band), ban (local legality
  ≠ legal panel), bill (path 2 / union 3 / occurrences 4;
  repeat identity union-invariant), marginal (support equal,
  weights flip marginal), denominator (128/288=4/9 vs 128/289),
  family (scorer ranking reverses on subfamily), publication
  (any count admits recovery 2 and 0).
- Fences: 235 grid enumeration supplied not recomputed (model
  unfetched); 240 general optimizer/six optima supplied solver
  contract; 245/246 supplied/not-ported; historical/causal
  darkening thesis not established; owner files read
  statement-level, not compiled here; canonical estate build
  not established; current-head CI not observed, prior failures
  inherited from base by tree evidence.

## Piece 5 (stopping/disclosure 223/233)

- Head before piece 5: `8239dcd1` (14 files, +4,266/−0 vs main
  `cf80c893`) — main-chat nonblocking-corrections commit landed
  after piece-4 head `d5188290` and regressed piece-4 doc
  updates (README/ledger/placement/verification at pieces 1–3
  state; WarrantMandate + controls intact). Stage was the
  superset; piece-5 push restores stage docs plus piece 5.
  Verified by fetching all 14 remote files at `8239dcd1` and
  diffing against stage before editing.
- Owner search: no stopping/ski-rental/regret/disclosure owner
  in Aleph/Math at statement level (OWNER_RECOVERY piece 5;
  DeclarationOwners zero rows; adjacent FiberMinimax /
  PricedObservation / JointReportStopping / LggrVIII cited).
- `StoppingDisclosure.lean` 31 thms, Init-only, exit 0 no
  warnings Lean 4.35.0 and repo-pinned 4.33.0 (4 axiom-free,
  2 propext, 6 propext+Quot, 19 standard Classical trio via
  grind/Rat — disclosed; no native_decide, no sorry/admit).
  Kernel: regret table, ski correspondence (d≤V) + boundary,
  deterministic worst 2, primal/dual 8/9, integer-mixture lower
  bound, public price min(H,V-1) lower+attained, H=1
  certificate, Rat disclosure upper/dual-lower/plateau/floor/
  breakpoint/value-bounds, V=3/V=2 values, unequal-rates.
- Controls `controls_stopping_disclosure.py` 22,068 exact
  (22,042 finite-exhaustive, 25 witness, 1 sanity), Python
  3.12.3 exit 0. General-H primal/dual certificates recomputed
  H=1..8, integer V≤12 (expected regret H·u^H every case);
  disclosure grid V=2..13, q twentieths + breakpoint, dual
  identity + policy-grid lower bounds; ski exhaustive.
- Totals: 133 theorems, 235,221 controls. Ledger 149 rows,
  14 cols, 0 malformed; COG-106/116 component-split mixed,
  COG-149 built slice. Relationship: discovery-local 41,
  joins-owner 24, extends-owner 23, owned-duplicate 20,
  index-only 13, not-ported 23, unverified-lead 4, refuted 1.
- Verdicts: 223 regret 2→8/9 recomputed + kernel-checked;
  general-H value finite-exhaustive in stated class, supplied
  beyond; 233 disclosure curve kernel-checked over Rat a≥1,
  real-V beyond Rat supplied, priority open; ski correspondence
  proved as additive-regret equality on restricted seasons,
  competitive ratio not claimed.
- Layer movement: Price/Optimization extended (time-indexed
  admitted actions vs clairvoyant comparator; information order
  priced: private 8/9 vs public 2; disclosure plateau).
  Handoff signal aspect bounded; durability still open.
- CI: current-head CI not observed via connector; prior
  import-boundary PASS, repo-wide failures inherited from base
  by tree evidence below; not fixed here. Canonical estate
  build not established (Cogops not wired into Aleph.lean).

## Piece 4 (warrant/mandate vs AuthIncompleteness) + concurrent corrections

- Head before piece 4: `37fd0f43` (12 files +3,503/−0, base
  `cf80c893`), re-verified unmoved. Concurrent nonblocking
  corrections were present in stage, not yet in head, and are
  included in this update: (i) `F = d ∘ m` factorization prose
  (already correct direction; pointwise form), (ii) panel
  identifier vs occurrence/multiplicity classes (§3 header +
  controls `[p,p]`; file-top class phrase added piece 4;
  necessity hypothesis is occurrence count, not exact converse
  under duplicates), (iii) counting consolidation single owner
  `Priced.profile_counting_bound`, Handoff imports PricedRefinement,
  alias retirement is promotion step, (iv) Classical
  distinguishing-context step removed via funext+decoder, axiom
  footprints unchanged (core counting lemma carries trio).
  Handoff controls 15,938 → 15,941; stale counts corrected.
- Owner diff: 242 transfer owned by `BenchmarkWarrant.lean`
  (withdrawn, not rebuilt); 150 gates manuscript-owned
  (restated as admission instance, fenced); Auth/LocalContact
  own fibre kernel, no counts/prices/admission predicate.
- `WarrantMandate.lean` 20 thms, Init-only, exit 0 no warnings
  Lean 4.35.0 and 4.33.0 (6 axiom-free, 9 propext, 2
  propext+Quot, 3 standard Classical trio). Controls
  `controls_warrant_mandate.py` 44,077 exact (44,061
  finite-exhaustive incl. lookup DP N≤6 and transfer-iff
  α=3, 15 witness, 1 sanity), Python 3.12.3 exit 0.
- Totals: 102 theorems (27+20+35+20), 213,153 controls.
  Ledger 148 rows, 14 cols, 0 malformed; mixed rows 14.
- Admission/Optimization: built local bounded. Who may admit,
  price correctness, execution/journal/alignment remain Terms.
  Canonical estate build not established (as before).
- CI: current-head CI not observed via connector; prior
  import-boundary PASS, repo-wide failures inherited from base
  by tree evidence below; not fixed here.

## Second-review remediation (COG-R2-01..05) — all legitimate, none refuted

- **R2-01 P1 reusable summaries — fixed.** Added
  `SummaryDecidesAll` (∀ independently selected future context),
  `FutureEquiv`, separation/obstruction, equal-summary⇒future-
  equiv, profile state + width lower bounds, profile sufficiency,
  reusable⇒assigned, assigned⇏reusable counterexample.
  `SummaryDecides` retained as assigned specialization.
  TransformationDescent `BehavioralEquiv` diffed statement-level
  (OWNER_RECOVERY): transformation-family contexts vs arbitrary
  context type; counting residue built, owner not duplicated.
- **R2-02 P1 chain majority — fixed.** Tautological
  `chain_two_sums_agree` removed; `chain_majority_correct`
  (majority = s^^t), `chain_clean_no_exceptional`,
  `chain_single_flip_exceptional` (exactly one exceptional =
  flipped desk) under explicit chain model. Entry
  indistinguishability retained. Controls: majority/exceptional
  per assignment/flip + two-flips-distinct-paths majority-wrong
  witness (model load-bearing).
- **R2-05 P1 ledger granularity — fixed.** Component fields
  added (kernel/finite/supplied/open); COG-104/105/109/112/115
  plus audited COG-039/111/132 now mixed status, components
  classified separately. 147 rows, 14 cols, 0 malformed (csv
  parse). Relationship counts unchanged; verification:
  supplied 134, mixed 8, built kernel/recomputed 4, unchecked 1.
- **R2-04 P2 Nat prices — fixed.** Docs corrected (nonempty
  Nat-priced family always has minimum; finite = effective
  search) + `nat_price_minimum_exists` proved core-only
  (bound induction; Classical trio via em, disclosed).
  Rat descending nonattainment retained.
- **R2-03 P2 side-code sufficiency — classification fixed,
  construction owed.** Necessity + conditional construction
  stated consistently (header, ledger COG-039/145, README,
  placement); `side_code_exists_imp_bound` packages necessity.
  General finite iff from bound alone NOT proved: enumeration
  of realized profiles + DecidableEq + decoder totality owed.
- **P2 counting consolidation — done.** Single owner
  `Priced.profile_counting_bound` (PricedRefinement) backs
  `side_bits_lower_bound` and, via import + alias, all Handoff
  §1 bounds; no second implementation.
  `ReportCapacity.fin_pigeonhole` + core Nodup subset own
  pigeonhole step (not reproved).
- **PR #1275 nonblocking findings (round 2).** (i)
  `summaryAll_equal_future_equiv` doc direction corrected:
  future profile factors through summary, `F = d ∘ m`.
  (ii) Panel §3 identifier vs occurrence/multiplicity classes
  documented; theorem covers identifier class (`Nodup` on
  differing identifiers); controls witness `[p,p]` split.
  (iii) Counting consolidated as above. (iv) Classical
  distinguishing-context extraction in
  `summaryAll_states_lower_bound` replaced by funext +
  `summaryAll_equal_future_equiv`; axiom footprints unchanged
  ([propext, Classical.choice, Quot.sound] before and after)
  because core `List.Nodup.length_le_of_subset` in the shared
  counting lemma already carries Classical.choice — the removed
  step was not its source. `panel_distance_survives` still uses
  `Classical.byContradiction` (core counting dependency,
  retained).
- **P2 integration — partial, honestly bounded.** Isolated
  `lake build` (3 Cogops roots, Lean 4.35.0) PASS; standalone
  compile PASS under both 4.35.0 and repo-pinned 4.33.0
  (`fm/lean/lean-toolchain`). Canonical estate build NOT
  established: Cogops not in `Aleph.lean` imports or lakefile
  roots; full estate not built. Promotion wiring owed.
- **Spine adopted** README/PLACEMENT: Difference/Obstruction/
  Adequacy/Refinement/Retention/Capacity/Price/Admission/
  Optimization/Handoff with status. Least-distinguishing ≠
  cheapest + monotone bridge unchanged.

## Run and passed (remediation head, staged)

- Lean 4.35.0, exit 0, no warnings, Init-only, no
  Mathlib/sorry/admit: `RefineOrCreate.lean` 27 thms (22
  axiom-free, 5 propext); `PricedRefinement.lean` 20 thms (10
  axiom-free, 5 propext, 5 standard Classical trio);
  `HandoffRetention.lean` 35 thms (18 axiom-free, 6 propext,
  5 propext+Quot, 6 standard Classical trio). Total 82 thms
  (was 68). Same files exit 0 under Lean 4.33.0.
- Python 3.12.3 controls exit 0: refine 6,492; priced 146,643;
  handoff 15,941 (15,920 finite-exhaustive, 18 witness,
  3 sanity; was 15,259 — SummaryDecidesAll brute decoder
  m≤4, chain majority/exceptional, two-flip witness added).
  Total 169,073 exact checks.
- CI: second-review run 49079694516 was in-progress at review
  (reviewer-supplied). Prior import-boundary PASS; repo-wide
  failures inherited from base by tree evidence below; not
  fixed here. Current-head CI not observed by this connector.

## Historical receipt (pieces 1–3, pre-remediation heads)

## Run and passed (piece 3, current staged head)

- Owner diff: 221/222/226/228/229/232 vs ContactHandoff /
  ReciprocalHandoff / CriterionRetention / LocalContactWarrant /
  AuthIncompleteness from piece-2 fetched digests (no refetch, no
  429). Verdict: no family duplicates an owner as stated; owners
  hold qualitative kernel only (no Nat count/width/distance/
  retry/chain/rank/inspection). See OWNER_RECOVERY.md piece-3
  update. TeachingInterface unchecked (fence).
- Lean 4.35.0 (`elan run leanprover/lean4:v4.35.0 lean
  HandoffRetention.lean`, exit 0, no warnings): 24 theorems +
  4 defs, Init-only, no Mathlib/sorry/admit. Axioms: 12
  axiom-free, 4 propext-only, 5 propext+Quot.sound, 3
  (`summary_states_lower_bound`, `summary_width_lower_bound`,
  `panel_distance_survives`) standard propext/Classical.choice/
  Quot.sound via core `List.Nodup.length_le_of_subset` /
  byContradiction — disclosed. Evidence: kernel-checked.
- Python 3.12.3 `controls_handoff_retention.py`: 15,259 exact
  checks (15,244 finite-exhaustive, 12 witness, 3 sanity), exit 0.
  Recomputes: 221 reachable widths 1,2,3,3 / 1,3,5,6, profile
  counts over 64 registers, common-license 4 vs mixed 5;
  226 C(n,k) + window sums n≤8, 15/4, 4/2, 11/4; 232 retry D+f
  adversary + all patterns D≤6,f≤4, D=0 boundary, six-word fixed
  panel 10 vs retry 6, k-cover formula vs brute force, panel
  distance criterion exhaustive, separating families ≤2 fail /
  3 singleton tests suffice; 222 all assignments/flips, majority
  locates desk, entry twins, fixed panels, two-flip/two-desk
  boundaries; 228 GF2 span iff determines (all panels ≤3, all
  targets), rank differences, erasure panels 2/4, adaptive 3;
  229 balanced capacity + exchange, seven-desk 7/4/3, strategy
  worst-case recursion, masked suffix counts.
- Paper-extraction check: 229 suffix formula corrected to
  max(0,k-j) (healthy j=k+1 needs 0; manuscript k-j assumes
  stopped j≤k); 221 common-license 4 assumes common summary
  before license known to encoder. Both marked in ledger.
- Ledger 146 → 147 rows (COG-147 built slice); COG-104/105/109/
  111/112/115 discovery-local → extends-owner, verification
  supplied → kernel-checked/recomputed-piece3. Relationship:
  discovery-local 45, extends-owner 18 (rest unchanged).

## Run and passed (piece 2 + remediation, current staged head)

- Lean 4.35.0 (`elan run leanprover/lean4:v4.35.0 lean <file>`,
  exit 0, no warnings):
  - `RefineOrCreate.lean`: 27 theorems + 7 defs/inductive,
    Init-only, no Mathlib/sorry/admit. Axioms: 22 axiom-free,
    5 propext-only, no Classical.choice.
  - `PricedRefinement.lean`: 17 theorems + 5 defs, Init-only.
    Axioms: 10 axiom-free, 5 propext-only, 2
    (`side_bits_lower_bound`, `three_bit_sum_needs_two_bits`)
    depend on standard `propext, Classical.choice, Quot.sound`
    via core `List.Nodup.length_le_of_subset` — disclosed, not
    hidden; no sorry/admit/unauthorized axioms.
  Evidence class: kernel-checked theorems.
- Python 3.12.3, exit 0 both:
  - `controls_refine_or_create.py`: 6,492 exact checks
    (6,466 finite-exhaustive, 24 witness, 2 sanity). Piece-1
    count 5,806 superseded: Fraction sanity removed (−1),
    carrier-map erasure + collapsing witness + constant-report
    bound added.
  - `controls_priced_refinement.py`: 146,643 exact checks
    (146,626 finite-exhaustive, 15 witness, 2 sanity), incl.
    brute-force 030 construction over 216 (X=3) + 256 (X=4)
    report/demand pairs. Scope: pairwise monotone-price checks
    dominate the exhaustive count; stated in-file.
- Fetch-repair: serialized throttled GitHub reads (listing +
  ledger/principal text per dir, ~4 s spacing), all 47 dirs
  120–248 + unnumbered, plus 239/246 main papers,
  `DeclarationOwners.tsv`, 5 G4 owner files. No 429. Ledger
  144 → 146 rows; supplied-via-index 41 → 0; unverified-lead
  48 → 4; corrections marked in-row (225, 160, 180, 097, 099).
- 248 provenance: manuscript blob
  `d46a210e605e1e8624573a7164555e3840cc614e` and
  `finite_witness.py` blob `3a7cbd227823adcddcc5e0772c84fdd626d3a4de`
  at base; `git hash-object` of local manuscript copy =
  `d46a210e…` (byte identity, not size match); manuscript also
  fetched via GitHub piece 2 with same SHA.

## Review remediation (REQUEST CHANGES on head 4f982ce5)

Verified each finding against staged code; all P1/P2 legitimate,
none refuted:

- **P1a dichotomy vs operational rules — fixed.** Renamed
  `dichotomy` → `adequacy_dichotomy` (+ carrier-map variant),
  docs state obstruction hypothesis unused / disjunctive adequacy.
  Added operational layer: `ResponseClass`/`classify`,
  `adequate_response_classification` (neither excluded, genuine
  change vs original), `neither_is_persistence`, retention
  corollaries. Ledger COG-132/133, README, placement updated;
  no canonical two-rule / S^n identification.
- **P1b carrier erasure — fixed.** `e` renamed carrier map;
  `carrier_map_erasure` (collapse forces identification, retention
  impossible), `adequacy_dichotomy_carrier_embedding` (injective
  hypothesis earns "embedding"). Controls: collapsing-map
  exhaustive + witness positive detection.
- **P1c price claims — fixed.** Price corollaries renamed
  structural necessities; "exactly one bit" → one Boolean
  coordinate suffices + constant-report lower-bound class;
  "exactly those distinctions"/half claims removed. Piece 2
  defines cost functionals + comparison classes explicitly.
- **P2 Fraction sanity — fixed.** Removed
  `Fraction(1,2)+Fraction(1,2)==1` and price-split reading;
  controls recounted (above). Same tautology removed from
  piece-2 controls.
- **P2 248 provenance — fixed.** Blob-SHA verification above.
- **P2 CI receipt — fixed, inheritance evidenced below.**
- **P2 owner declarations — fixed.** G4 owners +
  `DeclarationOwners.tsv` fetched statement-level
  (`OWNER_RECOVERY.md`); restatements fenced Discovery-local,
  no promotion language.
- **Architecture layers — adopted** in README/PLACEMENT_MAP
  with closed/partial/open status per layer.

## CI (Actions run 49075873735, reviewer-supplied; check-runs API
## returned 403 to this connector, so run detail is supplied)

Import boundary PASS, Vercel PASS. Fast gate / web / dev CI FAIL
on missing manifest/modules. Inheritance evidence at base
`cf80c893` (this PR is additive under `Discovery/Cogops/` only
and cannot delete/move these paths):
- `omega_engine/crates_rs/Cargo.toml`: absent on main
  (get_file_contents: path does not exist).
- `lib/workbench/zip.ts`: absent at that path on main; only
  match `anomalon/omega_engine_applications/anomalon_web/lib/workbench/zip.ts`.
- `openrouter_key_check` / `context_outcome.rs`: code search on
  main shows references to moved paths
  (`omega_engine_woland/infrastructure/providers/openrouter_key_check`,
  `code/rust/core/types/context_outcome.rs` vs
  `omega_types/src/context_outcome.rs` in the Moscow tree).
Verdict: failures inherited from base (missing/moved paths at
`cf80c893`), not introduced by this PR. Repo-wide CI not fixed
here (outside `Discovery/Cogops/` scope).

## Historical not run / owed (pre-promotion)

This list describes the earlier piece-stage state; see post-merge receipt
review above for current verification gates.

- Canonical Aleph estate `lake build` / import-boundary with
  Cogops wired in: not run / not wired (isolated lake + pinned
  compile PASS above; promotion step). General side-code iff
  enumeration construction owed (R2-03).
- Manuscript Lean/Python/Rust estates: not rerun; numbers supplied
  unless row says recomputed/kernel-checked. Vendored Mathlib
  (020/040) LFS absent.
- Subdirs/sources/receipts for partial rows unfetched (120–150,
  160–220, 247 applied papers, unnumbered audit dirs, 221–246
  code/lean4). `LggrVIII` statements names-only. Criterion order
  outside Aleph proper; placement owed.
- No merge; review/merge Jeremy's.
