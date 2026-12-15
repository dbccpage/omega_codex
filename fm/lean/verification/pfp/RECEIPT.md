# Verification receipt — Discovery/Pfp pieces 1, 1.1, 2, 3, 4, 5, 6

AuthorityEffect: None. Base `main`
`cf80c893245e0de65906f4d519d406d766444569` (verified still main
head and branch head `e2bb77e0` before this push; recheck before
merge). Branch `arlo/discovery-pfp-piece1`, PR #1276. Additive/
modifying only under `fm/lean/Aleph/Discovery/Pfp/`. No merge.

## Fetch-repair (piece 2, sequential, ≥4 s/call, no 429)

Fetched at base commit: pfp paper bodies 000–011, 018–021;
operads `paper.md`; non_pfp monographs 001–005, 009–016
(006–008 already cached); 014 `code/replay.py` + README;
`DeclarationOwners.tsv`; owner bodies TaskBoundReplay,
Compression, RelativeCompressionCompat, SummarySufficiency,
JointReports, IntegerCochains, CechToHolonomyBridge,
BinaryChannel; listings for non_pfp dirs, Education, Woland,
woland_v013, fm/lean, .github/workflows; lakefile.toml,
lean-toolchain, Aleph.lean, all 8 workflow files.
Ledger: 618 → 644 rows (26 added: 014 split 8, 017 Theorems
1–12, 018 contract, 020 identity correction, non006×2,
non007 deletion, non008 unbounded), 573 depth upgrades,
20 stub-ledger rows reclassified NOT_PORTED, corrections:
NON006 Prop 4.1 direction inverted in piece 1; PFP019-06 OPEN
(NOT_MEASURED), PFP019-08/09 NOT_PORTED (nonclaims); pfp018
depth mislabelled in piece 1. Remaining listing-only:
publication/tools (2 rows). Woland v013 bodies not fetched
(listing only); Education/Woland contents listing only.

## Piece 1.1 integrity corrections (review remediation)

- Ledger schema: canonical_claim_id (`<unit>:<source_claim_id>#<k>`,
  unique), source_claim_id verbatim, source_path, source_locator
  (line: 607 rows, unit-row: 42), source_commit, plus
  source_verification_status / formalization_status /
  formalization_relationship / lean_declaration / lean_module /
  verification_receipt. 644 → 649 rows after atomic split;
  649 unique canonical IDs (579 unique source IDs).
- Validator `controls/validate_claim_ledger.py`: PASS on repaired
  ledger (649 rows); --self-test PASS (duplicate-ID,
  missing-locator, and old-schema fixtures all correctly
  rejected); old piece-1 ledger correctly FAILs (header mismatch).
- PFP-SHAPE-01A split into 01A1–01A6; EXACT only for 01A1/01A2/
  01A4 (owner statements verified); 01A3/01A5/01A6 CONDITIONAL
  owner-recovery-required.
- Formalization mapping: AF-01→residual_not_auth EXACT,
  AF-02→no_residual_extractor EXACT (review guesses verified),
  PFP-SHAPE-01B→run_preserves et al. SPECIALIZATION,
  PFP-SHAPE-01C→host_acceptance_sound et al. PARTIAL,
  PFP013-SCOPE→checked_scope_sound et al. PARTIAL; 014 rows
  mapped at birth (EXACT ×6, SPECIALIZATION fuel).

## What was run

- Lean 4.35.0 (commit eb6cafb7), core-only, no Mathlib/sorry/
  admit/custom axioms. Note repo `fm/lean/lean-toolchain` pins
  v4.33.0; checks here are under 4.35.0 per Jeremy's upgrade.
  - `lean fm/lean/Aleph/Discovery/Pfp/ProposalFidelityCore.lean`
    → exit 0. 20 theorems (piece 1.1 added violatesOn_iff,
    clean_scan_iff_preserves, clean_scan_without_coverage,
    checked_scope_sound, receipt_acceptance_sound,
    no_authorization_decoder; tautological receipt_scope
    replaced by ScopedChecker). Axioms: 13 axiom-free, 7 propext
    (3 also Quot.sound), no Classical.choice/sorryAx.
  - Piece-2 module compiled against piece-1 olean
    (`lean -R fm/lean -o /tmp/pfp_build/.../ProposalFidelityCore.olean`,
    then `LEAN_PATH=/tmp/pfp_build lean .../ReentryScopeFuel.lean`)
    → exit 0. 27 theorems; 24 axiom-free, 3 propext
    (2 also Quot.sound).
  - Isolated lake build: temp project, lean_lib roots
    Aleph.Discovery.Pfp.{ProposalFidelityCore,ReentryScopeFuel},
    `lake build` (4.35.0) → Build completed successfully (4 jobs).
- Python 3.12.3 controls, counts by evidence class (piece-1
  headline 1,185 mixed classes and included tautologies
  `ck(True and not False)` etc.; removed/replaced piece 1.1):
  - `test_proposal_fidelity_core.py` → PASS 1,717
    (exhaustive 1,486 / oracle 216 / witness 11 / boundary 4).
  - `test_reentry_scope_fuel.py` → PASS 182,845
    (exhaustive 182,832 / witness 13; Fraction charges, no floats).
  - `validate_claim_ledger.py` + `--self-test` → PASS (above).
- Source replay rerun: 014 `code/replay.py` at base commit →
  PASS, 11 checks, provider_calls 0. No other 008 source suites
  rerun; operads witnesses (4.33.0-pinned) not rechecked.

## CI base-equivalence (P1d)

Workflows at base cf80c893 reference `omega_engine/crates_rs/
Cargo.toml` (pr-fast.yml:112, provider-contracts, release-
verification), but at cf80c893 `omega_engine/` does not exist
(tree resolves only `anomalon/omega_engine/` and
`code/rust/omega_engine/`; get_file_contents for the Cargo.toml
path fails not-exist at base). The missing-path CI failures are
therefore pre-existing at base and unrelated to this branch,
which touches only Discovery/Pfp. Combined-status API returned
403 (integration access), so run links could not be retrieved;
equivalence rests on base-tree path absence + workflow text at
base. Unrelated paths not repaired (out of scope).

## Not run / open obligations

- Aggregate lake build / import-boundary: **not run**. No full
  fm/lean checkout; `Aleph.lean` does not import Discovery/Pfp
  and lakefile has no Pfp root — wiring either is outside the
  additive-Pfp scope and is a promotion step. Isolated lake
  build above does not establish aggregate integration.
- Authorization import derivation from ProposalAdmissionBridge:
  fenced as promotion step; local proof + exact correspondence
  named.
- Representative construction / coarsest partition / minimum
  cardinality owner recovery owed (01A3/01A5/01A6).
- Task/witness identity mechanism for ScopedChecker: priced
  Term, queued with authority series.
- Promotion/merge/retirement are Jeremy's calls.

## Piece 3 (016 future-faithful compression)

Fetch: 016 directory listing + `code/replay.py` fetched
sequentially at base commit (not in piece-2 cache; no 429).
Source replay rerun: `python3 code/replay.py` → PASS, 11 checks,
`optimal_example_cost` 2, provider_calls 0. No other 008 suites
rerun.

Ledger: compound `pfp016:PFP016-QUOTIENT#1` retired into 17
atomic rows (Q-NEC, Q-SUF, WORD, BEST, COARSEST, SPLIT-BOUND,
CHAR, GENERALIZATION, CEX-COST, CEX-ENABLE, CHEAPEST, REPLAY,
HORIZON, CLASS, ADVERSARIAL, CONTEXT, NATIVE); 649 → 665 rows,
canonical IDs unique, validator PASS + `--self-test` PASS.
GENERALIZATION row settled at statement level (see
OWNER_RECOVERY.md): stability = totalised-action adequacy +
fibre-constant label/enablement/cost, strictly stronger than
Discovery adequacy. Piece-2 PLACEMENT relationship counts were
stale (CONDITIONAL 470 printed vs 473 in ledger); corrected in
piece 3 from the ledger itself.

Lean: `FutureFaithfulCompression.lean`, 44 theorems, core-only,
no Mathlib/sorry/admit/custom axioms, checked under Lean 4.35.0
(commit eb6cafb7) against the piece-1 olean, and in the isolated
lake build below. Axiom audit (all 44, `#print axioms`):
14 axiom-free, 6 propext-only, 4 propext+Quot.sound, 20
propext+Classical.choice+Quot.sound, no sorryAx. The
Classical.choice footprint rides in core `Rat` arithmetic lemmas
(e.g. `Rat.add_zero`, `Rat.natCast_add` themselves depend on
[propext, Classical.choice, Quot.sound] in Lean 4.35.0 core);
no choice principle is invoked by the proofs beyond those
lemmas. Headline prints are in the file.

Controls: `python3 controls/test_future_faithful_compression.py`
(Python 3.12.3) → PASS 11,598,514 checks by class (exhaustive
10,812,040 / oracle 786,434 / witness 30 / boundary 10;
`Fraction` costs, no floats). Exhaustive grid: all 3-state /
2-action tables, step choices {none,0,1,2}^6, costs {1,2}^6,
four rotating label/report patterns — stability iff quotient
descent, word preservation length ≤3, resolution-cost sets.
Oracle (declared subsample, every 4th table): pair-graph
future-indistinguishability vs splitting kernel; Dijkstra best
cost vs simple-path enumeration. Splitting split-bound checked
on the grid (≤2 = |X|−1); termination/`|X|−1` in general is a
priced counting Term (Compression/ObservationalAdequacy owners),
not Lean-proved. General cycle-erasure/simple-path optimum
likewise controls + source replay only; Lean proves the concrete
table and the positive self-loop lemma.

Isolated lake build: temp project, lean_lib roots
Aleph.Discovery.Pfp.{ProposalFidelityCore, ReentryScopeFuel,
FutureFaithfulCompression}, `lake build Aleph` (4.35.0) →
Build completed successfully (5 jobs). Aggregate lake build /
import-boundary still **not run** (same fence as pieces 1–2:
no full fm/lean checkout, Pfp not wired into Aleph.lean/lakefile,
repo toolchain pins 4.33.0 vs 4.35.0 checks).

Not established by piece 3: stochastic/adversarial (Appendix S)
faithfulness, native Source-25 bindings, physical observer,
bounded-context campaign effects (NOT_RUN), quotient-carrier
isomorphism without section data, profile as a finite quotient
(codomain is a Term; splitting computes it only conditional on
stabilization). Promotion/merge/retirement are Jeremy's calls.

## Piece 4 (015 + non004 gluing)

Fetch (sequential, ≥4 s/call, no 429): owner body
`fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean` (ANA005 Gluing per
DeclarationOwners), 015 directory + `code/` listings,
015 `code/replay.py`.  Source replay rerun:
`python3 code/replay.py` → PASS, 5 checks
(every_local_relation_nonempty,
incompatible_cycle_has_no_global_solution,
submitted_disagreement_refused, compatible_family_decoded,
two_original_solutions), provider_calls 0.  No non004 source
suite rerun (its code/lean4 trees not fetched; claims bound
only at the scalar finite-core level stated).

Ledger: compound `pfp015:PFP015-GLUE#1` retired into 6 atomic
rows (GLUE-EXIST, GLUE-UNIQUE, GLUE-BIJECT, GLUE-UNCOVERED,
CYCLE, CHECK); 14 non004 rows bound (C02/C03/C05/C06/C07/C08/
C09/C10/C11/C12/C17/C19/C23/C24); 665 → 670 rows, canonical IDs
unique, validator PASS + `--self-test` PASS.  Relationship:
CONDITIONAL 486, EXTERNAL 59, NOT_PORTED 48, OPEN 42,
COUNTEREXAMPLE 31, EXACT 3, GENERALIZATION 1.  Formalization:
kernel-checked 46 (EXACT 21 / SPECIALIZATION 9 / PARTIAL 16),
owned-external 3, none 621.

Lean: `Gluing.lean`, 53 theorems, core-only, no
Mathlib/sorry/admit/custom axioms, standalone (no Pfp imports),
checked under Lean 4.35.0 (commit eb6cafb7):
`lean fm/lean/Aleph/Discovery/Pfp/Gluing.lean` → exit 0, no
warnings.  Axiom audit (all 53, `#print axioms`): 13
axiom-free, 22 propext-only, 1 Quot.sound-only, 17
propext+Quot.sound, **no Classical.choice, no sorryAx** —
contrast piece 3, whose choice footprint rides in core `Rat`
lemmas; piece 4 uses `Int` scalars and computed list search,
and `List.eq_nil_iff_forall_not_mem` (choice-bearing in core)
was avoided in the checker proof.  Headline prints are in the
file.  Coherence verdict: selected-row pairwise agreement iff
gluing (no triple condition); relation-level pairwise
satisfiability does not imply global satisfiability (cycle);
restriction data needs triple flatness `K = 0`.

Controls: `python3 controls/test_gluing.py` (Python 3.12.3) →
PASS 1,073,126 checks by class (exhaustive 1,066,604 / oracle
6,501 / witness 12 / boundary 9; integers/`Fraction`, no
floats).  Exhaustive: all ordered families of ≤3 patches over
3 Boolean variables (64 patch types) against brute-force glue
enumeration and disagreement counting; scalar curvature
identities over declared integer grids.  Oracle: all 4,096
triples of edge relations on the 3-cycle by global enumeration
(268 pairwise-satisfiable but globally unsatisfiable — exact
count, printed by the control); Bell marginal extension by
scaled-integer weight enumeration (0 extensions).

Isolated lake build: temp project, lean_lib roots
Aleph.Discovery.Pfp.{ProposalFidelityCore, ReentryScopeFuel,
FutureFaithfulCompression, Gluing}, `lake build Aleph`
(4.35.0) → Build completed successfully (6 jobs).  Aggregate
lake build / import-boundary still **not run** (same fence as
pieces 1–3: no full fm/lean checkout, Pfp not wired into
Aleph.lean/lakefile, repo toolchain pins 4.33.0 vs 4.35.0
checks).

Not established by piece 4: Banach/contractive descent,
general finite-poset saturated-chain completion (diamond case
only), categorical presheaf interface, all-degree curved
algebra, LP duality / Bell `Γ = 0` criterion, gauge
rectification, metric/cyclotomic geometry, sheaf condition,
infinite covers, authority of the glued object, packet/
certificate protocol of 015 §4 beyond the disagreement
checker.  Promotion/merge/retirement are Jeremy's calls.

## Piece 5 (003 + 004 + non011 detectors/custody)

Fetch (sequential, ≥4 s/call, no 429): 003/004/non011
directory + `code/` + `code/tests/` listings;
`003/code/detector_lemmas.py`, `danger_gate.py`,
`tests/test_two_signals_one_detector.py`, `conftest.py`;
`004/code/packet_firewall_host.py`,
`tests/test_packet_firewall_host.py`;
`non011/code/mod_verification_limits_core.py`,
`proved_rows.py`, `reproduce_proved.py`,
`tests/test_proved_rows.py`. Paper/monograph bodies and owner
bodies were already in cache from fetch-repair/piece 1;
DetectorAdmissionLemmas and ReceiptAdmission re-read at
statement level from cache. Source suites rerun:
non011 `python3 reproduce_proved.py` → PASS (`ok: true`,
AVF-030-C11 complete coverage true, omitted coverage false,
counterexample class-constant/agrees/disagrees);
003 lemma tests → PASS 29 test cases via manual harness
(pytest not installed in this environment; stub `raises`/
`parametrize` only, test bodies unmodified);
004 packet-firewall tests → PASS 6 test cases, same manual
harness. Full package suites (003 host/demo tests, 004
native/Rust targets, non011 16k test file) not rerun —
fenced, claims bound only at the finite-core level stated.

Ledger: compounds P3-20 (Lemma A) retired into 3 atomic rows,
P3-21 (Lemma B) into 4, AVF-030-C11 into 2; 670 → 676 rows,
canonical IDs unique, validator PASS + `--self-test` PASS.
Relationship: CONDITIONAL 488, EXTERNAL 59, NOT_PORTED 48,
OPEN 42, COUNTEREXAMPLE 31, EXACT 7, GENERALIZATION 1.
Formalization: kernel-checked 64 (EXACT 23 / SPECIALIZATION
9 / PARTIAL 32), owned-external 12 (EXACT 7 / PARTIAL 5),
none 600. ScopedChecker identity binding settled (013 scope
row declarations extended): `BoundChecker` exact-identifier
equality, replay across task/witness/checker/scope refused;
identifier authenticity remains a priced Term.

Lean: `DetectorCustody.lean`, 47 theorems, core-only, no
Mathlib/sorry/admit/custom axioms, imports
`ProposalFidelityCore`, checked under Lean 4.35.0:
`lake env lean Aleph/Discovery/Pfp/DetectorCustody.lean`
(isolated project) → exit 0, no warnings. Axiom audit (all
47, `#print axioms`): 19 axiom-free, 25 propext-only, 3
propext+Quot.sound, **no Classical.choice, no sorryAx**.
Tamper classes: detected — artifact/scope substitution under
explicit digest-injectivity hypotheses, head-drop when next
predecessor ≠ anchor, reorder/drop/tamper concrete chain,
rehashed substitution under expected-artifact check, replay
across any bound identity field, each gate stage missing.
Undetectable in the finite model (countermodels proved) —
digest collision (constant H), colluding holder recomputing
digest, whole-chain re-anchoring (`rechain_valid`), subset
verification blindness, unbound receipt replay.

Controls: `python3 controls/test_detector_custody.py`
(Python 3.12.3) → PASS 10,694 checks by class (exhaustive
8,774 / oracle 1,898 / witness 19 / boundary 3; integers/
`Fraction`, no floats). Calibration counterexamples counted:
dropped-coverage 488, dropped-constancy 6,272 over the full
A/D/representative grid; covering representative subsets
exactly 27 (oracle recount); every single-field tamper of a
valid 2-link chain fires (24/24).

Isolated lake build: temp project, lean_lib roots
Aleph.Discovery.Pfp.{ProposalFidelityCore, ReentryScopeFuel,
FutureFaithfulCompression, Gluing, DetectorCustody},
`lake build Aleph` (4.35.0) → Build completed
successfully (7 jobs).
Aggregate lake build / import-boundary still **not run**
(same fence as pieces 1–4: Pfp not wired into
Aleph.lean/lakefile, repo toolchain pins 4.33.0 vs 4.35.0
checks).

Not established by piece 5: cryptographic unforgeability or
signature authenticity (supplied Bool stage), producer
authentication, object-capability non-constructibility
(priced Term), real-world identity, statistical error rates
or learned-detector accuracy, host/package implementation
conformance, liveness, authority. Promotion/merge/retirement
are Jeremy's calls.

## Piece 6 (non010 + non012–016 authority series)

Fetch (sequential, ≥4 s/call, no 429): non010/012/013/014/015/016
directory + `code/` + `lean4/` listings; core modules
`mod_authority_firewall_core.py`, 012 `proved_rows.py`,
013 `reproduce_proved.py`/`mod_authority_gap_core.py`/
`proved_rows.py`, `mod_finite_authority_core.py`,
`mod_representation_abundance_core.py`,
`mod_anomalon_boundary_core.py`. Monograph bodies and owner
bodies (AuthIncompleteness, ScopedAuthorization,
ProposalAdmissionBridge, ReceiptAdmission, DeclarationOwners)
were in cache and re-read at statement level. Source suites:
013 `python3 reproduce_proved.py` → PASS (`ok: true`,
hidden-bit NGD 1/2, unconditional-red NGD 1, backlog 7,
verified share 3/10, exactness-fraud refusals); 010/014/015/016
core modules import PASS (no standalone replay entry point);
012 `proved_rows.py` not rerun (imports `models.py`, not
fetched — fenced). Full package/test suites and source Lean
kernels (ResidualNonCreation, AuthorityDescent, AuthorityGap,
FiniteAuthority, Representation, FiniteBoundary) not rerun —
fenced, claims bound only at the finite-core level stated.

Ledger: compounds AF-20 retired into AF-20A/B, non012 C14 into
C14A/B/C; 676 → 679 rows, canonical IDs unique, validator PASS
+ `--self-test` PASS. Relationship: CONDITIONAL 491, EXTERNAL
59, NOT_PORTED 48, OPEN 42, COUNTEREXAMPLE 31, EXACT 7,
GENERALIZATION 1. Formalization: kernel-checked 97 (EXACT 30 /
SPECIALIZATION 9 / PARTIAL 58), owned-external 12 (EXACT 7 /
PARTIAL 5), none 570. AF-07/08/09 verdicts recorded in ledger
notes: all still OPEN with exact missing hypotheses (federation
adapter; MAJOR-3 coherence/bicategory; C4 verifier soundness).
Grant attenuation/revocation section binds no ledger row:
non010/012–016 bodies state no delegation/revocation calculus
(term searches in OWNER_RECOVERY piece-6 diffs).

Lean: `AuthorityFirewall.lean`, 70 theorems, core-only, no
Mathlib/sorry/admit/custom axioms, imports
`ProposalFidelityCore` + `DetectorCustody`, checked under Lean
4.35.0 (commit eb6cafb7) via isolated lake build below.
Axiom audit (all 70, `#print axioms`): 48 axiom-free, 19
propext-only, 3 propext+Quot.sound, **no Classical.choice, no
sorryAx**. Coverage: escalation refused by bound scope-subset
checker, unbound delegation undetectable (same child, attenuated
vs escalated parent), impersonation refused (holder mismatch /
report does not determine holder), revoked grant authorizes
nothing now, valid-at-issue ≠ valid-now, expired/budget/empty-
scope authorize nothing, attenuation transitive and cycle scope
equality, conjunction intersection vs disjunction union
escalation. Several boundary theorems are definitional/policy
extractions exactly as the sources fence them (non016 C2,
non014 necessity) and are labelled as such.

Controls: `python3 controls/test_authority_firewall.py`
(Python 3.12.3) → PASS 3,948 checks by class (exhaustive 3,152
/ oracle 769 / witness 13 / boundary 14; integers/`Fraction`,
no floats). Exhaustive: 7/8-guard conjunctions, refusal
pipeline positions, NGD trial lists length ≤3, selector
families, ten roles, grant scopes over 3 actions; oracle:
descent adjunction/exactness over X=3/Y=2 all q/A/B, scope
subset, grant intersection/union.

Isolated lake build: temp project, lean_lib roots
Aleph.Discovery.Pfp.{ProposalFidelityCore, ReentryScopeFuel,
FutureFaithfulCompression, Gluing, DetectorCustody,
AuthorityFirewall}, `lake build Aleph` (4.35.0) → Build
completed successfully (8 jobs).
Aggregate lake build / import-boundary still **not run**
(same fence as pieces 1–5: Pfp not wired into
Aleph.lean/lakefile, repo toolchain pins 4.33.0 vs 4.35.0
checks).

Not established by piece 6: guard/replay truth, detector
adequacy, exhaustion/evidence-ceiling certificates, federation
adapter (AF-07), MAJOR-3 coherence (AF-08), C4 verifier
soundness (AF-09), dependent Auth(p) registry issuance,
probabilistic NGD beyond finite counts, gate-minimality
counterfeit catalog (PL-027-1), physical authority, family
exhaustiveness, metaphysical role necessity, signature/
identifier authenticity, legal authority, or any source-paper
delegation/revocation claim. Promotion/merge/retirement are
Jeremy's calls.

## Piece 7 (finite obstruction pfp001/002 + non001–003/009)

Base note: branch base remains `cf80c893`; main has since moved
(PR #1274 merged, FiberDescent/FiberWidth canonical).  No rebase
(per instruction); additive Pfp folder only.  Rebase/promotion
are Jeremy's calls.

Fetch (sequential, ≥4 s/call, no 429): pfp001 code/ + code/tests/
listings; `test_manuscript_witnesses.py`, `certificate_gate.py`,
`symbol_game_governor.py`, `demo1_holonomy.py`.  Paper/monograph
bodies and owner bodies were in cache and re-read.  Source suites
rerun: manuscript witness tests (triangle certificate + rational
descent) PASS via manual harness (pytest not installed; test
bodies unmodified, capsys test replaced by direct demo run);
`demo1_holonomy.run_demo1()` PASS 16/16.  Other source suites
(Rust solver, non001/non002/non009 pytest, Fock) not rerun —
fenced; Fock counts and caps stay supplied.

Ledger: 679 rows (no split; compounds bound PARTIAL with fences
in notes), canonical IDs unique, validator PASS + `--self-test`
PASS.  Relationship: CONDITIONAL 477, EXTERNAL 62, NOT_PORTED
59, OPEN 40, COUNTEREXAMPLE 33, EXACT 7, GENERALIZATION 1.
Formalization: kernel-checked 131 (EXACT 30 / SPECIALIZATION
11 / PARTIAL 90), owned-external 12, none 536; 34 rows newly
kernel-checked.  Corrections: non002 C5 OPEN→COUNTEREXAMPLE
(refuted at source), C8/C9 withdrawn→NOT_PORTED, C11→EXTERNAL,
C15→COUNTEREXAMPLE, pfp001-05/002-03/002-12→EXTERNAL,
implementation rows→NOT_PORTED.  Values recomputed: triangle
6/3/3, exactness control Φ=0, budget 010 at index 2 suffix
[2,8), Φ=1 tolerance cycle, Φ=0 path.  Supplied, not
recomputed: Fock 192=96+96 / W*=e^-1/384, enumeration caps
100,000, Bell product defect 3/2, LP optima beyond certificates.

Lean: `FiniteObstruction.lean`, 55 theorems, core-only, no
Mathlib/sorry/admit/custom axioms, standalone, checked under
Lean 4.35.0.  Axiom audit (all 55, `#print axioms`): 16
axiom-free, 6 propext-only, 33 propext+Quot.sound, **no
Classical.choice, no sorryAx** (scaled integers; `simp at
hlen` length-mismatch steps replaced by `cases hlen`, the
choice source).  Zero-iff verdict: attained `IsPhi 0` iff
exact under positive weights, both directions; infimum
attainment and strong duality EXTERNAL.  Φ vs curvature K /
Bell / FiberWidth: distinct invariants, countermodels in
module; no storage bound from Φ.

Controls: `python3 controls/test_finite_obstruction.py`
(Python 3.12.3) → PASS 671,582 checks by class (exhaustive
626,734 / oracle 44,780 / witness 57 / boundary 11; integers/
`Fraction`, no floats).  Exhaustive: weak duality over all
triangle reports/weights/circulations/potentials, 4-cycle
formula construction; oracle: brute-force Φ vs cycle formula
(all triangles reports [-2,2] weights [1,3]), gauge existence
vs parity (triangle/square), side-width enumeration, rational
scaling.  Positive detection: Φ=3 triangle, Φ=1 tolerance
cycle, odd gauge triangle/self-loop all fire.

Isolated lake build: temp project, lean_lib roots the seven
Pfp modules, `lake build Aleph` (4.35.0) → Build completed
successfully (9 jobs).  Aggregate lake build / import-boundary
still **not run** (Pfp not wired into Aleph.lean/lakefile,
repo toolchain pins 4.33.0 vs 4.35.0 checks; base stale, above).

Not established by piece 7: LP attainment/strong duality/
basic-solution sparsity, analytic Lp/Schatten/spectral/
thermal/Fock claims, general graph signed-gauge sufficiency,
DetectorAdequacy (PL-014-2), storage/width bounds from Φ,
authority of any certificate.  Promotion/merge/retirement
are Jeremy's calls.

Piece-7 inventory reconciliation (child inventories read after
first push): locator repairs L1C-TG line:22, OBL-1 line:96,
OBL-1a-opt line:98, non009 C12 line:46, C14 line:48; non009
C14 OPEN→NOT_PORTED (withdrawn implementation registry).
non003 C10 / non009 C10a keep COUNTEREXAMPLE as negative-
boundary claims (proven non-implication / non-derivability),
reviewed not silent. Compound rows remain bound PARTIAL with
fences rather than split — explicit fence, split owed if
review requires. Sign conventions differ across sources
(r=ω+d₀f vs ω−d₀s); module uses report−potential throughout.
Section defect I(s)=‖d₀s‖₁ (non002 Thm 2.1) is not Φ and is
not formalized as obstruction. Non009 worked Γ=0 requires a
declared d₁ annihilating ω₁; module binds Φ=1 only.


## Piece 8 — diagnostics non006–008

Fetch (sequential, no 429): non006–008 code/ + lean4/ listings;
three source core modules.  Bodies in cache, re-read full.
NON006 Prop 4.1 direction re-verified line 138: SAME decision
(corrected direction confirmed).  Source rerun: three cores
import PASS (sys.modules registration); `compute_r_epsilon`
(1/4000,1/2000,1/1000) = (0, SUB_EPSILON_FLAT),
`compute_r_exact` = 2, `compute_phi1_cycle_graph` (1,0,0) = 1
recomputed.  Full source pytest/Lean suites not rerun — fenced.

Ledger: 679 → 700 rows; 8 compound/headline rows retired into
29 atomic rows (non006 x15, non007 x7, non008 x7), canonical
IDs unique, validator PASS + --self-test PASS.  Relationship:
CONDITIONAL 491, EXTERNAL 62, NOT_PORTED 59, COUNTEREXAMPLE
40, OPEN 40, EXACT 7, GENERALIZATION 1.  Formalization:
kernel-checked 158, owned-external 13, none 529.
Values recomputed: eps-ratio example, triangle Phi=1 local-
global, ranking example, transfer norms 2->1.  Supplied/
unchecked: analytic operator norm, attainment, LP/float
claims.

Lean: `Diagnostics.lean`, 60 theorems, core-only, standalone,
Lean 4.35.0 (`lean Diagnostics.lean` exit 0; two deprecation
warnings dif_pos/dif_neg).  Axiom audit all 60: 37 axiom-free,
14 propext-only, 9 propext+Quot.sound, no Classical.choice,
no sorryAx.  Controls: `python3 controls/test_diagnostics.py`
(Python 3.12.3) PASS 20,628 by class (exhaustive 16,115 /
oracle 4,479 / witness 29 / boundary 5; integers/Fraction).
Positive detection: eps masking, deletion passes, local-global
Phi=1, unobserved blindness, transfer.

Not established by piece 8: statistical classifier diagnostics
(sensitivity/specificity/PPV/base-rate — not stated in
sources), real attainment/compactness, induced operator norm
value, LP duality, float-interface correctness, convergence/
termination of selection, feasibility/authority of selected
proposals, general graph cycle-basis sufficiency beyond
triangle/path forms.  Aggregate lake/import-boundary not run
(Pfp unwired, promotion step; base cf80c893 stale, no rebase).
Isolated lake build: temp project, lean_lib roots eight Pfp
modules, `lake build Aleph` (4.35.0) Build completed
successfully (10 jobs).

## Piece 9 — operadic interface (018 + operads paper)

Licence gate first (file-level table in OWNER_RECOVERY.md):
018 package CC BY 4.0 text, no LICENSE-CODE in package
(collection README discrepancy recorded); operads folder no
licence file; prototype subcolours.rs no header/manifest and
paper-cited experiments/pfp/operads/ absent at base; Moscow
crate PolyForm-Noncommercial-1.0.0 verified in Cargo.toml;
woland_v013 MIT OR Apache-2.0 verified; root Apache-2.0.
No source code/text copied; module written from scratch.
Source suites NOT rerun (prototype licence unspecified, Moscow
PolyForm + workspace deps); OP-18 witnesses 4.33.0-pinned per
operads Terms, not rechecked under 4.35.0 — labelled, not
promoted.

Lean: `OperadicInterface.lean`, 57 theorems, core-only,
imports ProposalFidelityCore, Lean 4.35.0
(`lake env lean Aleph/Discovery/Pfp/OperadicInterface.lean`
in isolated project, exit 0, no warnings).  Axiom audit all
57: 38 axiom-free, 14 propext-only, 5 propext+Quot.sound,
no Classical.choice, no sorryAx.  Controls:
`python3 controls/test_operadic_interface.py` (Python 3.12.3)
PASS 102,012 by class (exhaustive 84,698 / oracle 17,295 /
witness 7 / boundary 12; integers/Fraction, no floats).
Oracle includes sequential signature-plugging associativity on
the declared grid (Lean proves unary-match transitivity and
quotient-not-strict; full tree associativity OP-06/OP-07 stays
EXTERNAL).  Positive detection: swap, facet order, slice
escape, unexecuted admission, trace reorder, control
regression.

Ledger: 700 → 705 rows; PFP018-CONTRACT retired into 6 atomic
rows; 10 operads rows + 5 018 rows newly kernel-checked
PARTIAL (173 total); validator PASS + --self-test PASS.
Aggregate lake/import-boundary not run (Pfp unwired, promotion
step; base cf80c893 stale, no rebase).


## Piece 10 — channels/frontier/workflow (017/020/021) + queue closer

Depth closure: publication listing (15 entries) and tools
listing (9 files) fetched sequentially via GitHub connector
(no 429); 017/020/021 bodies already in cache from fetch-repair.
DeclarationOwners.tsv (1,757 declarations): channel/workflow/
frontier/attention/logit/provenance all 0 hits — no owner.
Licence: no new source copied; 020/021 empirical/provider
claims NOT_PORTED, matrix claims EXTERNAL.

Lean: `ChannelsFrontier.lean`, 44 theorems, core-only,
standalone, Lean 4.35.0 exit 0.  Axiom audit all 44: 29
axiom-free, 11 propext-only, 2 Quot.sound-only, 2
propext+Quot.sound, no Classical.choice, no sorryAx.
Controls: `python3 controls/test_channels_frontier.py`
PASS 980 by class (exhaustive 760 / oracle 184 / witness 12 /
boundary 24).  Positive detection: metadata leak, non-inverse
prefix, skip/reorder refusal.  Ledger 705 → 708 rows
(WF35/WF49/WF24-49 atomic rows added; 10 rows newly
kernel-checked, 183 total); validator PASS + self-test PASS.
Isolated lake build all ten Pfp modules: `lake build Aleph`
(4.35.0) Build completed successfully (12 jobs).  Aggregate
lake/import-boundary still not run (Pfp unwired, promotion
step; base cf80c893 stale, no rebase; repo pins 4.33.0).

Final totals (recomputed piece 10): ledger 708 rows,
relationship CONDITIONAL 488 / EXTERNAL 66 / NOT_PORTED 65 /
OPEN 41 / COUNTEREXAMPLE 40 / EXACT 7 / GENERALIZATION 1;
formalization kernel-checked 183, owned-external 13, none 512;
477 theorems across ten modules (249 axiom-free, 121
propext-only, 3 Quot-only, 81 propext+Quot, 23 with
Classical.choice all in piece 3 via Rat; totals corrected
in wiring pass, see below); controls
13,666,046 by class across pieces 1–10.  Complete unit
disposition table and promotion options in PLACEMENT.md.
Queue exhausted except open carried items listed there.

## Wiring pass — rebase onto current main + Aleph aggregate wiring

Authorized by Jeremy 2026-12-13. Method: GitHub
`update_pull_request_branch` merged current main into
`arlo/discovery-pfp-piece1` (head 579f486e -> b7bfe132,
base cf80c893 -> 6205e723, clean, still 26 files +11,427
before wiring). Conflict surface: main added
Discovery/FiberDescent, FiberWidth, ProjectionObstruction/
and Aleph.lean imports for them; no Pfp path/name overlap
(search_code Discovery.Pfp / ProposalFidelityCore: 0 hits
on main). Toolchain pin unchanged: leanprover/lean4:v4.33.0.

Wiring diff outside Discovery/Pfp/: exactly 10 import lines
in fm/lean/Aleph.lean after Aleph.Discovery.FiberWidth
(lines 145-154, one per Pfp module). No lakefile change:
[[lean_lib]] Aleph has srcDir="." roots=["Aleph"], so
Aleph.lean imports are the aggregate mechanism (416 imports
before, 426 after). Modules stay Discovery/Pfp annex;
promotion homes remain Jeremy's call.

Wiring-caused breakage found and fixed (statement-preserving):
1. OperadicInterface used 4.35-only lemma names
   (dite_eq_left/right, ite_eq_left/right, 18 occurrences,
   proof scripts only): renamed to dif_pos/dif_neg/if_pos/
   if_neg, matching Diagnostics usage. Builds under both
   toolchains (4.35 deprecation warnings only).
2. Intra-Pfp name collisions blocked joint import:
   Aleph.Discovery.Pfp.Packet (ProposalFidelityCore +
   ChannelsFrontier) and .Edge (FiniteObstruction +
   ChannelsFrontier). ChannelsFrontier renamed
   Packet -> ChannelPacket, Edge -> WorkflowEdge.
   No ledger declaration references affected.

Aggregate verification (local, isolated closure — no full
checkout available, private repo):
- Isolated lake build, ten Pfp modules, Lean 4.33.0 (pin):
  Build completed successfully (12 jobs). Same 4.35.0.
- Joint import of all ten modules (the Aleph.lean import
  block): OK under both toolchains. This is the exact
  failure mode the renames fixed.
- Axiom audit, all 477 theorems, both toolchains:
  footprints identical per theorem, sorryAx 0. Totals
  recomputed 249 axiom-free / 121 propext-only / 3
  Quot-only / 81 propext+Quot / 23 +Classical.choice
  (all FutureFaithfulCompression). This corrects piece-10
  totals (251/124/3/79/20), which were also internally
  inconsistent with per-piece audits; eight modules matched
  per-piece claims, ProposalFidelityCore and
  FutureFaithfulCompression did not.
- Ledger validator PASS (708 rows) + --self-test PASS.
- Fast controls rerun PASS with claimed counts:
  channels_frontier 980, detector_custody 10,694,
  authority_firewall 3,948, diagnostics 20,628,
  proposal_fidelity_core 1,717. Multi-million exhaustive
  suites not rerun in this pass.
- Full fm/lean aggregate `lake build Aleph` (426 imports)
  and local check_import_boundary.py NOT run: both need
  the full tracked tree (checker uses git ls-files);
  no checkout available. CI pr-fast route job runs
  check_import_boundary.py on fm/lean diffs — CI result
  on the wiring head is the aggregate boundary evidence;
  see PR checks. Pre-existing unrelated CI failures
  (omega_engine/ paths) were established at old base;
  re-establish against new main if CI red.

## Review remediation — PR #1276 REQUEST CHANGES (head 703b541a)

All findings verified against source before fixing; none
refuted.  No mathematical scope expansion.

- P1 disposition (OperadicInterface): was vacuous-truth /
  regression-precedence defective ([false,true]/[] and
  [false,true]/[true] gave repaired; [true,true]/[true,false]
  gave noRepairNeeded).  Now identity-bound: CheckOutcome
  (id, pass); empty, duplicate-id, or identity mismatch
  (missing/extra/reordered) refused; regression precedence
  general theorem.  +9 theorems (66 total).  Controls
  malformed-input boundary cases added; operadic controls
  102,012 -> 102,085 by class.
- P1 validator: raw field count validated before dict
  construction (excess truncated / short KeyError defects
  removed); canonical ID construction unit:source#k ordinal
  enforced; formalization consistency both directions.
  Self-tests now: duplicate, missing-locator, old-schema,
  excess-column, missing-column, incorrect-ordinal,
  inconsistent-formalization, unformalized-with-declaration;
  PASS on current 708-row ledger (data was already correct).
- P2 R-03 ChannelsFrontier: vacuous admission_supplies_channel
  removed; explicit registry, declared != registered !=
  executed, empty registry admits nothing, both separations
  witnessed.  44 -> 49 theorems.  Controls 980 -> 996.
- P2 R-04/R-05 AuthorityFirewall: grant identity structural
  equality limitation (permuted scope same actions, not
  revoked) and per-action budget non-cumulativity, each with
  theorem + control; documentation fences; no redesign.
  70 -> 72 theorems.  Controls 3,948 -> 3,952.
- P2 R-06 aggregate: CI Aleph import-boundary independently
  verified PASS on wiring head (review, run 49092350113).
  Full lake build Aleph still NOT established (no full
  checkout); fenced, not claimed.
- P3 cross-PR consolidation note prepared in PLACEMENT.md;
  not executed.

Verification: all ten modules rebuilt + joint import PASS
under Lean 4.33.0 (pin) and 4.35.0; axiom audit all 493
theorems both toolchains identical: 259 axiom-free, 127
propext-only, 3 Quot-only, 81 propext+Quot, 23
+Classical.choice (all FutureFaithfulCompression via Rat),
sorryAx 0.  Controls total 13,666,139 by class.  Ledger
708 rows unchanged in count; PFP018-EXAMPLE binding updated
to identity-bound disposition declarations.
