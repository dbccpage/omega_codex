# Round P7B after the relocation: the fifteen unattempted levels

AuthorityEffect: None. This file records a round's outcome and open items
in the v2 layout. It grants nothing.

The round was built in the pre-relocation layout (branch
`claude/p7b-engine`) and ported here: the capabilities to
`tower_research/level_engine/engine/`, the payloads and adapters to
`tower_research/level_engine/payload/` and `adapters/`, the bindings and
records to `tower_evidence/level_engine/v2/`, the injections to
`omega_engine_operations/use_cases/level_engine/inject.py`, and the
frozen predictions, their reveal and the scoring beside this file.

The fifteen levels P6 left unattempted (024, 025, 026, 028, 034, 053, and the
apparatus levels 082, 084, 086, 090, 091, 093, 095, 096, 097) are built as
harness levels. Predictions were frozen by digest first
(`predictions/FROZEN_P7B.json`) and are scored in
`predictions/P7B_scoring.md`. None is blocked by an embargo item (including
the two added in round P7A), and none needs a carrier above 18 elements.

### Capabilities

- **Hosted texts.** An element may carry a text: printable ASCII of at most
  512 characters (`texts`, written `[element, "text"]`), one value kind per
  element, kept byte for byte through intake, the draft form, hosting and
  descent, and read only by decoded clauses, never by the grammar. Nine of
  the fifteen levels host names, contents or sources this way (053, 082, 084,
  086, 090, 091, 095, 096, 097). (I145.)
- **The textbook signature check.** `engine/exact/digest.signature_verifies`
  checks a signature over SHA-256 under a key `(n, e)`: `0 < s < n` and
  `s^e mod n` is the message's digest read as a natural, mod `n`. It only
  verifies. 082's positive was signed at authoring time with toy keys the
  receiving side publishes beside its checkers (`targets/fixtures.py`), and
  its restatement says so; a verification says nothing about
  unforgeability. (I146.)

Both stay COMPUTED: neither reaches the kernel.

### The harness levels

Each is posed in native words in `payload/<id>/`, hosted within 18 elements,
searched over the declared class (the empty response alone), certified by
replay, and replayed at R1 by its checker of record through
`bindings/adapters/L0NN.py`. Every checker clause is claimed at every level,
each bitten by a one-edit mutation. No Lean module was added this round, so E
is COMPUTED at every new level.

| level | challenge | native clauses | framing | the witness |
| --- | --- | --- | --- | --- |
| 024 | `recomputed_labels` | 19 of 20 | SC | a family over a four-stage order in which one stage has two below it; labels are down-sets recomputed from the restrictions; a two-valued label for a middle subfamily breaks the pullback |
| 025 | `formal_inverses` | 20 of 20 | SC | a finite category (3 objects, 8 arrows, 19 composites), a weak class closed under composition, three roofs; a roof inverting an arrow outside the class; answered natively (D) |
| 026 | `coloured_slots` | 19 of 22 | SC | a two-colour operation table truncated at arity 3 with its full table of 64 substitutions; an output substituted into a slot of another colour |
| 028 | `both_round_trips` | 22 of 27 | SC | two rational complexes, maps both ways and both homotopies; a one-sided inverse (the target round trip fails) |
| 034 | `weight_slopes` | 12 of 17 | SC | three outcome polynomials in two parameters at (1/2, 1/3), the information matrix diag(4, 9/4) recomputed with exact derivatives; a matrix with a negative direction |
| 053 | `paired_frames` | 15 of 21 | SC | two factor rows over Q(i) joined with the second factor slowest through a hosted exchange table; see below |
| 082 | `signed_chains` | 12 of 26 | AP | a three-key chain under a root the engine pins itself, scopes as texts, the artifact's digest recomputed, every signature verified; a digest with no signature |
| 084 | `rerun_calls` | 5 of 16 | AP | four calls to the four pinned tools, each rerun by the engine and its result digest recomputed; a guessed result |
| 086 | `grounded_traces` | 5 of 13 | AP | events with parents and evidence, witnesses as texts with digests; acyclicity carried by derivability over a hosted descent order; a circular dependency |
| 090 | `covered_clauses` | 9 of 17 | AP | a 63-character source split by the checker's declared splitter and word list (supplied data), spans by digest, one link or exception each; a quantified clause missing |
| 091 | `renamed_formulas` | 14 of 30 | AP | a renaming translation of a prenex formula, both evaluated on all 530 structures of the fragment (domains of 1 to 3); a quantifier swap that disagrees on the fragment |
| 093 | `compiled_branches` | 6 of 21 | AP | a loop-free source and a compiled stack program run with fuel on inputs covering both arms; a compiled branch that changes the outcome |
| 095 | `counted_runs` | 6 of 15 | AP | the two pinned sorts rerun and recounted on one input, logs by digest, the environment as texts; a speedup on an estimated basis |
| 096 | `counted_trials` | 4 of 10 | AP | five items sealed by digest, four trials, k = 3 of n = 4, the Chebyshev interval [1/4, 1] at alpha 1/4; a point estimate with no count |
| 097 | `killed_mutants` | 3 of 15 | AP | a base list, the pinned invariants and operators applied by the engine, the kill matrix recomputed; a surviving mutant |

"Native clauses" are the clauses carried by derivability, out of all the
level's clauses. Each adapter books its conventions in its loss rows (names
by place, list order by hosted index, a missing count written as null, and at
095 the fixed prefix of the checker's implementation tag, which the hygiene
scan keeps out of the hosted text).

**053's slot order now travels.** P5 and P6 left 053 open because the joined
table was keyed by the pair of slots, so the checker's reading and exchange
fields would have been the adapter's invention. Now every slot and joined
place carries its index as a hosted natural, factor order is the hosted
relation `before`, the reading the hosted relation `slowest`, and the exchange
table the hosted relation `exchange` over places. The engine computes the
product first-factor-slowest, carries it through the hosted table and
compares it with the joined row read by index. The adapter only sorts by
hosted indices. An extra fixture (`scrambled`) moves every factor, slot and
place to another element position; it is still accepted, and its adapted
checker input is identical to the positive's.

### Guards added this round

Injections I145 and I146 prove the two capabilities (texts dropped in descent;
any signature in range verifying). I147-I161 weaken the decisive clause of
each new level to the defect it exists to refuse (the v2 injector,
`omega_engine_operations/use_cases/level_engine/inject.py`). I97's
anchor moved with the descent line, which now keeps texts too.

## The replay under the v2 layout

All one hundred and eight records, the fifteen new ones among them, were
replayed at R1 (`EVIDENCE_ONLY` each) by the receiving side's `check_record`
before the relocation, at harness commit `233c1bfc` on branch
`claude/p7b-engine`, and that ledger computed `19L57G1+harness`: C = 67,
A = 19, D = 0 (and `19L57G1`: C = 20, A = 2, D = 0 with round P7A's
receipts). Pull request #100 later merged that branch into `main`, so those
receipts sit in the legacy `research/mssn_sn_tower/reach/`, which no gate
reads, and the old layout's files sit in the v1 archive by rename detection
(`ROUND_P7A.md` records both). They are not ported to the live receiving
side, for the reasons `ROUND_P7A.md` gives: v2 refuses new reach certification
(`REACH_V2_GENERATION_UNAVAILABLE`), and the historical receipt store is
immutable and pinned at 84 receipts. The v2 ledger therefore still computes
`19L57G1+harness`: C = 61, A = 10, D = 0.

In v2, every new level is built by the engine's own bootstrap, its active
records are regenerated byte for byte by the gate's `records` step, and its
adapted fixtures are checked against its checker by the tests
(`test_committed_adapters_agree_with_the_engine`); none of that is a
receiving-side receipt.

## Left open

| item | what stands in the way |
| --- | --- |
| E = LEAN at the fifteen new levels | a certificate module each; none was built |

## After main's integration

`bb3dcf79` moved these receipts into the historical store the reach gates
read (see `ROUND_P7A.md`). The v2 ledger now carries all fifteen levels and
computes `19L57G1+harness`: C = 67, A = 19, D = 0. The paragraph above
describes the state before that commit and is kept as written.
