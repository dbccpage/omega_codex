# Crosswalk — observer-relative presentation non-identifiability (C1–C14)

> **Repair note (PR #1458 docs repair, AuthorityEffect: None, nothing
> pushed by this repair).** Critical finding addressed in staging: this
> crosswalk was added at the repo root (`CROSSWALK.md`) by PR #1458
> (branch `arlo/observer-nonidentifiability`, head
> `1f2fe5c8717c9013ecb75a641709bd25d2b06554`; verified byte-identical
> to the local `stage/CROSSWALK.md`), and the staging receipt overwrote
> the repo-root `README.md`. Both documents are relocated to
> `fm/lean/docs/observer-relative-nonidentifiability/` (this file and
> the sibling `README.md` receipt). Repo-root `README.md` restoration
> (overwrite from `main`) and repo-root `CROSSWALK.md` deletion are
> ledgered in `repair_stage/DELETIONS_OWED.md` in the staging
> workspace. Theorem count (36) is as staged in slice 2; re-verify if
> sibling repairs change the module before pushing.

Slice-2 main pin `d54ac5a1afea9b48b35f5f01d1b70d388d4c21af`.
AuthorityEffect: None. Originally staged unpushed; subsequently pushed
as PR #1458 (see repair note above). New module:
`fm/lean/Aleph/0.2.3.1.7.ObserverRelativeNonidentifiability.lean`,
namespace `Aleph.Discovery.ObserverRelativeNonidentifiability`, 36 theorems,
standalone core-only (no imports), verified under Lean 4.33.0 and 4.35.0
(identical axiom output: 28 axiom-free, 8 `[propext]`, 0 `sorryAx`).

Relationship (to existing owners) and verification status are separate
columns throughout. "Owned" never means "verified here": owner modules were
read at statement level in slice 1 but not recompiled in this slice (their
dependencies — `FiniteDecoder`, `PrimitiveDifference`, `Reports`,
`Refinement`, `ReportFiberDescent`, … — were not fetched), so joint
co-import with owners is fenced, not claimed.

## Counterexample search on bridge claims (done before formalizing)

- **C3** (forward change ⇒ reverse change?): **Refuted both directions.**
  Forward change with constant reverse (`M0`), forward change with reverse
  change (`M1`), and reverse change with constant forward all exist in the
  16-model exhaustive space. Forward change settles neither reverse
  alternative. Formalized: `forward_change_settles_neither_reverse`,
  `reverse_change_does_not_entail_forward_change`.
- **C9 min-cost degenerates:** (i) constant cost ⇒ every completing
  extension is a minimum, minimum non-unique — "smallest" meaningless until
  cost separates; (ii) already-identifiable query ⇒ empty extension
  completes, minimum trivial; (iii) singleton admissible class ⇒ residual
  singleton, no receipt needed; (iv) empty admissible class (inconsistent
  evidence) ⇒ residual empty, `|R/∼| = 0 ≠ 1`, and restriction-only
  extensions can never complete — C9 needs a nonempty-class hypothesis,
  absent from the source statement; (v) total witness relation ⇒ quotient
  form vacuous on a two-value residual — relation must separate queried
  values and be an equivalence for the quotient to be defined; (vi) cost
  with no attainment (infinite family, infimum not attained) ⇒ no minimum
  need exist — needs finite family or `Nat` cost + nonempty completing set.
  (i)–(v) formalized as degenerate controls; (vi) recorded as missing Term.
  C9 sharp theorem: **OPEN**, missing Terms named in module §7.
- **C10 one-bit:** Fixed pair with distinct reverse predictions: one
  discriminating bit suffices (formalized). Universal form **refuted**:
  `FiberDescent.one_bit_side_insufficient` (no `Bool` side record repairs
  constant report on `Fin 3`, identity demand) — scope is exactly
  ≥3 distinguishable answers / nontrivial fiber; three-value reading
  formalized as `one_bit_cannot_separate_three`. Constant/misaligned
  receipt also fails (`constant_receipt_fails`; cf. Mirror
  `constant_extra_fails`, ObserverBridge `misaligned_channel_fails`).
- **C7 criterion edges:** Empty residual (empty admissible class) is not
  identifiable despite vacuous agreement — criterion needs nonemptiness
  (`identifiable_iff`, `empty_class_not_identifiable`). Unrealized query:
  reverse map is total, so with a nonempty class every query value is
  realized by some model; the only unrealized case is the empty class
  above. Two residual values that the witness cannot distinguish:
  witness-identifiable but not exactly identifiable
  (`witness_identifiable_not_exact`) — exact singleton vs quotient
  singleton must not be conflated. Singleton residual ⇒ witness-relative
  identifiability for every witness, by irreflexivity.

## Per-claim crosswalk

| Claim | Relationship to owners | Verification status (this slice) | Evidence class |
|---|---|---|---|
| C1 reported display | No owner (empirical) | Not formalized; not verified | REPORTED |
| C2 typed directed presentations, sampled contexts, constancy not certified | Partial: ObserverBridge two maps/one carrier, no contexts. Residue built: `DirectedPresentation`, `sampledForward` | Kernel-checked standalone: structure + `sampled_presentations_do_not_certify_constancy` | MODEL/DEF + finite countermodel pair |
| C3 forward ≠ does not entail reverse ≠ | Partial: consequence of owned schema, toggle form unowned | Kernel-checked: `forward_change_settles_neither_reverse` + converse | PROVED-FINITE |
| C4 `D_w` irreflexivity, resolution fence | Generic part owned: Obstruction `O_irrefl`, `relWitness_irrefl`. Parameterized procedure residue built: `WitnessProcedure`, `neWitness`, `trivialWitness` | Kernel-checked: `witness_not_distinguishes_self`, `trivialWitness_distinguishes_nothing`, `reported_distinction_witnessed` | MODEL + finite boundary |
| C5 finite non-identifiability | General schema owned 3× (CapabilityAdequacy `same_public_different_capability_no_decoder`; Mirror `mirror_non_identification`; ObserverBridge `kerLE_not_decidable_from_A_alone`); canonical `O`/`Factors` Obstruction. Exact directed instantiation residue built | Kernel-checked standalone: `transcript_agree`, `reverse_answer_disagree`, `schema_shape_instantiation` (hypotheses in CapabilityAdequacy shape), `no_decoder_from_transcript`, `no_decoder_over_uncoupled_class`. Owner modules not recompiled/co-imported (fenced) | PROVED-FINITE (instantiation); general schema supplied-by-owner, not reverified |
| C6 scope fence | House headers carry analogues | Stated in module header; no theorem | FENCE |
| C7 residual `R(E_A;q)` + criterion | Partial: fiber-constancy content owned (CapabilityAdequacy `Adequate`, FiberDescent `factors_iff_fiberConstant`, Mirror `FiberConstant`); set-valued `R` + criterion residue built | Kernel-checked: `Residual`, `Identifiable`, `identifiable_iff` (nonempty + constant), two-value blocks, empty/singleton edges, `transcript_residual_not_identifiable`, witness-vs-exact boundary. Exhaustive Python: criterion over all 2^16 admissible subsets | DEF + PROVED (general, arbitrary types) |
| C8 `R` not obstruction/irreducible/metric | No owner; fence stands | Stated; irreducibility OPEN (needs permitted-extension family + non-separation proof) | FENCE + OPEN |
| C9 sharp min-cost completion | Partial: ObserverCompletion panel covering, Mirror exact pair criterion owned; min-cost/quotient unowned | **OPEN.** Definition shape + degenerate controls only: `CompletionProblem`, `Completes`, `IsMinimumCompletion`, `empty_extension_completes_of_identifiable`, `constant_cost_every_completion_minimum`, `empty_after_no_completion`, `total_relation_trivializes`. Missing Terms: separating cost + attainment, extension family, separating equivalence, nonempty class | OPEN + finite degenerate controls |
| C10 fixed-pair one-bit; no universal minimum | Fixed pair owned (Mirror `extra_observation_completion`, `target_bit_extra_suffices`, `constant_extra_fails`); universal refuted by FiberDescent `one_bit_side_insufficient` | Kernel-checked instantiation: `one_bit_receipt_separates_pair`, `constant_receipt_fails`, `one_bit_cannot_separate_three` | PROVED-FINITE + FENCE |
| C11 experimental protocol | No owner (prescription) | Not formalized | PROTOCOL |
| C12 classification / LGGR reading | Ledger restates above; LGGR owners name-only, not fetched | Ledger only; product-defect reading OPEN (needs interpretation+contract+test) | Ledger + OPEN |
| C13 programme placement | None | Provenance only | Placement |
| C14 one-line anchor | As C5 | As C5 (`no_decoder_over_uncoupled_class` + coupling boundary `coupled_transcript_identifiable`: adding coupling flips verdict, so "without coupling law or receipt" is load-bearing) | PROVED-FINITE |

## Boundary checks summary

- Coupling added ⇒ identifiable on same transcript (`coupled_transcript_identifiable`,
  residual `{v}`; `M0_not_coupled`, `M1_coupled`). Python positive detection:
  uncoupled `NOT-IDENTIFIABLE` → coupled `IDENTIFIABLE`.
- Empty admissible class ⇒ residual empty, not identifiable, no completion.
- Singleton admissible class ⇒ identifiable, empty extension completes.
- Incomplete witness ⇒ witness-identifiable without exact identifiability.
- Three reverse values ⇒ no one-bit receipt; constant receipt ⇒ pair not separated.
- Constant cost / total relation ⇒ C9 notions degenerate as above.

## Fences

- No owner module recompiled or co-imported this slice; relationship to
  CapabilityAdequacy/Mirror/ObserverBridge/Obstruction/FiberDescent is
  statement-level (slice-1 reading), verification is standalone kernel check
  of the instantiation. Exact-tree aggregate build not run (aggregate staged
  as verbatim copy + one import line; see sibling
  `fm/lean/docs/observer-relative-nonidentifiability/README.md`).
- Address `0.2.3.1.7` is a proposal; assignment semantics unverified.
- Controls location (`fm/lean/docs/observer-relative-nonidentifiability/`)
  is a proposal: no Aleph controls convention was recovered in slice 1.
- Nothing about any app's implementation, novelty, or product defect.

## Repair addendum (2026-12-16, supersedes census above)

45 theorems, one import (`Aleph.«0.0.0.0.3.Obstruction»`). C7:
`WitnessIdentifiable` = nonempty ∧ `WitnessAgrees`; empty/inconsistent
evidence explicitly not witness-identifiable. C9: `CompletionProblem`
restricted to original admissible class; conditional Nat-cost minimum
existence proved, uniqueness refuted (two minima), sharp form still
OPEN for separating cost/equivalence and completing-extension
existence. Identity control removed. Both toolchains exit 0 in owner
closure; aggregate build CI-owed.
