# Crosswalk — observer-relative presentation non-identifiability (C1–C14)

AuthorityEffect: None. Current source contains 45 theorems and one canonical Obstruction import. See [README.md](README.md) for verification scope.

## Counterexample search on bridge claims (done before formalizing)

- **C3** (forward change ⇒ reverse change?): **Refuted both directions.**
  Forward change with constant reverse (`M0`), forward change with reverse
  change (`M1`), and reverse change with constant forward all exist in the
  16-model exhaustive space. Forward change settles neither reverse
  alternative. Formalized: `forward_change_settles_neither_reverse`,
  `reverse_change_does_not_entail_forward_change`.
- **C9:** Restriction preserves residual inclusion. Empty original evidence cannot be completed. For Nat costs, existence of a completing extension implies an attained minimum; a concrete pair has two distinct minima. A total relation collapses all nonempty residuals. Existence in a permitted extension family, uniqueness if required, and a justified quotient relation remain OPEN. An already identifiable class is completed by a no-op only if that no-op belongs to the family.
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
| C2 typed directed presentations, sampled contexts, constancy not certified | Partial: ObserverBridge two maps/one carrier, no contexts. Residue built: `DirectedPresentation`, `sampledForward` | Reported kernel-checked in owner closure: structure + `sampled_presentations_do_not_certify_constancy` | MODEL/DEF + finite countermodel pair |
| C3 forward ≠ does not entail reverse ≠ | Partial: consequence of owned schema, toggle form unowned | Kernel-checked: `forward_change_settles_neither_reverse` + converse | PROVED-FINITE |
| C4 `D_w` irreflexivity, resolution fence | Generic part owned: Obstruction `O_irrefl`, `relWitness_irrefl`. Parameterized procedure residue built: `WitnessProcedure`, `neWitness`, `trivialWitness` | Kernel-checked: `witness_not_distinguishes_self`, `trivialWitness_distinguishes_nothing`, `reported_distinction_witnessed` | MODEL + finite boundary |
| C5 finite non-identifiability | General schema owned 3× (CapabilityAdequacy `same_public_different_capability_no_decoder`; Mirror `mirror_non_identification`; ObserverBridge `kerLE_not_decidable_from_A_alone`); canonical `O`/`Factors` Obstruction. Exact directed instantiation residue built | Reported kernel-checked in owner closure: `transcript_agree`, `reverse_answer_disagree`, `schema_shape_instantiation` (hypotheses in CapabilityAdequacy shape), `no_decoder_from_transcript`, `no_decoder_over_uncoupled_class`. Canonical Obstruction imported and its closure reportedly compiled; other owners not co-imported | PROVED-FINITE (instantiation); canonical schema supplied by Obstruction |
| C6 scope fence | House headers carry analogues | Stated in module header; no theorem | FENCE |
| C7 residual `R(E_A;q)` + criterion | Partial: fiber-constancy content owned (CapabilityAdequacy `Adequate`, FiberDescent `factors_iff_fiberConstant`, Mirror `FiberConstant`); set-valued `R` + criterion residue built | Kernel-checked: `Residual`, `Identifiable`, `identifiable_iff` (nonempty + constant), two-value blocks, empty/singleton edges, `transcript_residual_not_identifiable`, witness-vs-exact boundary. Exhaustive Python: criterion over all 2^16 admissible subsets | DEF + PROVED (general, arbitrary types) |
| C8 `R` not obstruction/irreducible/metric | No owner; fence stands | Stated; irreducibility OPEN (needs permitted-extension family + non-separation proof) | FENCE + OPEN |
| C9 sharp min-cost completion | Partial: ObserverCompletion panel covering, Mirror pair criterion | Restriction, conditional Nat-cost minimum existence, and non-uniqueness countermodel proved; existence in a permitted family and justified quotient/uniqueness terms OPEN | CONDITIONAL + COUNTERMODEL + OPEN |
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
- Singleton admissible class ⇒ identifiable; a permitted no-op would complete.
- Incomplete witness ⇒ witness-identifiable without exact identifiability.
- Three reverse values ⇒ no one-bit receipt; constant receipt ⇒ pair not separated.
- Constant cost / total relation ⇒ C9 notions degenerate as above.

## Fences

- Obstruction is imported; its dependency closure was reportedly compiled in the previous repair. Other owner relationships are statement-level. Exact-tree aggregate build not independently verified here.
- Address `0.2.3.1.7` is a proposal; assignment semantics unverified.
- Controls location (`fm/lean/docs/observer-relative-nonidentifiability/`)
  is a proposal: no Aleph controls convention was recovered in slice 1.
- Nothing about any app's implementation, novelty, or product defect.
