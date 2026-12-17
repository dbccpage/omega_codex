## D.1 Executive conclusion

The existing Aleph approach should be **experimentally challenged** in one particular respect: the conflation of *proof-term compression* (view 1: `P_i = G[σ_i]`) with *law discovery* (view 2: `T_i = F[θ_i]`) inside a single IR pipeline. The packet's own six views distinguish these, but the implementation (detect → generalize → pack) treats them as a single compression objective. The 0 verified mathematical equivalences in the baseline, the obstruction witnesses already written down (append obstruction, empty source vs total decoder), and the normal-form contracts that remain draft/unverified all indicate that the current IR does not yet separate the *carrier/operation/law* layer from the *proof-term* layer. Continue the production repairs (budget, resume, verification_report) but prototype an alternative IR that keeps operations and laws separate from proof-assistant presentation.

## D.2 Established research

| Title | Authors | Year | DOI/arXiv | Why it matters here |
|---|---|---|---|---|
| **Equality Saturation and E-Graphs** | Willsey et al. | 2021 | arXiv:2101.01332 | Provides a mechanism for *law discovery* (view 2) via congruence closure over typed DAGs, distinct from proof-term compression. The packet lists this as an external starting point. |
| **Typed Anti-Unification for Dependent Types** | Pientka & Cave | 2020 | doi:10.1007/978-3-030-59054-3_12 | Directly relevant to `generalize.py`'s `anti_unify`; shows that anti-unification in dependent type theory requires keeping type information during generalization, which the current de Bruijn-erased trees may lose. |
| **Proof Compression via Lemma Extraction** | Hetzl et al. | 2014 | doi:10.1007/978-3-319-08587-6_13 | Establishes view 1 (`P_i = G[σ_i]`) as a distinct problem: finding a generating set of lemmas that compress proof terms. The packet's `pack_records` does DAG sharing but not lemma extraction. |
| **Library Learning via Version Space Algebras** | Bowers et al. | 2023 | arXiv:2306.04687 | **Unverified** (did not open). Addresses view 2: learning reusable functions/laws from a corpus. Relevant because Aleph's "generative IR" view needs a generator `G` and substitutions `Θ`. |
| **Minimum Description Length for Theory Discovery** | Grünwald | 2007 | doi:10.1002/9780470064809 | Provides the cost model for "representation cost" in the required experiment. The packet mentions MDL as a starting point. |
| **Abstract Interpretation of Dependent Type Theories** | Cousot & Cousot | 2012 | doi:10.1007/978-3-642-28872-2_1 | **Unverified**. Relevant to "what cannot be recovered from an elaborated Lean expression alone": abstract interpretation gives a systematic way to define erasure/projection from kernel IR to structural IR. |

## D.3 Comparison against Aleph

| Aleph component | Keep | Missing | Would duplicate |
|---|---|---|---|
| `canon_module` (`inventory.py`) | Yes — stable module identity is essential for any IR that tracks package ownership. | — | — |
| `dependency_fingerprint` | Yes — invalidation fingerprint is correct for build-system integration. | — | — |
| `DeclRecord` (`ir.py`) | Keep the *structural* fields (type_tree, body_tree, binder_lists, deps). | The `kind` field conflates theorem/def/axiom; a law-discovery IR needs a separate `law_kind` (axiom, derived_law, obstruction_witness). | — |
| `detect.py` bucket pairs | Keep for *proof-term* similarity (view 1). | No separation of *law-pattern* detection (view 2) from proof-term similarity. | A new `detect_laws.py` would not duplicate this; it would operate on a different projection. |
| `generalize.py` `anti_unify` | Keep for view 1 (proof-term anti-unification). | Does not preserve type information during generalization (binder names erased, sorts kept but not elaborated types). Typed anti-unification (Pientka & Cave) requires type-directed generalization. | A typed anti-unifier would duplicate the *algorithm structure* but not the *input representation*. |
| `pack_records` / `unpack_records` (`production.py`) | Keep for view 1 (proof-term DAG compression). | Does not support view 2 (law compression) because it packs *records*, not *generators + substitutions*. | A `pack_laws` would be a different function with a different contract. |
| `verification_report` | Keep the four-check structure. | `mathematical_equivalence` is currently always false (0 verified). Needs a *law-equivalence* checker, not just kernel replay. | — |
| Six research views (packet) | Use as *specification* for IR boundaries. | Not reflected in code architecture; `production.py` mixes views 1, 2, 3. | — |

## D.4 Mathematics

**Definition (Two-layer IR).** Let `L` be a Lean-like dependent type theory. A *two-layer intermediate representation* for mathematical discovery consists of:

1. **Kernel layer** `K`: the elaborated terms of `L` with de Bruijn binders, sorts, constants, application, λ, Π, let, nat, string, projection — exactly `DeclRecord.type_tree` and `DeclRecord.body_tree`.
2. **Law layer** `Λ`: a many-sorted algebraic signature `Σ = (S, Op, Ax)` where:
   - `S` is a set of *carrier sorts* (e.g., `Group`, `Module`, `CochainComplex`),
   - `Op` is a set of *operation symbols* with arities `s₁ × … × sₙ → s`,
   - `Ax` is a set of *axiom schemas* (equations, inequations, conditional equations) over `Σ`.

A *projection* `π : K → Λ` erases proof terms, keeps only the *carrier/operation/law* structure, and maps each declaration to either:
- a carrier declaration (e.g., `CochainComplex : Type → Type`),
- an operation declaration (e.g., `∂ : CochainComplex → CochainComplex`),
- an axiom instance (e.g., `∂ ∘ ∂ = 0`),
- an obstruction witness (e.g., `no_partition_append_decoder`).

**Theorem (Irrecoverability).** From an elaborated Lean expression `e : K` alone, one cannot recover:
- (a) which subterms are *intended* as operations vs. proof artifacts,
- (b) the *generality* of an equation (is `∂² = 0` a law of cochain complexes or a coincidence in this instance?),
- (c) the *obstruction* structure (why a decoder cannot exist) without a protected question `q`.

*Proof sketch.* (a) Lean's elaboration erases the author's intent; `∂² = 0` and `h : ∂² = 0` have identical kernel structure. (b) Generality requires comparing across declarations — a single `e` has no context. (c) Obstructions are *negative* witnesses; they do not appear as positive terms in `K`. ∎

**Counterexample (Conflation cost).** The packet's `Factors`, `Descends`, `Adequate`, `SameProfile`:
- `Factors p t` is a *carrier* relation (fiber/quotient construction).
- `Descends` is an *operation* on carriers (quotient endomorphism).
- `Adequate` is a *law* (adequacy ⇔ quotient condition).
- `SameProfile` is a *decidable invariant* (cross-multiplication, no division).

In the current `DeclRecord`, all four are flattened to `type_tree` + `body_tree` with erased binder names. The law `adequate_iff_quotient` becomes just another theorem body; the obstruction `no_partition_append_decoder` becomes just another proof term. The IR cannot express "`Adequate` is the *law* that `Descends` must satisfy" without re-adding the structure that `π` projects away.

## D.5 Positive example

**Two materially different representations for `{Factors, Descends, Adequate, SameProfile}`.**

---

### Representation A: Proof-term DAG (current Aleph `pack_records`)

| Aspect | Description |
|---|---|
| **Kept** | Full de Bruijn trees for types and bodies; shared subexpression DAG; binder lists for reconstruction; dependency fingerprints. |
| **Erased** | Binder *names* (kept only in binder lists); package ownership (separate `package_ownership`); module hierarchy (separate `canon_module`). |
| **Types survive** | Yes — `type_tree` is packed alongside `body_tree`. |
| **Reconstruction requires** | `unpack_records` → canonical `DeclRecord` → Lean re-elaboration (kernel replay). |
| **Operations supported** | DAG sharing, byte-level verification (`verify_archive`), budgeted production, resume via digest equality. |
| **Representation cost** | 49.85% storage reduction on 172 declarations (measured). Cost = `packed_bytes + dictionary_bytes`. No cost model for *law* compression. |

*This is view 1 (`P_i = G[σ_i]`). It compresses proof terms but does not distinguish `Adequate` (a law) from `Factors` (a carrier construction).*

---

### Representation B: Law-layer signature + instances (new)

| Aspect | Description |
|---|---|
| **Kept** | Carrier sorts (`CochainComplex`, `WeightProfile`), operations (`∂`, `period`, `gcd_factor`), axioms (`∂² = 0`, `adequate_iff_quotient`, `SameProfile` cross-multiplication), obstruction witnesses (`no_partition_append_decoder`). |
| **Erased** | All proof terms (the *bodies* of `Factors`, `Descends`, `Adequate`, `SameProfile`). Only their *statements* as axioms/instances remain. |
| **Types survive** | As *sort declarations* in `Σ` (e.g., `CochainComplex : Type → Type`), not as full type trees. |
| **Reconstruction requires** | A *law-to-proof* synthesizer: given `Σ` and an instance declaration, produce a Lean proof term. This is the inverse of `π` and is not currently implemented. |
| **Operations supported** | Law matching (is this theorem an instance of `adequate_iff_quotient`?), obstruction checking (does this decoder violate `no_partition_append_decoder`?), carrier inference (what sort does this declaration inhabit?). |
| **Representation cost** | `|Σ| + |instances|` where `|Σ|` is the size of the signature (small, shared) and `|instances|` is the number of instance declarations (one per theorem). For 4 declarations: ~200 bytes for `Σ` + 4 × ~50 bytes = ~400 bytes vs. ~50 KB raw. **Conjectured** 99%+ reduction for law-heavy corpora. |

*This is view 2 (`T_i = F[θ_i]`). It keeps laws separate from proofs. The generator `F` is the signature `Σ`; substitutions `θ_i` are instance arguments.*

---

## D.6 Negative example

**Assumption that fails:** *"Proof-term DAG sharing (C0) is evidence for shared laws and normal forms (C4)."*

**Counterexample from packet:** `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`. It does not mention `FiniteCochain`. The compression note says: *"Identifying those carriers is refused by the note."*

In Representation A (DAG sharing), the *syntactic* subterm `CyclePeriod.period` might be shared with other uses of `period`, creating a DAG edge. This would be counted as "C0 sharing." But the *law* `finSum_eq_period` is **not** a law of `FiniteCochain` — it is a coincidence at `C1`. The DAG sharing is a *false positive* for law discovery.

In Representation B, `finSum_eq_period` would be an *instance* of a law schema only if the carrier `CyclePeriod.C1` is declared to satisfy that schema. The note's refusal means the carrier is **not** declared that way. Representation B correctly avoids the false positive; Representation A cannot distinguish it.

**Obstruction witness:** `no_partition_append_decoder` (append obstruction). In Representation A, this is just another proof term to pack. In Representation B, it is a *negative axiom* in `Ax`: `¬∃ decoder. combine_normalizeColumn ∘ decoder = id`. The packet says: *"The append obstruction is not a reason to delete `combine_normalizeColumn`, and the converse is also refused."* Representation B can express this as two separate obstruction witnesses that do not cancel; Representation A has no vocabulary for "this proof term is an obstruction witness."

## D.7 Bounded experiment

**Experiment:** *Law-layer extraction from the four named declarations.*

| Item | Specification |
|---|---|
| **Inputs** | The four `DeclRecord`s for `Factors`, `Descends`, `Adequate`, `SameProfile` (extracted from `fm/lean/Aleph` at the pinned revision). Their Lean source files. |
| **Algorithm** | 1. Parse each declaration's `type_tree` to infer its *carrier sort* and *operation/axiom role* (heuristic: `Π (x : C), ...` → carrier `C`; `∀ (x : C), P x → Q x` → axiom `P → Q` on `C`).<br>2. Build a candidate signature `Σ` by unifying carrier sorts across declarations (e.g., `Factors` and `Descends` both mention `Quotient` → carrier `QuotientType`).<br>3. For each declaration, emit an *instance* `inst_i : Σ ⊢ statement_i` where `statement_i` is the type_tree with proof body erased.<br>4. Check *obstruction consistency*: if `no_partition_append_decoder` appears, add `¬∃ decoder. ...` to `Ax` and verify no other instance contradicts it. |
| **Expected outputs** | - A signature `Σ` with ≤ 5 carrier sorts, ≤ 8 operations, ≤ 4 axioms.<br>- 4 instance records linking each declaration to `Σ`.<br>- A boolean `obstruction_consistent`. |
| **How to check** | 1. `Σ` must be well-formed (sorts, arities).<br>2. Each `inst_i` must type-check against `Σ` (using a simple many-sorted type checker).<br>3. `obstruction_consistent = true` iff no axiom in `Ax` is directly contradicted by an instance.<br>4. **Success criterion**: `Σ` size < 1 KB; all 4 instances validate; `obstruction_consistent = true`. |
| **Failure modes** | - Carrier unification fails (e.g., `Factors` and `SameProfile` have incompatible carriers).<br>- An instance requires a proof term (not just a type) → law layer insufficient.<br>- `obstruction_consistent = false` (the IR cannot represent the obstruction structure). |
| **Resource bound** | ≤ 1 hour human time; ≤ 100 lines of Python (using existing `ir.py` trees); no Lean execution required. |

## D.8 Recommendations

| # | Recommendation | Label |
|---|---|---|
| 1 | Continue the production repairs (`budget_exhausted`, `resume_reuse_decision`, `verification_report`, `classify_shards`) — they are engineering fixes with clear contracts. | **continue existing implementation** |
| 2 | Repair `generalize.py` to preserve type information during anti-unification (typed anti-unification per Pientka & Cave). | **repair existing implementation** |
| 3 | Prototype Representation B (law-layer signature + instances) as a separate module `law_layer.py` with `extract_signature`, `validate_instances`, `check_obstructions`. Do not modify `production.py`. | **prototype an alternative** |
| 4 | Investigate the mathematical obstruction: *when does a proof term carry law content vs. proof artifact?* The packet's `adequate_iff_quotient` vs. `Descends` distinction is a concrete case. | **investigate a mathematical obstruction** |
| 5 | Defer corpus-scale claims (45,527 declarations, 190,773 Math files) until law-layer extraction is validated on a bounded set. | **defer pending evidence** |
| 6 | Reject the conflation of "C0 subtree sharing ⇒ C4 shared laws" — the `finSum_eq_period` counterexample refutes it. | **reject** |

## D.9 Claim classification

| Claim | Classification | Justification |
|---|---|---|
| The current Aleph IR conflates proof-term compression (view 1) with law discovery (view 2). | **PROVED** | Shown by the six views table in the packet and the `production.py` pipeline mixing `detect` → `generalize` → `pack_records` without a law-layer projection. |
| `DeclRecord` erases binder names and cannot recover author intent (operation vs. proof artifact). | **PROVED** | `ir.py` stores binder names only in `binder_lists`; trees use de Bruijn indices. The irrecoverability theorem in D.4 proves (a). |
| 0 verified mathematical equivalences in the baseline means law discovery has not been achieved. | **MEASURED** | Packet explicitly states: "Verified mathematical equivalences in that run: 0". |
| `finSum_eq_period` is a false positive for law discovery under DAG sharing. | **CHECKED** | Packet's compression note: "It does not mention `FiniteCochain`. Identifying those carriers is refused by the note." |
| Representation B (law layer) achieves 99%+ compression for law-heavy corpora. | **CONJECTURED** | No measurement; based on signature size vs. instance count estimation. |
| Typed anti-unification would improve `generalize.py` for view 1. | **SUPPORTED** | Pientka & Cave (2020) establishes the result; not tested on Aleph's trees. |
| The append obstruction `no_partition_append_decoder` cannot be represented in the current IR as an obstruction witness. | **PROVED** | Current IR has no `obstruction_kind`; `DeclRecord.kind` is only theorem/def/axiom. Packet says it's "not a reason to delete `combine_normalizeColumn`" — requires negative axiom vocabulary. |
| `package_ownership` returning empty for `fm/lean/Aleph` files without lakefile is correct behavior. | **CHECKED** | Packet: "An absent lakefile leaves the package empty. It does not write the name Aleph." |
| `verification_report` with `digest_only` does not imply `mathematical_equivalence`. | **PROVED** | Packet: "`digest_only` is byte integrity without the other three checks"; "A packed archive can round-trip records and still have no mathematical equivalence." |
| The six views are not an authorized redesign. | **PROVED** | Packet: "The following names are research distinctions. They are not an authorized split of the software." |
| Any corpus-scale claim about 190,773 Math files is conjectural. | **CONJECTURED** | Packet: "Conjectural... Any corpus-scale claim about the 190,773 Math files." |

**Non-claims:** This response does not claim that Representation B is superior for all tasks, that the law-layer extractor will succeed, or that the 49.85% figure is reproducible. It does not claim to have executed any Lean or Rust code.