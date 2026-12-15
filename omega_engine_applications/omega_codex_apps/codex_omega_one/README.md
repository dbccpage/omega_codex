# OmegaOne · What can two parties establish from a mark?

A received `<>` supplies less than U0. On the repository's terms, the receiver can identify two different byte values in one frame. To call them two occupants of an intended carrier, the parties need an interpretation. To say those are **all** its occupants, they also need coverage. Even the weaker signal “a frame of length two arrived” fits both `<>` and `><`. Lean proves that a judge receiving just that length cannot reproduce the exact receiver. The two-party checker below makes mark, edge and roster judgments executable. [DER-9148 receiver](../../../lean4/WitnessedDifference/BoundaryReceipt.lean) · [Two licensed interpretations disagree at position zero](../../../dag/derivations/owe_05_occurrence_license/mark_byte_positions.md)

## Fugu’s proposal and its independent check

Fugu Ultra v2.0 proposed a local proposition: in a fixed scope, some distinct x and y stand in a symmetric relation E. The witnesses can be hidden in Lean’s `Prop` or by propositional truncation in Cubical Agda. Its comparison holds the intended carrier fixed, allows uniform interpretation of the observation, and tests strictness by finding a carrier on which the reverse expansion fails. The question was sent once. The terminal stream identifies response `resp-e3eca8b200ca`. Usage was 1,041 input and 11,966 output tokens, plus 17,625 orchestration input and 40,456 orchestration output tokens. At the campaign’s rates the estimate is **$1.665990**. [Exact question](fugu_prompt.md) · [Fugu’s returned answer](fugu_reply.json) · [Verified provider receipt](fugu_receipt.json)

Lean establishes the precise implication. From any repository U0, take the symmetric graph of its partner. The orbit term gives an endpoint inside a propositional proof, and freeness gives a distinct neighbor. **Decidable equality is unnecessary here.** It enters Fugu’s executable test of two supplied names. The three-point carrier with the sole undirected edge 0—1 satisfies the local proposition and has no possible U0 structure on that same carrier. For the symmetric graph of any given operation, the local proposition is equivalent to the existence of just one input moved by the operation. This last equivalence isolates exactly how little of a global partner’s behavior that observation can see. Cubical Agda independently maps an unpointed U0 into the truncated existence of a distinct edge of its partner graph and rejects every U0 expansion of the three-point carrier. Its orbit center stays truncated throughout. [Lean checks](../../../lean4/WitnessedDifference/OmegaOneHandoff.lean) · [Cubical Agda proof](TruncatedEdge.agda)

The local proposition says that an edge exists. Interpreting its relation as an actual handoff costs independently bound records of what occurred. Fugu suggested matching send/receive roles and report identities, with a separate binding adapter. That is a different wire format from the two-sheet prototype below. Its authenticated adapter and its proposed Alloy trial remain proposals. Both wordings leave open which parties or occupants the agreed record denotes.

## A smaller starting question

Fix the comparison class to structures with an undirected, irreflexive relation in which a vertex has at most one neighbor. The target is to classify the occupants reachable from a witnessed edge. The input supplies the relation, its laws, and an edge from a to b. A zero-length walk ends at a. In a longer walk the next edge must go from a to b or from b to a, by symmetry and uniqueness of the neighbor. Induction classifies every reachable endpoint, and both endpoints are reachable. This proof needs neither an operation defined on the whole carrier nor a term connecting every occupant to the starting edge.

The **local conclusion is strictly weaker** than classifying the entire carrier. A four-vertex system with two disjoint edges gives exactly the same walks and endpoint readings in the first component. Supplying a path from a to each occupant rules out that extension. The Agda proof then constructs inverse maps between the whole carrier and two bits. Its edge input contains the endpoints as ordered data, which pays for the bit names. OWE-203 instead has its orbit witness in Lean's `Prop`. The Agda result does not extract an orientation from that witness. No global minimality claim follows. [Agda proof and four-vertex control](OmegaOne.agda) · [U0 and its relation characterization](../../../lean4/Research/UnnamedStructure/C2/UnnamedStructure.lean) · [Existing apartness-first comparison](../../../lean4/Research/UnnamedStructure/C3/ApartFirst.lean)

## What the OmegaOne checker accepts

The object language has three claims. Each input contains two sheets. The finite names and scope identifiers are natural numbers. The two parties are presumed to use the same interpretation of a scope identifier. The checker compares their records.

| Claim | Required records |
| --- | --- |
| `mark` | Both sheets give the same scope and the exact frame [60,62]. |
| `edge` | In addition, both give the same two distinct endpoint names, in either order. |
| `whole` | In addition, both give a finite roster whose set of names is exactly those two endpoints. |

Run from the repository root. The command accepts a reversed handoff. Appending a third name to either roster makes `whole` refuse while `edge` still accepts. Removing both edge fields leaves only `mark` available.

```sh
python omega_engine_applications/omega_codex_apps/codex_omega_one/omegaone.py <<'JSON'
{"claim":"whole","sheets":[{"scope":7,"frame":[60,62],"edge":[3,8],"roster":[3,8]},{"scope":7,"frame":[60,62],"edge":[8,3],"roster":[8,3]}]}
JSON
```

A third occupant **omitted by both parties** leaves this exact input intact. OmegaOne still accepts the finite roster claim in that case. Its interpretation as a statement about the actual carrier needs an independently total, faithful interpretation, on each sheet. Agreement on shared names is the additional term identifying which individual each name denotes across the sheets. The checker also consumes two records without authenticating their authors or performing a handoff. Python supplies parsing, integer equality and execution. Lean gives a separate typed definition of the judgments and checks the interpretation theorem. Adding an instruction that always asserts coverage would merely move coverage into the trusted rules. [Independent executable](omegaone.py) · [Lean semantics and interpretation theorem](../../../lean4/WitnessedDifference/OmegaOneHandoff.lean)

## What the other hosts check

- **Lean 4.33.0.** The three typed judgments can be inspected independently of the Python parser. Swapping the sheets or reversing a recorded edge preserves the decision. The whole-carrier conclusion exposes the required interpretation. The typed replay agreed on all 30,000 cases formed from three claims and two independently varied sets of 100 sheets. Of the 18 Lean declaration audits, eight report no axioms, one reports only `propext`, and nine report `propext` and `Quot.sound`. [Lean checker](../../../lean4/WitnessedDifference/OmegaOneHandoff.lean) · [Replay](replay.py)
- **Agda 2.8.0.1.** The constructive walk classification above checks in safe mode, without K, postulates, library imports or decidable carrier equality. The input supplying paths to every occupant appears explicitly in the whole-carrier result. [Agda module](OmegaOne.agda)
- **SMT-LIB with Z3 4.13.3.** An independent model test returns `sat, unsat, sat`. A named third occupant is consistent with the two edge readings, inconsistent after adding full support for that single edge, and full support itself is consistent. This tests model existence in a stated relational language. The host supplies domain identity and quantification. [Solver input](support.smt2)

The practical case for OmegaOne is a small rulebook two parties can replay without installing a theorem prover. This prototype interprets three judgments. Lean and Agda can already express the terms that matter here. A case for a larger kernel would need a specific additional judgment, an operational example that needs it, and a soundness comparison with the existing hosts. [OWE-01 and the cost of the host](../../../atlas/reconstruction_steps.tsv) · [Fugu question](fugu_prompt.md)

With the registered Lean modules built, the following commands replay all checks. Run the Agda commands from a temporary copy if the generated interface files should stay outside the checkout.

```sh
python omega_engine_applications/omega_codex_apps/codex_omega_one/replay.py
python omega_engine_applications/omega_codex_apps/codex_omega_one/replay_paths.py
python omega_engine_applications/omega_codex_apps/codex_omega_one/replay_subst.py
(cd omega_engine_applications/omega_codex_apps/codex_omega_one && agda --no-libraries --safe --without-K OmegaOne.agda)
(cd omega_engine_applications/omega_codex_apps/codex_omega_one && agda --no-libraries --safe --cubical TruncatedEdge.agda)
z3 omega_engine_applications/omega_codex_apps/codex_omega_one/support.smt2
```

## Path equality and the two-sided inverse criterion (`OmegaOnePaths`)

Starting from the local endpoint judgment $a : \mathrm{End}(e)$ (`IsEnd p n`), the next judgment asks whether two parallel paths on an agreed edge count as the same arrow. In [roundtrip.json](roundtrip.json), both sheets agree on the edge between `3` and `8` (in opposite orders) and compare the round trip `[3, 8, 3]` against the empty path `[3]`:

| Reading supplied in the receipt | Arrow equality rule | Verdict on `[3, 8, 3]` vs `[3]` |
| --- | --- | --- |
| `endpoint` | All licensed paths with the same start and end agree. | `equal` |
| `history` | Two licensed paths agree when their sequences of visited endpoint names agree. | `different` |
| Reading omitted | No comparison rule is supplied. | `refused` |

- **Lean 4.33.0 ([OmegaOnePaths.lean](../../../lean4/WitnessedDifference/OmegaOnePaths.lean)).** `historyCategory` (over `FinitePath`) and `endpointCategory` (`Nonempty (FinitePath R x y)`) both satisfy identity and associativity laws, with `forget_id`, `forget_comp`, and the free-category universal property (`extend_comp`, `extend_unique`). `endpoint_reading_iff` checks that an arbitrary target category $C$ interpreting the outward crossing as $f : A \to B$ and the return crossing as $g : B \to A$ factors through the endpoint reading if and only if $g \circ f = 1_A \wedge f \circ g = 1_B$. `u0_roundTrip` specializes the round-trip separation to every repository `U0`, and `accepted_edge_test` bridges every accepted `edge` sheet pair. Eight of the ten audited declarations report no axioms (`[]`), `sheets_agree_on_end_type` reports `[propext]`, and `accepted_edge_test` reports `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorryAx`).
- **Executable checker & differential replay ([omega_paths.py](omega_paths.py), [replay_paths.lean](replay_paths.lean), [replay_paths.py](replay_paths.py)).** Live Lean and Python agree entry-for-entry across `146,410` mixed inputs (`48` equal, `16` different, `146,346` refused) and `4,360` valid parallel paths (`2,312` equal, `2,048` different, `0` refused), plus `15` named controls, matching [replay_paths.sha256](replay_paths.sha256) (`8e46590045fa2243aad5713353fae82209b7883fd52d50471be638f9463c31bf`).

```sh
python omega_engine_applications/omega_codex_apps/codex_omega_one/omega_paths.py < omega_engine_applications/omega_codex_apps/codex_omega_one/roundtrip.json
```

## Substitution along a witnessed renaming (`OmegaOneSubstitution`)

The next kernel milestone transports derivations between presentations along an agreed renaming map $\sigma$ recorded on both sheets (for example, `3 ↦ a, 8 ↦ b` in [subst_valid.json](subst_valid.json), versus the endpoint-merging renaming `3 ↦ a, 8 ↦ a` in [subst_merge.json](subst_merge.json)).

- **Lean 4.33.0 ([OmegaOneSubstitution.lean](../../../lean4/WitnessedDifference/OmegaOneSubstitution.lean)).** Core theorems are parametric over arbitrary name types $\alpha \to \beta$:
  - `mapEnd_surjective`, `mapEnd_injective_iff`, `invEnd_left`, and `invEnd_right` show endpoint membership $a : \mathrm{End}(e)$ transports as a computable bijection if and only if $\sigma(p_1) \neq \sigma(p_2)$.
  - `mapPath_nil`, `mapPath_append`, `mapPath_id`, `mapPath_comp`, `mapPath_eq_extend`, `mapPath_injective`, `mapEndpoint_iff`, `endpoint_reading_pullback_iff`, and `renamed_roundTrip_readings` show path identities, composition, the endpoint reading (with its two-sided criterion), and the history reading (path distinctness) all survive any non-merging renaming.
  - On `OmegaOneHandoff.Sheet` (`Nat → Nat`), `rename_mark_preserved` shows `mark` always survives, `rename_edge_iff` and `rename_whole_iff` prove `edge` and `whole` survive if and only if $\sigma(p_1) \neq \sigma(p_2)$, `verdict_invariant_under_rename` proves executable path-comparison invariance for all licensed paths under non-merging renamings, and `merging_rename_failure_diagnosis` proves that when $\sigma(p_1) = \sigma(p_2)$, `mark`, `IsEnd`, and `ExactRoster` still hold while `edge`, endpoint distinctness, irreflexive crossings `IrreflAlong`, and `pathVerdict` fail.
  - `witness_38_to_ab` and `witness_38_to_aa_merge` instantiate `Nat → String` directly on `(3, 8) ↦ ("a", "b")` and `(3, 8) ↦ ("a", "a")`. Fifteen of the twenty-one audited declarations report no axioms (`[]`), and the six `OmegaOneHandoff.Sheet` bridge theorems report `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorryAx`).
- **Executable checker & differential replay ([omega_subst.py](omega_subst.py), [replay_subst.lean](replay_subst.lean), [replay_subst.py](replay_subst.py)).** `omega_subst.py` reports per-judgment statuses and `first_failed_judgment`. Live Lean and Python agree entry-for-entry across `10,890` cases over `30` panels (both verdict and exact failure code), plus `14` named controls (including string targets `"a","b"` and `"a","a"` and singleton-path isolation `[3]` vs `[3]`), matching [replay_subst.sha256](replay_subst.sha256) (`77480ec0cfd09962fd3edbf7c7a83fb18103c270ad4bfa6ece436290217b3ed0`).

```sh
python omega_engine_applications/omega_codex_apps/codex_omega_one/omega_subst.py < omega_engine_applications/omega_codex_apps/codex_omega_one/subst_valid.json
python omega_engine_applications/omega_codex_apps/codex_omega_one/omega_subst.py < omega_engine_applications/omega_codex_apps/codex_omega_one/subst_merge.json
```

### Correspondence and term-ablation framing

- **Adequate representation vs. tracking (DeDeo & Duede, arXiv:2603.13680v2).** In `U0`, `swap (swap x) = x` establishes that crossing twice returns to the same endpoint, yet `endpoint_reading_iff` shows arrow equality requires the stronger two-sided equations $g \circ f = 1_A \wedge f \circ g = 1_B$. Similarly, under a merging renaming `3 ↦ a, 8 ↦ a`, weaker surrogate judgments (`mark`, `IsEnd`, `ExactRoster`) still pass while `endpoint_distinctness` fails.
- **Complementary term ablation (Fan & DeDeo, arXiv:2604.22519v1).** Holding the witnessed sheets fixed (`[3, 8]` / `[8, 3]`) and varying one declared term of agreement flips specific judgments reproducibly in standalone Python and Lean 4.33.0 core:

| Varied term | `mark` | `End(e)` | `endpoint_distinctness` | `left` steps | `right` steps | Verdict / first failure |
| --- | --- | --- | --- | --- | --- | --- |
| Baseline (`[3,8,3]` vs `[3]`), `reading = endpoint` | pass | pass | pass | pass | pass | `equal` |
| Baseline (`[3,8,3]` vs `[3]`), `reading = history` | pass | pass | pass | pass | pass | `different` |
| Baseline (`[3,8,3]` vs `[3]`), `reading` omitted | pass | pass | pass | pass | pass | `refused` (`reading_omitted`) |
| Valid renaming `3↦a, 8↦b` (`[3,8,3]` vs `[3]`), `endpoint` | pass | pass | pass | pass | pass | `equal` |
| Valid renaming `3↦a, 8↦b` (`[3,8,3]` vs `[3]`), `history` | pass | pass | pass | pass | pass | `different` |
| Merging renaming `3↦a, 8↦a` (`[3,8,3]` vs `[3]`), `history` | pass | pass | **fail** | **fail** | pass | `refused` (`endpoint_distinctness`) |
| Merging renaming `3↦a, 8↦a` (`[3]` vs `[3]`), `history` | pass | pass | **fail** | pass | pass | `refused` (`endpoint_distinctness`) |
| Unagreed renaming across sheets (`3↦a,8↦b` vs `3↦b,8↦a`) | pass | — | — | — | — | `refused` (`renaming_sheet_mismatch`) |

### Claim Hygiene Summary

1. **What this supports:** Within Lean 4.33.0 core (with zero `Classical.choice` and zero `sorryAx`) and the standalone Python checkers, `OmegaOnePaths` and `OmegaOneSubstitution` verify the free-category path extension, the two-sided inverse criterion for endpoint readings, universal preservation of `mark`/`edge`/`whole`/endpoint membership/composition/both readings under non-merging renamings, exact failure localization (`endpoint_distinctness`, and `left_path_steps` on non-trivial paths) under merging renamings, and exact finite Lean/Python agreement across `30,000 + 150,770 + 10,890` differential replay cases.
2. **What this does not support:** These checks do not authenticate physical senders, derive elapsed time or physical kinematics, prove global coverage of an external carrier without an independent total faithful interpretation, prove general refinement of Python's JSON parser in Lean, or promote any claim to a DAG node.
3. **Narrowest defensible claim:** On two agreed edge sheets, arrow equality turns on the declared comparison term (`endpoint` vs `history`) and presentation transport turns on agreed non-merging endpoint renaming ($\sigma(p_1) \neq \sigma(p_2)$); weakening either term changes the exact checked judgment shown in Lean and Python.
4. **Next test needed:** Extend witnessed renaming from a single agreed edge to a multi-edge presentation (two edges sharing a vertex) to test whether local non-merging on each edge suffices or whether global vertex-overlap coherence is an additional required term.
