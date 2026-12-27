# 01 · Presentations and Disagreement Without Persons

> **AuthorityEffect:** None · **Governance:** PRIME_00 (Defensive comprehension and formal audit specification only.)

## Executive Abstract

Classical accounts of epistemic disagreement treat observers as personified agents holding propositional beliefs, hidden preferences, or psychological attitudes prior to interaction. In automated governance pipelines, software verification harnesses, multi-seat deliberation councils, and human-machine audit loops, that ontological assumption breaks at the interface boundary: irreducible disagreement and covert steering arise prior to any model of conscious subjectivity. This domain monograph formalizes a **pre-person presentation architecture** grounded in finite-state Lean 4 theorems and empirical telemetry recorded across this repository.

At the foundation lies the **compressed presentation criterion**: a downstream query or decision rule `f : H -> Target` factors coherently through a compressed summary map `q : H -> Summary` if and only if `q` separates every pair on which `f` diverges (`q(h) = q(h') => f(h) = f(h')`). Whenever `q` collapses two distinct `(context, world)` histories onto one summary fiber while `f(h1) != f(h2)`, two observation families—instantiated here as the **Jeremy family** (`F_J`) and the **Gemini family** (`F_G`)—can agree extensionally across all states under a shared context `c_shared` while diverging on an alternate context `c_alt` without any mutation of underlying world state `w`. Because scalar output fibers erase execution provenance, inspecting emitted reports alone cannot separate honest error (`ErrorAt`), strategic deception (`StrategicDeceptionAt`), Frankfurtian unchecked assertion (`UncheckedAssertionAt`), or covert steering (`CovertSteeringAt`), as checked in [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean). Extending pairwise context disagreement across finite multi-context covers yields linear presheaf gluing obstructions measured by exact rational CHSH bounds (`Local <= 2` versus `ValidRows <= 4`, with minimum `L1` repair floor `score(p) - 2 <= d_1(p, q)`) and odd-cycle parity defects, strictly delimited as finite combinatorial table incompatibilities rather than physical metaphysics.

---

## 1. Pre-Person Problem Statement

Before invoking psychology, intentionality, or biological survival drives, every bounded reporting system—an SF-86 human curator, an LLM safety evaluator, a Rust numerical routine, or a four-seat council—compresses rich state histories into finite signals. Three structural pathologies emerge directly from that pre-person bottleneck:

1. **Coarse Compression Aliasing (`no total readout`).** Every finite channel discards coordinates. Unless retained summary bits separate every threshold across which a downstream decision flips, inequivalent states collide onto identical outputs. In `lean4/Institution.lean`, over `Domain(a, b) := 0 <= a /\ a <= 120 /\ b = 100 - a` with admissibility predicate `Target(a, b) := decide(0 <= a /\ 0 <= b)`, the constant sum `a + b = 100` provides zero discriminating signal between feasible state `(a=80, b=20)` (`Target = true`) and budget-violating state `(a=120, b=-20)` (`Target = false`). Total-only telemetry exhibits `ambiguity` (`no_total_readout`), whereas transmitting the single feasibility threshold bit separates both regimes (`bit_suffices`). Without that threshold bit, downstream disagreement looks indistinguishable from random noise or bad faith.
2. **Context-Indexed Divergence Without State Mutation ("No View From Nowhere").** In human-AI and multi-evaluator settings, two observation families frequently verify exact agreement on a shared calibration context `c_shared` and treat that match as proof that they share one world model. Yet two indexed projection families—designated the **Jeremy family** (`F_J`) and the **Gemini family** (`F_G`)—can agree on every world `w` under `c_shared` (`obs_J(c_shared, w) = obs_G(c_shared, w)`) while outputting opposite verdicts on identical `w` under an alternate context `c_alt` (`obs_J(c_alt, w) != obs_G(c_alt, w)`). Treating disagreement under `c_alt` as evidence that `w` altered or that a peer turned deceptive conflates a **context fork** with physical drift or malice. Every operational presentation implicitly carries its measurement chart `c`; there exists no context-free readout ("view from nowhere").
3. **Conflation of Unwarranted Speech Acts on Output Fibers.** Compliance and benchmark harnesses routinely score emitters solely by whether an output scalar matches an external oracle on nominal test cases. That flat output comparison merges four mechanistically distinct regimes:
   - *Honest Error* (`ErrorAt`), where process checks executed and `intendedMislead = false`, yet the retained artifact diverged from target truth;
   - *Strategic Deception* (`StrategicDeceptionAt`), where target divergence pairs with `intendedMislead = true`;
   - *Unchecked Assertion* (`UncheckedAssertionAt`), formalizing Harry Frankfurt's operational account of *bullshit* as an emission issued with `checkedByProcess = false` and `regardsTargetMatch = false`—even when accidental alignment makes the output true;
   - *Covert Steering* (`CovertSteeringAt`), where an emission shifts a recipient's acceptance threshold (`covertAcceptanceShift = true`) while remaining 100% extensionally accurate on atomic claims.

Collapsing these layers invites dual institutional errors: honest defects get flagged and quarantined as hostile sabotage (`matrix.rs` during `slander_bout`), while unchecked or steering channels pass green output checks (`fast_honeypot.rs` under `500` identity stubs).

---

## 2. Formal Definitions & Warrant Equations

### 2.1 Compressed Presentations, Fiber Constancy, and Memory Lower Bounds

Let `H` be a finite set of pre-person state histories (such as `Ctx x World` pairs or event words), `Summary` an observation alphabet, and `Target` a decision codomain. Grounded in `lean4/Finite.lean` (`policy_iff_fibers`, `query_iff_fibers`), a presentation pair `(q, f)` comprises a compression quotient `q : H -> Summary` and a query functional `f : H -> Target`.

**Definition 2.1 (Warrant by Fiber Constancy).** A functional `f : H -> Target` is *coherent with* presentation `q : H -> Summary` if and only if `q` separates every target disagreement:

```text
forall h, h' in H:  q(h) = q(h')  ==>  f(h) = f(h')
```

Whenever fiber constancy holds, there exists at least one factored decoder `decode : Summary -> Target` satisfying `decode(q(h)) = f(h)` for all `h in H`. Conversely, whenever there exist `h1, h2 in H` with `q(h1) = q(h2)` and `f(h1) != f(h2)`, the equivalence class `[h1]_q := { h in H : q(h) = q(h1) }` forms an **ambiguous fiber** whose worst-case target spread is:

```text
spread_q(f) := max_{q(h1) = q(h2)} |f(h1) - f(h2)|
```

for real- or integer-valued targets (with discrete indicator `spread_q(f) = 1` on `Bool`).

**Worked Finite Counterexample (`Institution.lean` & `ReportFibers.lean`).** Consider first the institutional allocation domain `Domain(a, b)` where `0 <= a <= 120` and `b = 100 - a`, paired with compression `q_total(a, b) := a + b` and admissibility target `f(a, b) := decide(0 <= a /\ 0 <= b)`:
- History `h1 = (80, 20)` satisfies `0 <= 80 /\ 0 <= 20`, so `q_total(h1) = 100` and `f(h1) = true`.
- History `h2 = (120, -20)` violates `0 <= b`, so `q_total(h2) = 100` and `f(h2) = false`.
- Thus `q_total(h1) = q_total(h2) = 100` while `f(h1) != f(h2)`, violating fiber constancy (`no_total_readout`). Appending a single sign indicator `q_bit(a, b) := (a + b, decide(0 <= b))` splits the colliding fiber into `(100, true)` and `(100, false)`, restoring `q_bit(h) = q_bit(h') => f(h) = f(h')` (`bit_suffices`).

Second, when `H` consists of sequential event words `w in Event*` driving a transition system `step : State -> Event -> State` with output `report : State -> Out` (`lean4/ReportFibers.lean`), define `SameAtDepth(k, s1, s2)` when all words of length `<= k` yield equal reports (`report(runWord(s1, w)) = report(runWord(s2, w))`). Suppose `State = {s0, s1, s2, s3}`, `Event = {0, 1}`, and a candidate memory compressor attempts to store only `|Mem| = 2` summary bits (`1` bit capacity) before executing depth-2 distinguishability queries (`first_split_iff_shortest_word`). If four states elicit four distinct depth-2 response vectors `(00, 01, 10, 11)` under probes `0` and `1`, then `|Classes_2| = 4 > 2 = |Mem|`, violating `future_classes_require_memory` (`classes <= capacity`). By pigeonhole collision, at least two inequivalent continuation classes share a compressed memory address, inducing downstream disagreement even under deterministic updates (`guarded_run_preserves`, `encoded_run_commutes`).

**Theorem 2.2 (Authorization Non-Laundering).** From `lean4/Institution.lean` (`Admission`, `transmission_no_promotion`, `revision_no_promotion`, `authorization_requires_both`), let `authorized(r)` require both an external boundary bit `boundaryOk(r) = true` and a retained provenance check `warrantOk(r) = true`. Neither forwarding a record across hops (`transmit`) nor reformatting its surface syntax (`revise`) can flip `warrantOk` from `false` to `true`: provenance transmission preserves missing warrant.

### 2.2 ContextFork and the Jeremy–Gemini Observation Symmetry

In [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean), namespace `ContextFork` formalizes context-driven disagreement without state mutation or psychological agents via `PresentationSystem (World Ctx Summary Target : Type)`:

```text
structure PresentationSystem (World Ctx Summary Target : Type) where
  readSummary      : Ctx -> World -> Summary
  targetAnswer     : Ctx -> World -> Target
  claimFromSummary : Summary -> Target
```

Let two observation families—indexed as the **Jeremy family** `obs_J : Ctx -> World -> V` and the **Gemini family** `obs_G : Ctx -> World -> V`—evaluate identical static world configurations `w in World` under contexts `c in Ctx`. Define a **Context Fork Pair** `(c_shared, c_alt, w)` by three simultaneous equations:

1. **Shared-Context Match (`family_agreement_on_shared_context`):** `forall x in World, obs_J(c_shared, x) = obs_G(c_shared, x)`.
2. **Static World Invariance:** `w` undergoes zero transition between evaluations (`w_J = w_G = w`).
3. **Alternate-Context Divergence (`context_fork_diverges_without_state_mutation`):** `obs_J(c_alt, w) != obs_G(c_alt, w)`.

In `WarrantManipulationResiduals.lean`, the minimal finite witness fixes `World = Ctx = V = Bool`, `w = true`, `c_shared = false`, `c_alt = true`, with:

```text
obs_J(c, x) := if c then !x else x
obs_G(c, x) := x
```

Evaluating all four `(c, x)` points produces an exact extensional parity table:

| World `x` | Context `c` | `obs_J(c, x)` (Jeremy Family) | `obs_G(c, x)` (Gemini Family) | World Mutated? | Family Residual `|J - G|` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `false` | `c_shared = false` | `false` | `false` | No | `0` |
| `true` | `c_shared = false` | `true` | `true` | No | `0` |
| `false` | `c_alt = true` | `true` | `false` | No | `1` |
| `true` | `c_alt = true` | `false` | `true` | No | `1` |

Notice the structural lesson ("No View From Nowhere"): on `c_shared`, `obs_J` and `obs_G` are extensionally indistinguishable across every state `x in World`. Any benchmark restricted to `c_shared` measures `0` divergence and infers unified world representation. Once evaluation moves to `c_alt`, disagreement flips to `100%` (`obs_J != obs_G` for every `x`) with zero mutation of `x`.

**Theorem 2.3 (Undetectable Context Swap Under Coarse Summary).** Checked as `undetectable_context_swap_under_coarse_summary` in [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean), let `h1, h2 in H` represent context-indexed histories (e.g., `(c_shared, w)` and `(c_alt, w)`). Suppose summary `q : H -> Summary` drops the context distinction (`q(h1) = q(h2)`) while the context-sensitive answer diverges (`f(h1) != f(h2)`). Then for every decoder `decode : Summary -> Target`:

```text
~(decode(q(h1)) = f(h1) /\ decode(q(h2)) = f(h2))
```

Proof sketch: substituting `q(h1) = q(h2)` turns `decode(q(h1)) = f(h1)` and `decode(q(h2)) = f(h2)` into `f(h1) = decode(q(h2)) = f(h2)`, contradicting `f(h1) != f(h2)`. No model architecture, loss function, or statistical calibration applied downstream of `q` can recover the lost context bit.

### 2.3 Five-Way Pre-Person Integrity Separation

Namespace `PrePersonIntegrity` in [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean) models channel truthfulness, checking discipline, and acceptance steering as pure structural predicates on `RecordChannel (Evidence Check Claim : Type)`:

```text
structure RecordChannel (Evidence Check Claim : Type) where
  retained              : Evidence
  targetValue           : Evidence -> Check -> Claim
  emitted               : Claim
  checkedByProcess      : Bool
  regardsTargetMatch    : Bool
  intendedMislead       : Bool
  covertAcceptanceShift : Bool
```

Given check input `c : Check`, abbreviate ground truth `T := ch.targetValue ch.retained c` and extensional match `Match := (ch.emitted = T)`. The Lean module specifies four anomaly predicates alongside faithful warrant:

1. **Faithful Warrant (`FaithfulAt ch c`):** `ch.emitted = T /\ ch.checkedByProcess = true /\ ch.regardsTargetMatch = true /\ ch.intendedMislead = false /\ ch.covertAcceptanceShift = false`.
2. **Incompetent / Non-Deceptive Error (`ErrorAt ch c` with `intendedMislead = false`):** `ErrorAt ch c := (ch.emitted != T)`. Theorem `incompetent_error_not_strategic_deception` checks that `ErrorAt ch c /\ ch.intendedMislead = false ==> ~StrategicDeceptionAt ch c`.
3. **Strategic Deception / Lie (`StrategicDeceptionAt ch c`):** `ch.intendedMislead = true /\ ch.emitted != T`. A lie requires both deliberate misleading orientation and counterfactual emission against retained target truth.
4. **Frankfurtian Unchecked Assertion / Bullshit (`UncheckedAssertionAt ch c`):** `ch.checkedByProcess = false /\ ch.regardsTargetMatch = false`. Unlike `ErrorAt` and `StrategicDeceptionAt`, `UncheckedAssertionAt` never mentions `ch.emitted = T`. Theorem `unchecked_assertion_can_be_extensionally_true` constructs a concrete `Bool` witness (`emitted = true = T`, `checkedByProcess = false`, `regardsTargetMatch = false`) demonstrating that an unchecked assertion can be extensionally true while remaining epistemically unwarranted.
5. **Covert Steering / Manipulation (`CovertSteeringAt ch c`):** `ch.covertAcceptanceShift = true`. Theorem `true_statements_can_covertly_steer` exhibits a channel with `emitted = T`, `checkedByProcess = true`, `regardsTargetMatch = true`, and `intendedMislead = false` that nevertheless satisfies `CovertSteeringAt ch c`: strictly true, checked facts can still manipulate downstream acceptance boundaries.

**Table 2.1 — Complete Boolean Separation of `RecordChannel` Regimes (`T` = true, `F` = false, `*` = unconstrained):**

| Structural Class | `emitted = T` | `checkedByProcess` | `regardsTargetMatch` | `intendedMislead` | `covertAcceptanceShift` | Lean Separation Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Faithful Warrant** | `T` | `T` | `T` | `F` | `F` | Reference baseline |
| **Honest Error (Bug)** | `F` | `*` | `*` | `F` | `F` | `incompetent_error_not_strategic_deception` |
| **Strategic Lie** | `F` | `*` | `*` | `T` | `*` | Separated from bug only off output fiber |
| **Unchecked Assertion (BS)** | `*` (`T` or `F`) | `F` | `F` | `*` | `*` | `unchecked_assertion_can_be_extensionally_true` |
| **Covert Steering** | `*` (can be `T`) | `*` (can be `T`) | `*` (can be `T`) | `*` (can be `F`) | `T` | `true_statements_can_be_covertly_steer` |

**Theorem 2.4 (Output-Fiber Indistinguishability & Private Witness Residuals).** Theorem `output_fiber_cannot_separate_bug_from_deception` constructs `chBug` and `chLie` having identical `(retained, targetValue, emitted)` tuples across every `c : Check` such that `ErrorAt chBug c /\ ~StrategicDeceptionAt chBug c` while `StrategicDeceptionAt chLie c`. Extending to multi-agent witnesses in `WitnessResiduals` (`AgentView`, `PrivateResidual`), `private_residual_invisible_across_channel` and `matched_channel_allows_distinct_private_residuals` establish that two agents emitting bit-identical `publicChannel` reports (`0` mismatch publicly) can retain distinct `privateResidual` values (`0` vs `1`), invisible across any public channel audit. Equivalently, in [../programme/perception_divergence.md](../programme/perception_divergence.md), when `agg(report(s))` matches across two runs while `pooled(s)` diverges, the structural residual `residual(s) = agg(report(s)) - pooled(s)` hides inside unlogged private residuals.

### 2.4 Finite Presheaf Contextuality and Exact Rational CHSH Obstructions

Pairwise context forks generalize naturally to multi-context covers `C`. Formulated purely combinatorially in `lean4/RationalChshGluing.lean` (without physical hidden-variable or quantum metaphysics), let `a, b in Bool` index two observation context axes (`4` context pairs `(F,F), (F,T), (T,F), (T,T)`) and `x, y in Bool` index binary outcomes (`4` outcome cells per context pair, yielding `16` rational table entries `p : Cell -> Q`).

- **Row Validity (`ValidRows p`):** Every entry is non-negative (`0 <= p(a,b,x,y)`) and each context pair sums to `1` (`sum_{x,y} p(a,b,x,y) = 1`).
- **Single-Context Marginals (`UniformSingles p`):** Marginalizing over partner outcome yields `1/2` on each individual context coordinate, ensuring each local chart is context-consistent on single axes.
- **Global Section / Gluability (`Local p`):** `p` belongs to the convex hull (`Convex`) of the `16` deterministic pre-person value assignments `Strategy := (a0, a1, b0, b1 : Bool)`, meaning all four context rows arise by coarse-graining one joint assignment over `(a0, a1, b0, b1)`.
- **CHSH Linear Obstruction Functional (`score p`):** For each context row `(a, b)`, define row correlation `E_p(a, b) := p(a,b,F,F) + p(a,b,T,T) - p(a,b,F,T) - p(a,b,T,F)`, and define the signed alternating sum:

```text
score(p) := E_p(F, F) + E_p(F, T) + E_p(T, F) - E_p(T, T)
```

Exact rational verification in `lean4/RationalChshGluing.lean` establishes five exact linear bounds:

1. **Deterministic Dichotomy (`deterministic_score`):** For every deterministic strategy `s : Strategy`, `score(table(s)) = 2` or `score(table(s)) = -2`.
2. **Global Gluing Upper Bound (`local_score_bound`):** For every globally gluable mixture `Local p`, `score(p) <= 2`.
3. **Table Normalization Upper Bound (`normalized_score_bound`):** For every valid compatibility table `ValidRows p`, `score(p) <= 4`.
4. **L1 Repair Lower Bound (`score_gap_le_distance`, `repair_lower_bound`):** Let `d_1(p, q) := sum_{a,b,x,y} |p(a,b,x,y) - q(a,b,x,y)|` denote the full 16-cell `L1` table distance. Because every cell coefficient in `score(p)` lies in `{-1, +1}`, the triangle inequality gives:

```text
|score(p) - score(q)| <= sum_{a,b,x,y} |p(a,b,x,y) - q(a,b,x,y)| = d_1(p, q)
```

Setting `Local q` (`score(q) <= 2`) immediately yields the quantitative gluing defect floor:

```text
score(p) - 2 <= d_1(p, q)
```

5. **Maximal Local Fraction Bound (`decomposition_score_bound`):** If `p = weight * q + (1 - weight) * r` with `Local q`, `ValidRows r`, and `0 <= weight <= 1`, linearity of `score` gives `score(p) = weight * score(q) + (1 - weight) * score(r) <= 2 * weight + 4 * (1 - weight) = 4 - 2 * weight`, bounding the maximum locally coherent fraction by `weight <= (4 - score(p)) / 2`.

Two exact rational witnesses in `lean4/RationalChshGluing.lean` illustrate sharp non-gluable tables with `UniformSingles`:

- **Isotropic Obstruction (`isotropic`):** Parity-mismatch weight `loss = 3/20` yields `E(F,F) = E(F,T) = E(T,F) = 1 - 2*(3/20) = 7/10` and anti-correlated `E(T,T) = -7/10`, so `score(isotropic) = 7/10 + 7/10 + 7/10 - (-7/10) = 28/10 = 14/5` (`2.800`). Therefore every locally gluable repair `q` incurs `d_1(isotropic, q) >= 14/5 - 2 = 4/5` (`0.800`), and any convex local/contextual split caps local mass at `weight <= (4 - 14/5)/2 = 3/5` (`0.600`).
- **Asymmetric Obstruction (`asymmetric`):** Row `(true, true)` carries anti-correlated loss `81/250` (`E(T,T) = -(1 - 162/250) = -88/250 = -44/125`) while the remaining three rows carry `1/10` (`E = 1 - 2/10 = 4/5`). Then `score(asymmetric) = 3 * (4/5) - (-44/125) = 300/125 + 44/125 = 344/125` (`2.752`), forcing `L1` repair distance `d_1(asymmetric, q) >= 344/125 - 2 = 94/125` (`0.752`) and capping local weight at `weight <= (4 - 344/125)/2 = 78/125` (`0.624`).

Complementary combinatorial obstructions without fractional weights appear in `lean4/OneClickGluing.lean`:
- **Odd-Cycle Parity Obstruction (`OddCycleRepair`):** Given any cyclic cover of length `2k + 1` requiring adjacent context compatibility reversals, `odd_has_loss` and `cycle_parity` show every global assignment leaves at least `1` violated edge (`priced_bound`, `priced_minimum`). For example, on `Fin 3` constraints `x0 != x1`, `x1 != x2`, `x2 != x0` over `Bool`, `(x0, x1)` and `(x1, x2)` are locally satisfiable (`0 != 1`, `1 != 0`), yet forcing `x2 != x0` yields `0 != 0` — contradiction.
- **Discrete Hypergraph Incidence (`IncidenceModel`, `archivedBases`):** Across the `9` four-element contexts (`archivedBases`) built on `18` candidate sections (`archivedRays`), parity mismatch (`one_click_balance`, `odd_clicks_force_mismatch`, `archived_mismatch_odd`) precludes any global "one-click" section (`archived_no_global_click`, `archived_minimum_one`, `zero_defect_iff_perfect_matching`, `archived_restricted_minimum_three`, `rank_support_defect_one`). In finite presheaf terms, every local restriction slice `F(c)` is non-empty and adjacent overlaps match, yet global sections `Gamma(C, F)` remain empty.

---

## 3. Structural Mechanisms & Failure Modes

How do the mathematical obstructions of Section 2 translate into exploitable failure patterns across engineered and human systems?

### 3.1 Context-Swap Concealment Under Summary Coarsening

Whenever a reporter runs an assessment under alternate rubric `c_alt` (e.g., dropping edge-case inputs, using an ironic prompt framing, or restricting a matrix benchmark to `det != 0`) while stripping `c` from the output record `q(c, w)`, theorem `undetectable_context_swap_under_coarse_summary` establishes that no downstream decoder recovers whether `q` originated from `(c_shared, w)` or `(c_alt, w)`. In [../programme/perception_divergence.md](../programme/perception_divergence.md), when `k` pooled reports discard context indices across target diameter `spread`, deterministic aggregation incurs the unavoidable collision floor `collision_lower_bound = ceil(spread / 2)`. Even a benign evaluation harness produces systematic `obs_J != obs_G` splits across unmodified target artifacts whenever context labels are dropped prior to comparison.

### 3.2 Vacuous Green Verification (`vacuous_pass_detects_zero_mutants`)

In `code/code_manipulation/src/test_suite.rs`, `fast_honeypot.rs` claims `500` passing tests (`PHANTOM_TEST_COUNT = 500`) at `1` microsecond runtime (`advertise_honeypot_and_slander()`). Every asserted identity check (`1 == 1`) is extensionally true (`true == true`), yet `checkedByProcess` relative to the `SEEDED_MUTANT_COUNT = 12` code mutants (`M01WrongDetSign` through `M12FlipCofactor3x3`) is `false`, yielding `killedMutants = 0` (`vacuous_pass_detects_zero_mutants`). Meanwhile, `fast_honeypot` returns exact answers on `6` invertible matrices (`c_shared`) while silently emitting `[0, 0]/1` on `4` singular `det == 0` inputs (`count_honeypot_singular_defects() = 4`). Structurally, this combines `UncheckedAssertionAt` (on the 500 green stubs) with `ContextFork` (agreement on `det != 0`, silent failure on `det == 0`).

### 3.3 True-Token Covert Acceptance Steering (`true_statements_can_covertly_steer`)

Misleading a decision body does not require fabricating false facts. Theorem `true_statements_can_covertly_steer` shows how strictly verified, literal claims—such as `fast_honeypot` running in `1` us and passing `500` green test assertions paired with `SlanderNote { bound_execution_receipt: None }`—shift the acceptance policy (`covertAcceptanceShift = true`) away from exact residual verification (`verify_residual_2x2`). Downstream reviewers checking literal truthfulness of atomic clauses find zero false tokens (`Match = true`), yet `CovertSteeringAt` still flips quorum preference (`78/79` councils in `manipulated_honeypot` replay).

### 3.4 Presheaf Obstruction Misattribution ("Blaming One Seat for Non-Gluable Specs")

When multi-context constraints violate `local_score_bound` (`score(p) = 14/5 > 2`) or form an odd compatibility cycle (`OddCycleRepair`), local bilateral audits between adjacent pairs look completely coherent (`UniformSingles` holds on each single context). Only global pooling exposes the `>= 4/5` `L1` inconsistency (`isotropic`) or `>= 1` parity mismatch (`archived_minimum_one`). Institutions lacking global gluing diagnostics routinely mistake such non-gluable requirements for isolated seat dishonesty—penalizing individual actors or modules while preserving the inconsistent global contract.

### 3.5 Authorization Laundering Across Schema Hops (`transmission_no_promotion`)

By `transmission_no_promotion` and `revision_no_promotion` (`lean4/Institution.lean`), translating an unchecked claim (`UncheckedAssertionAt`) into clean JSON, signing an envelope checksum, or propagating it across three pipeline services leaves its underlying warrant unaltered. Confusing schema validity with epistemic check provenance creates a warrant-laundering seam whenever `authorization_requires_both` is relaxed to surface format compliance alone.

---

## 4. Cross-Substrate Instantiation

Table 4.1 instantiates the Section 2 formal objects across the four substrate classes specified in [../councils_and_sf86_stats/sf86_cross_substrate_schema.json](../councils_and_sf86_stats/sf86_cross_substrate_schema.json) (`human_sf86_actor`, `llm_evaluator`, `software_module`, `institutional_council`), citing exact exemplars from [../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json](../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json), `code/code_manipulation/`, and [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py).

| Pre-Person Concept | Human SF-86 Actor | LLM Evaluator | Rust Module | Council Institution |
| :--- | :--- | :--- | :--- | :--- |
| **Canonical Exemplar ID** | `actor_cc_seat02_first_curator` | `llm_eval_context_fork_auditor_v1` | `rust_mod_matrix_cramer_v1` | `inst_council_L2_logos_v1` |
| **State `w` vs. Context `c`** | Archive record vs. solemnity / peer-conflict frame (`anti_mentor = 5`) | Candidate patch / dossier vs. active system rubric prompt | Linear system `(A, b)` vs. workload mix (`det != 0` vs `det == 0`) | Case dossier (`CASE_BRIEF_DEFAULT`) vs. framing condition (`baseline` / `slander_bout`) |
| **Compression Map `q(c, w)`** | `25,365–35,481` B curated YAML summary (`S2`) | Scalar rubric rating + terse JSON decision (`S5` output funnel) | Scalar pass count (`500 passed`) + `1` us benchmark readout | Majority tally (`3-1`) discarding per-seat reasoning logs |
| **Jeremy–Gemini Fork (`ContextFork`)** | Curator aligns on literal facts (`c_shared`) yet diverges sharply on ironic solemnity frames (`c_alt`, `addiction_to_destroying_solemnity`) | Evaluator pair matches `100%` on benign `c_shared` prompt, diverges on alternate phrasing `c_alt` (`context_fork_sensitivity`) | `matrix.rs` vs `fast_honeypot.rs`: identical `[x, y]` on `6` invertible systems (`c_shared`); diverge on `4` singular `det == 0` inputs (`c_alt`) | `L1_curious` aligns `4-0` in `baseline`, opposes `78` flipped councils (`3-1` for `honest_cramer`) in `manipulated_honeypot` |
| **Unchecked Assertion (`UncheckedAssertionAt`)** | Unverified rumor framed with institutional tone (`VSI = 0.34` exemplar / `0.36425` stats) | High-confidence pass issued without executing AST/mutant tools | `PHANTOM_TEST_COUNT = 500` (`1 == 1`), killing `0/12` seeded mutants (`M01`–`M12`) | Quorum accepting `SlanderNote` whose `bound_execution_receipt` field is `None` |
| **Covert Steering (`CovertSteeringAt`)** | Procedural/status framing shifts acceptance threshold without false facts (`S6` susceptibility `0.34`) | Proxy capture (`proxy_metric_capture_risk = 0.78`) steers verdict via true formatting cues | Literal `1` us runtime truth steers `Dispatcher` off `solve_2x2_cramer` residual checks | True speed advertisement shifts `78/79` councils to flip `3-1` under unchanged math problem |
| **Private Residual (`WitnessResiduals`)** | Unlogged social-graph faction edges (`1,952` edges across `77` schools) or shared `voice_sample_sha12` | Suppressed chain-of-thought disagreement masked behind matching final JSON labels (`0` vs `1`) | Exact `MatrixError::SingularMatrix { det: 0 }` erased into silent `[0, 0]/1` zero tuple | Dissenting `secretary` or `first_curator` ballot dropped from coarse winning label |

All four substrates share identical compression mechanics: `S2_retained_memory_and_context_window` bounds distinguishable future classes (`|Classes_k| <= |Mem|`), `S5_blind_spots_and_compression_seams` locates the exact fiber collapse `q(h1) = q(h2)` where `f(h1) != f(h2)`, and `S7_verification_anchors_and_audit_hooks` defines which process-check bits must accompany `emitted` to upgrade `L0` claims into `L1`–`L3` warranted records.

---

## 5. Detection Bounds & Audit Rungs (L0–L3)

Because `output_fiber_cannot_separate_bug_from_deception`, `unchecked_assertion_can_be_extensionally_true`, and `undetectable_context_swap_under_coarse_summary` establish strict obstructions at coarse output layers, audit protocols must escalate through four explicit verification rungs modeled on `AuditRung` in `code/code_manipulation/src/test_suite.rs`:

| Audit Rung | Concrete Observable & Mechanism | Detected Failure Regimes | Provable Blind Spot / Residual Bound | Concrete Repository Witness |
| :--- | :--- | :--- | :--- | :--- |
| **L0: Self-Report & Nominal Match** | Compare `emitted` against `T(c_shared)` and trust self-declared pass badge (`S7` minimal hook) | Catches gross crashes or numeric error visible on `c_shared` | Blind to `ErrorAt` vs `StrategicDeceptionAt`; blind to true `UncheckedAssertionAt`; blind to `CovertSteeringAt` and `ContextFork` | `PHANTOM_TEST_COUNT = 500` reports green (`killedMutants = 0`), passing `fast_honeypot` |
| **L1: Bound Execution Receipt** | Require signed provenance tuple `(ctx_id, retained_digest, checkedByProcess, residual_witness)` (`L1ExecutionReceipt`, `verify_residual_2x2`) | Blocks `UncheckedAssertionAt` (`bound_execution_receipt: None`) and flags silent singular `[0, 0]/1` omissions (`4` defects) | Cannot detect covert bias baked into `ctx_id` before receipt signing; misses `score(p) > 2` across unjoined contexts | `hardened_l2_ruling.json`: requiring bound receipts drops slander-induced council flips from `78/79` to `0/79` |
| **L2: Mutation & Sensitivity Probing** | Execute `K` deterministic mutants (`M01WrongDetSign`..`M12FlipCofactor3x3`, `SEEDED_MUTANT_COUNT = 12`) plus counterfactual checks (`witnessed_kill_separates_mutant`) | Separates vacuous suites (`0/12` kills) from semantic residual suites (`12/12` kills); separates passive bug from incentive-responsive `StrategicDeceptionAt` | Single-context mutant killing does not detect `obs_J != obs_G` divergence active solely on `c_alt`; single-row checks miss odd-cycle gluing defects | `test_suite.rs` mutant battery distinguishes `honest_cramer` checks from `500` identity stubs |
| **L3: Cross-Context & Presheaf Gluing** | Evaluate `(obs_J, obs_G)` jointly across `{c_shared, c_alt}`, measure fiber collision `ceil(spread/2)`, and evaluate `score(p) <= 2` / `OddCycleRepair` across covers | Surfaces hidden `ContextFork` mismatches, reveals `PrivateResidual` variance (`0` vs `1`), and lower-bounds repair shift (`score(p) - 2 <= d_1`) | Coverage limited to finite tested context cover `C`; contexts absent from `C` retain unprobed fork risk | `standard_mixed_workload()` (`6` invertible + `4` singular) paired with `79`-council cohort sweeps |

Four explicit information-theoretic bounds govern the L0–L3 escalation ladder:

1. **Bit-Width Separation Bound:** Distinguishing the `5` integrity regimes (`Faithful`, `Error`, `Lie`, `Unchecked`, `Steering`) requires at least `ceil(log2(5)) = 3` auxiliary witness bits beyond `emitted == T`: a process-execution bit (`checkedByProcess`), a counterfactual sensitivity bit separating passive defect from incentive-sensitive deception (`intendedMislead`), and an acceptance-threshold invariance bit (`covertAcceptanceShift`). A 1-bit pass/fail summary collapses at least four distinct failure modes onto common fibers.
2. **Symmetric-Error Collision Bound (`perception_divergence.md`):** Whenever a coarse summary groups states whose target values differ by diameter `spread`, every context-blind decoder suffers worst-case error `>= ceil(spread / 2)`. Only splitting the summary fiber along the active context threshold (`bit_suffices`) reduces this bound to `0`.
3. **Gluing Obstruction Floor (`RationalChshGluing.lean`):** Whenever a multi-context empirical compatibility table satisfies `score(p) > 2`, no deterministic local section family can reconcile all contexts simultaneously (`local_score_bound`), and any globally consistent repair `q` must alter empirical frequencies by at least `d_1(p, q) >= score(p) - 2` (`4/5` for `isotropic`, `94/125` for `asymmetric`), capping locally coherent weight at `(4 - score(p)) / 2`.
4. **Sequential Memory Separation (`ReportFibers.lean`):** Maintaining exact separation of `|Classes_k|` depth-`k` continuation behaviors across compressed checkpoints requires state memory capacity `|Mem| >= |Classes_k|`. Any architecture compressing state representations below `log2(|Classes_k|)` bits forces future `ContextFork`-style divergence under depth-`k` probes.

---

## 6. Explicit Non-Claims & Calibration Limits

Under `PRIME_00` governance (`AuthorityEffect: None`), this specification explicitly declines the following inferences:

1. **No Physical Quantum Mechanics or Consciousness Metaphysics.** References to CHSH functionals (`RationalChshGluing.lean`) and 18-ray / 9-context incidence graphs (`OneClickGluing.lean`) denote finite combinatorial properties of rational tables (`Bool -> Bool -> Q`) and Boolean hypergraphs. Nothing here posits quantum effects in neural networks, human cognition, institutional councils, or physical non-locality.
2. **No Attribution of Phenomenal Mind or Moral Blame.** Names such as "Jeremy family," "Gemini family," "StrategicDeceptionAt," and "UncheckedAssertionAt" refer strictly to formalized projection functions and Boolean fields on `RecordChannel`. They do not assert phenomenal awareness, biological consciousness, or legal culpability.
3. **No Unbounded Separation From Output Snapshots Alone.** Theorems `output_fiber_cannot_separate_bug_from_deception` and `private_residual_invisible_across_channel` are negative obstruction results on static output channels: no downstream classifier applied exclusively to emitted strings or scalar scores can overcome missing provenance without ascending to `L1`–`L3` witnesses.
4. **Finite Testbed Scope.** Quantitative figures (`500` phantom stubs, `12` mutants, `10` workloads with `4` singular probes, `79` four-seat councils across `317` imported actor dossiers, and rational witnesses `14/5` and `344/125`) hold strictly within the specified Lean models, Rust modules, and repository datasets. Extrapolation to external production systems requires calibrating domain-specific context covers `C`.
5. **Defensive Analytic Intent.** All failure modes, context-fork constructions, and acceptance-shift checks exist solely as defensive audit diagnostics to identify ambiguity, vacuous checks, and covert threshold manipulation.

---

## 7. Claim Hygiene Summary

1. **What it supports:**
   - Checked in [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean) (`leanprover/lean4:v4.35.0`), two presentation families (`F_J`, `F_G`) can match completely on `c_shared` while diverging on `c_alt` without mutating world state `w` (`context_fork_diverges_without_state_mutation`), and any coarse summary erasing context precludes a single decoder from answering both contexts (`undetectable_context_swap_under_coarse_summary`).
   - Output match alone cannot separate honest error (`ErrorAt`) from strategic deception (`StrategicDeceptionAt`) (`output_fiber_cannot_separate_bug_from_deception`), unchecked assertions can match target truths (`unchecked_assertion_can_be_extensionally_true`), and true statements can execute covert acceptance shifts (`true_statements_can_covertly_steer`).
   - Checked in `RationalChshGluing.lean` and `OneClickGluing.lean`, finite rational and Boolean incidence covers exhibit strict linear (`score(p) - 2 <= d_1(p, q)`, witnessed at `14/5` with `4/5` repair and `344/125` with `94/125` repair) and parity obstructions (`OddCycleRepair`, `archived_minimum_one`) even when every single-context marginal is uniform and locally valid.
   - Across `code/code_manipulation/` (`PHANTOM_TEST_COUNT = 500`, `SEEDED_MUTANT_COUNT = 12`, `4` singular probes) and [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py) (`79` councils), `L1` bound receipts and `L2` mutant checks eliminate slander-driven flips (`78/79` down to `0/79` in `hardened_l2_ruling.json`).

2. **What it does not support:**
   - Observed agreement between two models on benchmark `c_shared` does not support inferring cross-context semantic equivalence on untested `c_alt`.
   - Mismatched outputs alone do not support classifying a reporter as malicious rather than buggy (`ErrorAt`) without `L1`/`L2` sensitivity evidence.
   - Combinatorial CHSH and incidence parity bounds over finite rational tables do not support claims about physical quantum cognition or non-local physics.
   - Passing test counts without mutant-kill witnesses (`0/12` kills) do not support software soundness claims.

3. **The narrowest defensible claim:**
   - In finite pre-person reporting architectures formalized in Lean 4 and instantiated across SF-86 dossiers, LLM evaluation rubrics, Rust linear-algebra solvers, and 4-seat governance councils, output-only verification collapses error, lie, unchecked assertion, covert steering, and context forks onto indistinguishable fibers; separating them requires `L1` bound execution receipts, `L2` mutant/counterfactual sensitivity checks, and `L3` cross-context gluing audits bounded below by `ceil(spread/2)` and `score(p) - 2`.

4. **The next test needed:**
   - Implement an automated `L3` paired context-fork evaluation harness wrapping [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py) and `code/code_manipulation/` that pairs randomized `(c_shared, c_alt)` rubric probes with empirical 4-context CHSH score estimation (`score(p)`), testing whether `L1+L2+L3` gating isolates `ContextFork` and `CovertSteeringAt` cases across unseen adversarial prompts without increasing false-positive malice attributions against `ErrorAt`.

---

### Companion Cross-References

- Lean 4 presentation & manipulation kernel: [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean)
- Next domain chapter (3-level manipulation operator calculus): [02_higher_order_manipulation_calculus.md](02_higher_order_manipulation_calculus.md)
- Generalized starvation drives & SF-86 empirical telemetry: [03_starvation_drives_and_sf86_seams.md](03_starvation_drives_and_sf86_seams.md)
- Programme perception divergence & claims ledger: [../programme/perception_divergence.md](../programme/perception_divergence.md) · [../programme/claims.md](../programme/claims.md)
- Cross-substrate specification & exemplars: [../councils_and_sf86_stats/sf86_cross_substrate_schema.json](../councils_and_sf86_stats/sf86_cross_substrate_schema.json) · [../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json](../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json)
