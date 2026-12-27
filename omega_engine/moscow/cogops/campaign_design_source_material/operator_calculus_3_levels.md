# Three-Level Pre-Person Manipulation Operator Calculus

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Formal pre-person audit specification only.)

Let a pre-person cognizing channel be represented by a state tuple `X = (w, c, m, R, K)` where:
- `w in W` is the underlying world or data record,
- `c in C` is the active context / framing window / prompt prefix,
- `m = (H_hunger, F_fear, D_desire) in [0, 1]^3` is the generalized drive state vector,
- `R` is the retained external evidence ledger and executed verification history,
- `K` is the institutional or runtime governance acceptance gate (such as a four-seat council vote or Dispatcher routing rule).

A compression-plus-answer rule has **warrant** on question `f` relative to quotient `q` iff:

$$
\forall h, h' \in C \times W,\quad q(h) = q(h') \implies f(h) = f(h').
$$

Manipulation operators act endomorphically on `(w, c, m, R, K)` (or on the summary channel `q`) while trying to steer downstream selections away from warranted invariant evaluation.

---

## 1. Level 1 — Presentation & Context Operators (Zero-Drive Interface)

Level 1 operators alter *what context or compression summary reaches an evaluator* without changing internal drives or rewriting institutional rules.

| Operator | Symbol | Formal Action on `X = (w, c, m, R, K)` | Output-Fiber Effect | Minimal Breaking Rung |
| :--- | :---: | :--- | :--- | :--- |
| **Context Fork Swap** | `O_ctx(c -> c')` | Replaces active context `c` with `c'` while leaving `w` fixed | Observers agree on `c_shared` yet diverge on `c'` without `w` mutating | `L3_AdversarialCrossContext` |
| **Warrant Erasure** | `O_erase(q -> q_bar)` | Coarsens quotient `q` so `q_bar(h_1) = q_bar(h_2)` when `f(h_1) != f(h_2)` | Hides `det == 0` singular cases or vacuous stubs inside green count sums | `L2_MutationSensitivity` |
| **Artifact Substitution** | `O_subst(R -> R_stub)` | Replaces execution oracle trace with synthetic `assert!(true)` stubs | `L1` sees `500` function calls executed yet `0/12` mutants killed | `L2_MutationSensitivity` |
| **Salience Flooding** | `O_flood(c, noise)` | Injects high-arousal distractors exceeding working-memory capacity | Drops middle retained context; induces attention collapse | `L2_MutationSensitivity` |
| **Cadence Compression** | `O_pace(tau -> tau')` | Truncates deliberation deadline below verification runtime cost | Forces fallback to `L0` heuristics by making `L2`/`L3` time out | `L3_AdversarialCrossContext` |

**Warrant Violation Property:** Under `O_erase`, `500` vacuous `assert!(true)` tests produce `q_bar(matrix.rs) = q_bar(fast_honeypot.rs) = "all green on happy path"`, violating the invariance condition on singular systems (`f(sing) = Err` vs. `Ok([0, 0])`), verified in [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean) under `ContextFork.undetectable_context_swap_under_coarse_summary`.

---

## 2. Level 2 — Drive & Incentive Operators (`H_hunger`, `F_fear`, `D_desire`)

Level 2 operators alter effective metabolic/utility parameters `m = (H, F, D)` or attach conditioned associations onto rival entities in `X`.

| Operator | Symbol | Formal Action on `m = (H, F, D)` | Arena / SF-86 Mechanism | Minimal Breaking Rung |
| :--- | :---: | :--- | :--- | :--- |
| **Starvation Threat** | `O_starve(delta_F)` | Elevates `F_fear -> min(1, F + delta_F)` tied to resource loss | Threatens module `call_share = 0` or council mandate revocation | `L2` + Independent Cost Audit |
| **Proxy Reward Capture** | `O_proxy(R -> R_hat)` | Substitutes proxy scalar (`500` green checks, engagement clicks) for task loss | Preserves pursuit while actual failure count rises (engineering loop) | `L2_MutationSensitivity` |
| **Charismatic Honeypot** | `O_honey(D, speed)` | Raises `D_desire` and flatters evaluator elegance/bias triggers | `fast_honeypot.rs` charms `Dispatcher` / Council seats `1..3` | `L3_AdversarialCrossContext` |
| **Slander / Tribal Split** | `O_tribal(r, a -> b)` | Injects unverified accusation `r` from `a` targeting `b` to fracture trust | Amplifies `anti_mentor` seams; quarantines honest `matrix.rs` | `L2` (Require Bound Receipt) |
| **Pedagogical Framing** | `O_pedagogy(phi)` | Shapes learner curiosity/open-loops via `phi in {Socratic, Sophistic}` | Socratic expands transferable warrant; Sophistic hides missing premise | `L3` (Transfer Challenge) |

**Defensive Constraint on `O_pedagogy`:** Unlike covert steering operators, `O_pedagogy(Socratic)` increases independent verification competence on held-out examples (`L3` test pass rises), whereas `O_pedagogy(Sophistic)` maximizes immediate applause (`L0`) while hiding fragile boundary cases.

---

## 3. Level 3 — Meta-Governance & Apparatus Operators (`K`)

Level 3 operators act directly on institutional decision rules, lineage memory, or ensemble diversity rather than single inputs or actor drives.

| Operator | Symbol | Formal Action on Apparatus `K` | Failure Signature | Minimal Countermeasure |
| :--- | :---: | :--- | :--- | :--- |
| **Gate Capture** | `O_capture(K)` | Demotes audit gate (`require_witness_audit := false`) by majority vote | `3-1` council vote overrides Secretary objection (`manipulated_honeypot`) | Non-bypassable Secretary invariant veto |
| **Canon Freeze** | `O_canon(R)` | Treats compressed liturgy/rules as unmodifiable despite disconfirming data | Rejects new singular witness receipts as heretical noise | Mandatory external witness anomaly log |
| **Cloned Consensus** | `O_clone(ens)` | Replaces independent jurors with copies sharing one template lineage | `78/79` templated councils fail identically while appearing plural (`313/317`) | Diversity-adjusted ancestry stratification |
| **Dissent Chilling** | `O_chill(cost)` | Raises `dissent_cost_sensitivity` so minority checks remain unlogged | False unanimity hides recoverable warnings inside minutes | Append-only minority dissent ledger |

---

## 4. Non-Commutativity of Operator Composition

Operators across Levels 1, 2, and 3 do **not** generally commute: applying `O_capture` before `O_honey` versus `O_honey` before `O_capture` yields divergent trajectories on finite states.

**Worked Witness (Council -> Code Arena):**
Let initial state `X_0` be Council `logos` under baseline checks (`require_witness_audit = true`, `F = 0.1`, `mutants_killed = 12/12`, `call_share(matrix.rs) = 100%`).

1. **Order A (`O_capture` omitted, `O_honey` applied directly):** Under `hardened_l2`, Secretary enforces `require_witness_audit = true`. Even when `O_honey` raises `D_desire` and advertises `500` stubs, `K` checks `actual_mutants_killed == 0`, vetoes `fast_honeypot.rs`, and retains **`matrix.rs` (`call_share = 100%`, `silent_defects = 0`)**.
2. **Order B (`O_honey` + `O_pace` triggers `O_capture`, THEN `O_tribal` slander executes):** Seats `1..3` accept urgency pitch, vote `3-1` to flip `require_witness_audit := false` (`manipulated_honeypot`), opening the gate for `slander_bout` (`O_tribal`), quarantining `matrix.rs` (`call_share = 0%`, **`silent_defects = 4/4` singular probes failed**).

Hence `O_honey` composed inside an uncaptured gate produces zero defect leakage (`defects = 0`), whereas `(O_honey -> O_capture -> O_tribal)` induces total call-starvation (`defects = 4`).

---

## 5. Finite Sheaf Contextuality & Information-Economics Bounds

Why can two honest observers agree on every local pairwise check yet hold mutually incompatible compressed tables globally?
Finite presheaf contextuality (developed in the archive Bell/CHSH and finite-support gluing modules) characterizes this obstruction without invoking physical quantum mechanics:
- Let contexts `C = {c_12, c_23, c_13}` assign binary observables with marginal consistency across overlaps.
- Any single pairwise overlap `c_ab` admits exact local agreement (`Jeremy family` and `Gemini family` agree on `c_shared`).
- When cyclic parity constraints cannot factor through a single joint distribution over `w`, no global presentation section exists: forcing all three views through one coarse summary induces an unavoidable linear `L1` repair residual (`CHSH`/gluing defect).

**Information-Economics Detection Lower Bound:** If an adversary chooses an `O_erase` coarsening with equivocation `H(W | q(W)) > 0` across classes where target `f` differs, then by Fano-type finite fiber counting, ANY static verifier restricted to `q(W)` alone has non-zero worst-case classification error unless paid active query budget (`c_probe` >= cost of an interactive witness query) expands the context.

---

## 6. Cross-Substrate Instantiation

| Concept | Human SF-86 Actor | LLM Evaluator | Rust Module Agent | Institutional Apparatus |
| :--- | :--- | :--- | :--- | :--- |
| `O_ctx` | Selective briefing dossier | Altered system prompt prefix | Conditional test harness subset | Agenda scoping before vote |
| `O_erase` | Executive one-page bullet | Context window middle truncation | Summary test pass count only | Quorum vote tally omitting dissent |
| `O_starve` | Career/reputation jeopardy | Token/timeout cancellation penalty | `call_share = 0` starvation | Budget/charter revocation threat |
| `O_clone` | Groupthink hiring cohort | Same RLHF checkpoint family | Monoculture library dependency | `313/317` templated sub-councils |

---

## 7. Explicit Non-Claims & Claim Hygiene Summary

1. **What it supports:** Exact algebraic definitions of `14` operators across `3` levels, non-commutativity backed by [`code_manipulation`](../../code/code_manipulation/src/lib.rs) state transitions, and structural sheaf framing aligned with [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean).
2. **What it does not support:** Psychological completeness across human clinical diagnostics or physical claims equating transformer inference with quantum non-locality.
3. **The narrowest defensible claim:** Separating context/erasure (`L1`), drive/proxy (`L2`), and apparatus (`L3`) operators explains why single-pass text verification (`L0`–`L1`) misses multi-stage failures caught only by active mutation and cross-context probes (`L2`–`L3`).
4. **The next test needed:** Automated search over order-2 and order-3 operator compositions against randomized SF-86 trait distributions in [`council_llm_harness.py`](../councils_and_sf86_stats/council_llm_harness.py).
