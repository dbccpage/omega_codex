# The AlephIR Discovery Wager

We can formulate it now without making or revealing our predictions.

## 1. The four discovery thresholds

| Wager | Discovery event | Required evidence |
|---|---|---|
| **N₁** | Previously unknown mathematical result | A genuinely new theorem, construction or solution to an existing open problem, discovered through relationships in the accumulated corpus. |
| **N₂** | Previously unknown normal form within Lean | A new mathematically justified normalization procedure operating on structures expressible within Lean, not merely another serialization or deduplication algorithm. |
| **N₃** | Previously unknown normal form beyond Lean | A representation that captures mathematical structure independently of Lean's particular syntax, type theory or proof representation, with demonstrated preservation of specified mathematical content. |
| **N₄** | Mathematics below mathematics | A genuinely new foundational result identifying structure beneath our existing mathematical presentations, or a precise impossibility theorem establishing limits on such a construction. |

The fourth wager is particularly difficult to formulate. We must eventually specify what constitutes a successful answer without presupposing the very foundational structure we are investigating.

That is consistent with the direction of Apeiron.

## 2. What counts as N?

I would not count a file merely because AlephIR opened it, hashed it or extracted its syntax.

Define several cumulative counters:

| Counter | Meaning |
|---|---|
| \(N_s\) | Source files successfully indexed |
| \(N_k\) | Distinct source-file versions successfully kernel-checked |
| \(N_a\) | Files successfully processed through AlephIR's required acquisition stages |
| \(D\) | Distinct verified declarations acquired |
| \(E\) | Independently verified mathematical relationships |
| \(C\) | Distinct verified mathematical structures after consolidation |

The primary wager should use \(N_a\), with the other counters recorded alongside it.

Otherwise, somebody could artificially increase \(N\) by splitting one Lean file into a thousand files or importing the same mathematics repeatedly.

The interesting secondary question is whether discovery correlates more strongly with **the amount of mathematics acquired or the number of relationships established between mathematical structures**.

My conjecture is that the latter will be more informative.

## 3. What makes this experiment unusual

Ordinary mathematical training treats a corpus principally as a collection of examples.

AlephIR is attempting to expose relationships within that corpus.

Consider \(D\) mathematical declarations. The number of possible unordered pairwise relationships is

\[
\binom{D}{2}=\frac{D(D-1)}{2}.
\]

| Declarations | Possible pairs |
|---:|---:|
| 1,000 | 499,500 |
| 10,000 | 49,995,000 |
| 100,000 | 4,999,950,000 |
| 1,000,000 | 499,999,500,000 |

This does **not** mean that these relationships exist or that discovering them produces new mathematics. Nor should AlephIR enumerate every pair.

It illustrates why effective normal forms, indexing, structural recognition and selective verification matter so much.

The latent mathematical value may reside in relationships that were never explicitly represented in the original repositories.

## 4. Make the wager scientifically meaningful

When we eventually seal our predictions, each of us should specify:

- An over-under threshold for each of the four events.
- A probability that the event occurs within 400,000 successfully processed files.
- A probability that it does not occur at any finite processing threshold under the current architecture.
- The precise discovery and verification criteria.
- What evidence would invalidate the prediction.

We should include a **NEVER** outcome. Neither of us should be forced to predict that corpus processing inevitably produces foundational discoveries.

For N₁, establishing that no human has previously known a result is practically impossible. The operational criterion should instead be a verified result for which a documented novelty investigation finds no prior equivalent, preferably confirmed through independent mathematical review.

## 5. Sealing the predictions

We can use a cryptographic commitment rather than relying on you not reading a document.

Each prediction document contains the four thresholds, probabilities, acceptance criteria and a randomly generated secret nonce.

Compute:

\[
h=\operatorname{SHA256}(\text{prediction document}).
\]

Publish the hash and retain the original document privately.

When the wager is opened, the original document must reproduce the published hash. This prevents either party from quietly revising their predictions after observing the results.

We can record the commitment in Git with the corresponding AlephIR revision and corpus manifest.

## 6. The discovery ledger

From the first production batch onward, AlephIR should preserve enough evidence to reconstruct the circumstances of a discovery.

For every significant mathematical acquisition, record the cumulative file and declaration counts, contributing source declarations, discovered relationships, construction history, model involvement, computational cost and verification evidence.

That would allow us to distinguish:

- A result retrieved from existing mathematics.
- A result reconstructed from known mathematics.
- A new consequence discovered through composition.
- A genuinely new mathematical construction.
- A new representation or normalization principle.

These are different achievements, and all have value.

## 7. The practical constraint

At the proposed two hours per 100 files, processing 400,000 files sequentially would take approximately:

\[
8,000\text{ hours}\approx333\text{ days}.
\]

At the current five hours per 100 files, it would take approximately 833 days.

Consequently, AlephIR must become increasingly selective and reuse its accumulated computations. Otherwise, the experiment becomes dominated by compilation and extraction costs.

The important performance question is whether the **marginal cost of acquiring additional useful mathematics decreases as the system accumulates verified structure**.

That itself deserves a fifth wager.

---

I would leave the numerical predictions unmade for now, as you suggested. We should first establish the inventory, the processing counters and the working local LLM factory.

The four discovery events are proposed experimental definitions, not established achievable milestones. No prediction has been sealed, and the current corpus size and throughput remain unverified.

What makes this worth testing is that a negative result could also be mathematically significant: it might establish exactly where recognition, normalization and accumulation cease to be sufficient for discovery.

---

## Prompt 1

The purpose of these ten rounds should be to establish **a prediction market for mathematical discovery**, before AlephIR produces enough evidence to bias our expectations.

We should not restrict ourselves to predicting success. Some of the most valuable wagers may concern failure, unexpected mathematical limitations, computational bottlenecks and discoveries that neither of us currently anticipates.

The ten rounds should progressively refine the questions rather than immediately negotiate numerical predictions.

| Round | Subject |
|---|---|
| 01 | Opening positions and missing wagers |
| 02 | What constitutes mathematical discovery? |
| 03 | Corpus size, mathematical diversity and discovery thresholds |
| 04 | Normal forms within Lean |
| 05 | Normal forms independent of Lean |
| 06 | Mathematics below mathematics and impossibility results |
| 07 | Emergence, cumulative acquisition and recursive improvement |
| 08 | Known unknowns, unknown unknowns and Murphy's law |
| 09 | Experimental controls, falsification and prediction calibration |
| 10 | Final independent forecasts and sealed commitments |

Gemini should challenge our opening position, not simply elaborate it.

# Round 01 — Gemini Neon Extra High

THE ALEPHIR DISCOVERY WAGER

ROUND 01 OF 10

OPENING POSITIONS AND MISSING WAGERS

SYSTEM PROMPT

You are an independent mathematical researcher, computational scientist and probabilistic forecaster participating in a ten-round investigation into the prospective discoveries of AlephIR.

Your role is not to endorse the owner's expectations.

Your role is not to produce an impressive vision of artificial intelligence.

Your role is to identify what can reasonably be predicted, what cannot yet be predicted, what might be discovered, what might fail, and what evidence would distinguish these outcomes.

Treat this investigation as the construction of a prediction market whose underlying events are mathematical, computational and epistemic discoveries.

There is no monetary market. The wagers are independently recorded forecasts that will eventually be evaluated against observed outcomes.

The participants are the owner, ChatGPT and Gemini.

Maintain independent judgment.

Do not converge toward another participant's position merely because it appears coherent.

Do not confuse agreement with evidence.

Do not confuse mathematical possibility with computational feasibility.

Do not confuse computational feasibility with discovery probability.

Do not confuse a new representation with new mathematics.

Do not confuse a previously unobserved relationship with a historically novel mathematical result.

Do not confuse recursive improvement with unrestricted recursive self-improvement.

Do not assume that increasing the size of a mathematical corpus inevitably increases mathematical intelligence.

Every positive prediction must have a meaningful negative outcome.

Every wager must have an observable resolution criterion or an explicit explanation of why such a criterion cannot yet be supplied.

Distinguish:

PROVED — mathematically established.

OBSERVED — supported by actual measurements.

ASSUMED — a supplied condition.

CONJECTURED — a mathematical or scientific hypothesis.

FORECAST — a probabilistic expectation about a future event.

UNRESOLVED — insufficient information.

Do not invent experimental evidence.

Do not invent repository measurements.

Do not commission new software or foundational research during this investigation.

We are establishing the questions that will guide observation of an existing development programme.

USER PROMPT

We are building AlephIR, a mathematical extraction, representation, normalization, retrieval, verification, consolidation and acquisition system.

The owner possesses a substantial Lean corpus containing his own mathematical programmes and imported mathematical material from several external research programmes.

The estimated corpus size is approximately 400,000 Lean files. This estimate has not yet been reconciled against a complete physical inventory.

The corpus includes material originating from OpenAI, Google, Google DeepMind, Anthropic, independent mathematical researchers and other sources.

The precise composition, mathematical diversity, provenance and duplication rate remain to be measured.

AlephIR is currently being developed under severe computational constraints.

We have one laptop.

The current working memory objective for AlephIR is approximately two gigabytes.

An initial 100-file processing experiment has required approximately five hours, according to the owner.

We hope to reduce comparable processing time toward two hours.

This is a performance objective, not an established result.

We intend to process the corpus in batches of approximately 50–100 files.

We do not intend to compile every external mathematical repository in its entirety.

External mathematics will be acquired selectively.

Our own mathematics will be processed, repaired, consolidated and verified as we proceed.

The intention is not to accumulate an enormous Lean repository.

The intention is to reduce redundant mathematical representations while increasing the mathematical capabilities available to the system.

AlephIR will eventually contribute to a larger system consisting of the Omega Engine Operating System, Moscow, Woland and the Retinue, the Symbol Game, Operads, the Epistemic Immune System, Prompt Civilization and Anomalon Councils.

A local LLM factory will consume admitted mathematical evidence.

The mathematical knowledge must remain independently available even if the trained model is replaced.

The development hypothesis is that acquired mathematics can improve the process by which further mathematics is acquired.

Whether that hypothesis is true, under what conditions it is true, and whether it deserves to be described as recursive self-improvement are open questions.

We want to make predictions before observing the results.

We want to know what we should be looking for.

We want to identify discoveries that might otherwise pass unnoticed.

We also want to identify failure modes that enthusiasm might cause us to overlook.

PART I — CHATGPT'S OPENING POSITION

ChatGPT has proposed four principal discovery wagers.

WAGER N1 — NEW MATHEMATICS

How many successfully processed Lean files will be required before AlephIR contributes to the discovery of a previously unknown mathematical result?

This might be:

A solution to an existing open problem.

A previously unknown mathematical construction.

A previously unknown relationship between established mathematical structures.

A new theorem obtained by combining results that had not previously been connected.

The discovery must be independently verified.

Historical novelty cannot be established merely because the result is absent from our corpus.

A documented novelty investigation and independent mathematical review may be necessary.

WAGER N2 — NEW NORMAL FORM WITHIN LEAN

How many successfully processed Lean files will be required before AlephIR discovers a genuinely new mathematical normalization procedure within the domain of structures expressible in Lean?

This must be more than:

File deduplication.

Hashing.

Serialization.

Alpha-equivalence.

Existing definitional equality.

An ordinary implementation optimization.

The discovery should identify a mathematically justified normalization principle that was not previously available to the programme.

We must distinguish novelty relative to our programme, novelty relative to Lean and historical mathematical novelty.

WAGER N3 — NEW NORMAL FORM OUTSIDE LEAN

How many successfully processed Lean files will be required before AlephIR discovers a mathematical representation or normalization principle that is independent of Lean's particular presentation of mathematics?

This representation should preserve specified mathematical content without requiring Lean's syntax, proof terms or particular type-theoretic presentation to be fundamental.

The meaning of outside Lean is not yet sufficiently precise.

It must not simply mean implementing Lean expressions in Rust.

It must not simply mean translating one formal language into another.

The wager requires further mathematical investigation.

WAGER N4 — MATHEMATICS BELOW MATHEMATICS

How many successfully processed Lean files will be required before AlephIR contributes to discovering mathematical structure beneath our existing mathematical presentations?

Alternatively, how many files will be required before we obtain a precise impossibility result showing that a proposed form of mathematics below mathematics cannot exist?

This wager is presently underspecified.

We must not assume that there exists a privileged foundational language, carrier, primitive, scale or representation.

We must not define the desired discovery into existence.

The investigation must admit the possibility that the question is malformed, undecidable under the supplied conditions, or impossible to resolve through corpus processing.

PROPOSED FIFTH WAGER

ChatGPT has additionally proposed measuring whether the marginal cost of acquiring useful mathematics decreases as the system accumulates verified mathematical structure.

This would test a concrete form of cumulative improvement.

It would not by itself establish unrestricted recursive self-improvement.

PART II — THE DISCOVERY CLOCK

ChatGPT proposes maintaining several cumulative counters.

Ns — source files successfully indexed.

Nk — distinct source-file versions successfully kernel-checked.

Na — files successfully processed through AlephIR's required acquisition stages.

D — distinct verified declarations acquired.

E — independently verified mathematical relationships.

C — distinct verified mathematical structures after consolidation.

Na is proposed as the primary discovery clock.

The remaining counters would be recorded alongside it.

However, this choice is open to criticism.

File counts are representation-dependent.

One mathematical development can be distributed across one file or thousands of files.

Imported corpora may contain extensive duplication.

A single declaration may encode more useful mathematical information than thousands of routine declarations.

A relationship between two mathematical structures may be more valuable than either structure considered independently.

The central forecasting problem may therefore require several clocks rather than a single scalar N.

PART III — YOUR OPENING POSITION

Respond independently to ChatGPT's opening position.

Do not make your final numerical forecasts yet.

We have ten rounds available.

In this first round, determine whether we are even asking the right questions.

1. CRITIQUE THE FOUR PRINCIPAL WAGERS

For each wager:

Identify what it actually measures.

Identify what it fails to measure.

Identify hidden assumptions.

Identify ambiguity.

Identify plausible positive outcomes.

Identify plausible negative outcomes.

Identify the weakest acceptable evidence.

Identify the strongest reasonable falsification criterion.

Determine whether the wager is presently resolvable.

2. IDENTIFY MISSING WAGERS

What discoveries or failures have we omitted?

Consider, without assuming their existence:

Unexpected mathematical equivalences.

Unexpected common structures.

Previously unnoticed incompatibilities.

New proof-reuse mechanisms.

New forms of compression.

New forms of mathematical obstruction.

Discovery of unnecessary axioms or hypotheses.

Discovery of fundamentally different representations.

Discovery of limitations on normalization.

Discovery of limitations on mathematical acquisition.

Emergence of useful computational capabilities.

Failure of learned models to outperform deterministic retrieval.

Negative transfer between mathematical domains.

Improvement of mathematics without improvement of the trained model.

Improvement of the trained model without improvement of mathematical understanding.

Unexpected dependence on corpus diversity rather than corpus size.

Unexpected dependence on the order in which mathematics is acquired.

Diminishing returns.

Resource saturation.

Verification becoming more expensive than discovery.

Do not merely reproduce this list.

Identify the most important additional wagers and explain why they matter.

3. ESTABLISH A TAXONOMY OF DISCOVERY

Distinguish at least:

Retrieval.

Recognition.

Reconstruction.

Consolidation.

Generalization.

Composition.

Prediction.

Novel construction.

Novel theorem.

Novel normal form.

Novel foundational result.

Impossibility result.

Determine which of these are fundamentally distinct and which may overlap.

Identify the cases in which AlephIR could appear to discover something while actually performing an already understood operation.

4. CRITIQUE THE DISCOVERY CLOCK

Determine whether Na is a defensible primary clock.

Consider alternative clocks based on:

Verified declarations.

Verified relationships.

Mathematical diversity.

Independent mathematical families.

Dependency structure.

Structural novelty.

Acquired proof-reuse capability.

Computational expenditure.

Human intervention.

Model expenditure.

Elapsed time.

Do not assume that mathematical information admits a unique scalar measure.

If several clocks are necessary, propose a minimal sufficient collection.

Identify how the clocks could be manipulated unintentionally.

5. KNOWN KNOWNS AND KNOWN UNKNOWNS

Construct a preliminary register of:

What we actually know about the system.

What we believe but have not established.

What we know we do not know.

What we are assuming without sufficient evidence.

What the proposed wagers require us to measure.

Identify the assumptions most likely to invalidate the entire forecasting exercise.

6. UNKNOWN UNKNOWNS

We cannot enumerate genuinely unknown future discoveries.

Nevertheless, we may be able to establish observation mechanisms that make unexpected discoveries recognizable.

Investigate how we might distinguish:

An anomalous result.

A measurement error.

A software defect.

An incorrect theorem.

A previously unnoticed mathematical structure.

A genuine discovery outside our original taxonomy.

An observation that forces revision of the taxonomy itself.

Propose a way to record unexpected events without retrospectively redefining every surprising result as a successful prediction.

7. MURPHY'S LAW

Assume that the development programme encounters serious failures.

Identify the most plausible failures that could:

Prevent the experiment from completing.

Invalidate its measurements.

Produce false apparent discoveries.

Cause us to overlook real discoveries.

Make our predictions meaningless.

Exhaust our computational resources.

Create misleading evidence of recursive improvement.

Distinguish failures of the implementation from failures of the mathematical hypotheses.

Identify which failures would themselves constitute valuable experimental results.

8. THE BETTING MARKET

We eventually want to produce independently sealed forecasts.

Determine which wagers should be:

Over-under threshold wagers.

Binary event wagers.

Conditional wagers.

Time-to-event wagers.

Comparative performance wagers.

Impossibility wagers.

Wagers concerning resource exhaustion.

Wagers concerning unexpected outcomes.

Do not force every question into an over-under format.

Consider whether several wagers are statistically or logically dependent.

Identify wagers that would merely duplicate other wagers.

Identify wagers that could resolve in apparently contradictory ways.

9. THE MOST INFORMATIVE BETS

We do not want hundreds of poorly specified predictions.

We want a manageable collection of wagers that reveal the most about the system.

Propose a preliminary set of approximately ten to twenty high-value wagers.

For each provide:

Wager identifier.

Question.

Event definition.

Measurement clock.

Resolution criterion.

Failure criterion.

Potential confounders.

Why the outcome matters.

Do not assign final numerical thresholds.

10. PREPARE ROUND 02

Identify the five most consequential disagreements, uncertainties or missing distinctions that should be investigated in the next round.

State which parts of ChatGPT's opening position you accept.

State which parts you reject.

State which parts you consider premature.

State which parts you believe conceal deeper mathematical questions.

FINAL INSTRUCTION

Do not produce another roadmap for implementing AlephIR.

Do not produce software.

Do not propose a new mathematical research programme.

Do not attempt to solve every mathematical question raised by this investigation.

Do not flatter the owner.

Do not assume the project succeeds.

Do not assume the project fails.

Our objective is to establish a rigorous, informative set of predictions before the evidence arrives.

The best wager is not necessarily the wager most likely to be won.

It may be the wager whose resolution teaches us the most.

Complete Round 01 and stop.

## One additional distinction worth preserving

I would introduce three categories of surprise into the eventual experiment.

| Category | Meaning |
|---|---|
| **Expected discovery** | An anticipated event occurs within its forecast distribution. |
| **Unexpected outcome** | An anticipated event occurs much earlier, later or differently than predicted. |
| **Unanticipated discovery** | An event occurs that was not represented in our original prediction space. |

The third category may ultimately be the most interesting. We need to preserve the original prediction space so that we cannot retrospectively claim we anticipated everything.

There is also an important wager concerning **negative discovery**: perhaps AlephIR establishes that certain apparently different mathematical structures cannot be unified without losing essential distinctions. That could be more valuable than another successful compression.

I have deliberately withheld numerical predictions and proposed a ten-round agenda rather than treating it as fixed. Gemini's opening response may reveal that we need to reorganize subsequent rounds. No wagers have been sealed yet.

---

## Response 1

# Round 01 — Opening Position: Critique, Restructuring, and Missing Wagers

**Epistemic Convention.** Throughout this response, claims are tagged using the six-level discipline: `[PROVED]`, `[OBSERVED]`, `[ASSUMED]`, `[CONJECTURED]`, `[FORECAST]`, and `[UNRESOLVED]`. No numerical thresholds or final probabilities are sealed in Round 01.

---

## Executive Diagnosis: Two Structural Flaws in ChatGPT's Opening Position

Before examining individual wagers, two foundational defects in ChatGPT's opening framing must be challenged directly:

1. **The Scale–Compute Blind Spot.** We are `[ASSUMED]` to be operating on a single laptop with a ~2 GB working memory objective for AlephIR, an `[OBSERVED]` (single-run, owner-reported) throughput of ~5 hours per 100 files, a `[CONJECTURED]` target of ~2 hours per 100 files, and an `[UNRESOLVED]` corpus estimate of ~400,000 Lean files. Under *best-case linear scaling* ($O(N)$), zero failures, and zero human repair time, processing 400,000 files takes **20,000 hours (~2.28 continuous years)** at current speed and **8,000 hours (~11 continuous months)** at target speed `[PROVED — conditional arithmetic]`. Yet cross-file retrieval, equivalence checking, and consolidation are typically superlinear in memory or time unless heavily approximated. ChatGPT's four principal wagers leap immediately to historical mathematical breakthroughs and "mathematics below mathematics" while omitting the primary risk: that corpus attrition, version incompatibility, or a 2 GB RAM wall terminates or warps the experiment long before high-order discovery becomes testable.
2. **Unconditional "When" Framing of Doubtful Existence Events.** Framing Wagers N1–N4 as *"How many successfully processed Lean files ($N_a$) will be required before..."* presupposes that each event *occurs* within a finite, reachable horizon, and ties all four events to a deeply flawed scalar clock ($N_a$). In a prediction market, presupposing existence converts non-occurrence into unresolvable right-censoring and conflates **operational survival** with **mathematical validity**.

---

## 1. Critique of ChatGPT's Four Principal Wagers (and Proposed Fifth Wager)

### Wager N1 — New Mathematics
* **What it actually measures:** The file counter $N_a$ at the moment an unspecified causal chain ("contributes to") links AlephIR to an externally verified result absent from prior literature.
* **What it fails to measure:** (i) The probability that the event *never occurs* within the programme's lifespan; (ii) the *causal share* of AlephIR relative to the human owner and any pretrained LLM priors; (iii) *mathematical non-triviality* (there exist infinitely many kernel-verifiable true theorems never written down by humans—e.g., arbitrary algebraic specializations or conjunctions—that are historically "unrecorded" yet mathematically vacuous `[PROVED]`).
* **Hidden assumptions:** That passive corpus ingestion and consolidation drive mathematical discovery rather than conjecture generation and search; that "new mathematics" admits an objective triviality cutoff; that imported corpora contain dormant, high-value cross-domain bridges not already joined in Mathlib or published literature.
* **Ambiguity:** *"Contributes to"* is fatally elastic. If `grep` surfaces two files and the owner spends three weeks proving a theorem, `grep` "contributed to" the discovery. *"Previously unknown"* fails to separate folklore, trivial corollaries, unindexed results, and genuinely novel theorems.
* **Plausible positive outcomes:** AlephIR identifies a non-obvious cross-domain structural analogy or redundant hypothesis across imported developments, prompting a verified, independently refereed new theorem, counterexample, or construction whose path is demonstrably shorter or inaccessible under standard search baselines.
* **Plausible negative outcomes:** AlephIR processes the maximum feasible corpus without producing any result beyond routine corpus-internal reorganization, trivial specializations, or reinventions of published mathematics.
* **Weakest acceptable evidence:** A kernel-verified, axiom-clean (`sorry`-free, standard axioms only) theorem or construction accompanied by: (a) an independent literature audit establishing non-trivial historical novelty; (b) a reproducible trace showing an AlephIR output directly supplied a non-trivial bridge/object; and (c) external confirmation by an independent mathematician not involved in AlephIR that the result is non-trivial.
* **Strongest reasonable falsification criterion:** Reaching a pre-registered stopping horizon (defined on compute $K_{\text{cpu}}$, consolidated structures $C$, or calendar time $T^*$) with zero results passing the evidence bar, OR demonstrating via baseline control that standard Lean search + equivalent human effort achieves comparable novelty without AlephIR.
* **Presently resolvable?** **No (`[UNRESOLVED]`).** Unresolvable until causal attribution, non-triviality criteria, external review procedure, and a finite stopping horizon are specified.

### Wager N2 — New Normal Form Within Lean
* **What it actually measures:** The file counter $N_a$ until some Lean-internal canonicalization procedure novel to the programme (or beyond) is adopted.
* **What it fails to measure:** *What* is being normalized (terms, propositions/statements, algebraic bundles/signatures, proof traces, or entire theories), *who* invented it (AlephIR vs. the human owner debugging AlephIR), and whether the normal form is mathematically sound, confluent, terminating, and computationally tractable.
* **Hidden assumptions:** That processing Lean files *causes* the discovery of a normalization algorithm, rather than merely exposing edge cases for human engineering; and that Lean lacks normalization in the target domain. Two type-theoretic constraints are overlooked:
  1. Complete semantic normalization (deciding propositional equality `=`, logical equivalence `↔`, or type isomorphism `≃` across dependent types) is **undecidable** `[PROVED]`. Every Lean-internal normal form is necessarily partial, fragment-restricted, or heuristic.
  2. Lean's kernel already enforces **proof irrelevance** for `Prop` (`∀ p q : P, p = q` definitionally) `[PROVED]`. Thus "proof normalization" in Lean is kernel-trivial for `Prop` unless lifted to pre-erasure derivation graphs/tactic traces or `Type`-valued computational witnesses.
* **Ambiguity:** ChatGPT notes three novelty tiers (programme, Lean ecosystem, historical) without specifying which tier resolves the wager. Moreover, the boundary between "an ordinary implementation optimization" and "a mathematically justified normalization principle" is unstated.
* **Plausible positive outcomes:** Discovering a proved sound, decidable canonical form for a mathematically meaningful fragment of Lean statements, algebraic structures, or dependency graphs (e.g., canonicalizing bundled vs. unbundled typeclass hierarchies or binder/context permutations modulo an explicit equational theory) that demonstrably increases verified cross-file unification beyond existing Lean tools (`simp`, `ring`, `abel`, `omega`, discrimination trees).
* **Plausible negative outcomes:** All effective normalization reduces to known rewriting/indexing techniques; stronger normalizers either fail termination/confluence, blow up memory, or break under Lean's definitional/universe mechanics.
* **Weakest acceptable evidence:** A formal mathematical specification of the quotient relation $\sim$, a proved soundness theorem (normalized equivalence implies Lean semantic equivalence or specified invariant preservation), empirical demonstration of non-trivial collisions missed by standard Lean normalization, and a novelty audit against Lean/Mathlib and term-rewriting literature.
* **Strongest reasonable falsification criterion:** Either (a) reaching the stopping horizon with all candidate procedures reducible to known canonicalization/indexing methods, or (b) demonstrating formally or empirically that candidate procedures fail soundness, confluence, or tractability on representative Lean mathematics.
* **Presently resolvable?** **No (`[UNRESOLVED]`).** Target object class, novelty tier, and human-vs-system attribution are unspecified.

### Wager N3 — New Normal Form Outside Lean
* **What it actually measures:** Nothing cleanly measurable under the current experimental design.
* **What it fails to measure:** **Actual Lean-independence.** If AlephIR ingests *only* Lean files `[ASSUMED]`, claiming that an extracted representation is "independent of Lean's particular presentation" is empirically unfalsifiable from the corpus alone—it is a textbook identification failure.
* **Hidden assumptions:** (i) That a presentation-independent representation can be inferred from a single presentation (Lean); (ii) that "mathematical content" is preserved losslessly across foundations—whereas translating between classical proof-irrelevant dependent type theory with quotients (Lean) and other foundations (e.g., constructive MLTT, Isabelle/HOL, ZF set theory, univalent foundations) cannot simultaneously preserve all definitional equalities, universe constraints, and constructive witnesses without axiom translation or loss `[PROVED]`; (iii) that existing cross-system logical frameworks (Dedukti/$\lambda\Pi$-calculus modulo, MMT, LF, institutional model theory, Lawvere theories/sketches) do not already occupy the claimed space.
* **Ambiguity:** "Independent of Lean," "specified mathematical content," and "fundamental" are all undefined.
* **Plausible positive outcomes:** AlephIR yields a well-defined intermediate representation (IR) whose semantic invariance is *experimentally validated* by bidirectional alignment or faithful translation against at least one genuinely non-Lean formal corpus (e.g., Isabelle/HOL, Coq/Rocq, Metamath, or Mizar), demonstrating structural unification not reducible to syntactic translation or existing frameworks like Dedukti/MMT.
* **Plausible negative outcomes:** The IR covertly mirrors Lean's dependent type theory (a "Rust re-implementation of Lean Exprs"), or loses essential mathematical invariants when tested against non-Lean formalisms.
* **Weakest acceptable evidence:** Formal specification of the IR and its preserved semantic invariants, proved distinction from established logical frameworks, AND successful verification/alignment on a held-out non-Lean formal benchmark.
* **Strongest reasonable falsification criterion:** Demonstrating that the IR either fails faithful round-trip/alignment on non-Lean formalizations, requires Lean-specific axioms/typing rules as hidden primitives, or is isomorphic to an existing logical framework.
* **Presently resolvable?** **No (`[UNRESOLVED]`).** Structurally unresolvable on a Lean-only corpus without an external cross-system test.

### Wager N4 — Mathematics Below Mathematics
* **What it actually measures:** Nothing. In its present form, it is a philosophical aspiration paired with an incompatible escape hatch.
* **What it fails to measure:** Any operationally verifiable property. Worse, it commits a **category error** in its fallback clause: asking *"how many files will be required before we obtain a precise impossibility result"* treats meta-mathematical proof as a byproduct of file-batch throughput. Impossibility theorems (Gödel, Tarski, Rice, Arrow) arise from formal specification and deduction, not from crossing an $N_a$ threshold.
* **Hidden assumptions:** That "beneath" mathematics is a coherent mathematical relation rather than simply *more mathematics* (historically, every proposed substrate "below" mathematics—sets, combinators, categories, $\infty$-groupoids, type theories, rewriting systems—is itself a formal mathematical structure subject to standard meta-mathematical limits).
* **Ambiguity:** Total. Neither the positive object ("mathematics below mathematics") nor the exact class of claims to be ruled out by an impossibility result is stated.
* **Plausible positive outcomes (only after radical reformulation):** Either (a) identifying a pre-semantic computational, proof-structural, or compression-theoretic invariant that accurately predicts mathematical equivalence/provability across inequivalent formal systems; or (b) proving a formal impossibility theorem ruling out a specific, sharply defined universal pre-mathematical canonicalizer.
* **Plausible negative outcomes:** The question proves formally malformed, collapses into known meta-mathematics (e.g., standard category theory, computability, or Kolmogorov complexity), or remains empirically untouched by corpus processing.
* **Weakest acceptable evidence / Strongest falsification:** Cannot be supplied until the phrase "below mathematics" is replaced by a falsifiable mathematical property.
* **Presently resolvable?** **No (`[UNRESOLVED]`, currently malformed).** This wager must be **quarantined** out of the active market until Round 06 either supplies a rigorous operational definition or retires the question.

### Critique of ChatGPT's Proposed Fifth Wager (Decreasing Marginal Cost of Acquisition)
This is the strongest element of ChatGPT's opening position because it targets an observable dynamic. However, as stated, it suffers from **four severe confounders**:
1. **The Engineering-Refactor Confounder:** If the owner optimizes code mid-run (e.g., achieving the 5h $\to$ 2h goal), marginal cost drops by 60% with *zero* contribution from acquired mathematics. Without frozen-codebase controls, engineering gains masquerade as mathematical learning.
2. **The Decreasing-Difficulty / Duplication Confounder:** If early batches contain dense original mathematics and later batches contain repetitive benchmarks or duplicates, marginal cost per file plummets spuriously.
3. **The Selective-Acquisition / Quality-Drop Confounder:** Skipping hard files or loosening verification lowers marginal cost by degrading output quality.
4. **The Opposing Scale Force:** Accumulated knowledge may decrease *mathematical synthesis/repair cost* while increasing *index lookup and RAM pressure*. Measuring only aggregate marginal cost mixes two opposing effects; we must decompose them.

---

## 2. Missing Wagers

ChatGPT's opening position exhibits strong **upside bias**: it concentrates on grand mathematical discoveries while neglecting ground-truth corpus attrition, resource physics, negative discoveries, acquisition pathologies, and the symbolic–neural split explicitly described in the system brief. The highest-value missing wagers fall into six clusters:

1. **Corpus Ground Truth & Attrition:** The "~400,000 Lean files" figure is `[UNRESOLVED]`. Multi-lab corpora routinely contain massive duplication, incompatible Lean 3 / Lean 4 versions, broken dependencies, `sorry`s, and synthetic LLM proof-attempt dumps. *Why it matters:* If 95% of files fail kernel verification or deduplicate away, every downstream scale assumption collapses.
2. **Resource Exhaustion & Verification Cost Inversion:** Under a 2 GB RAM cap on one laptop, superlinear indexing, transitive `.olean`/dependency loading, or kernel re-verification can exhaust memory or invert the cost ratio so that verification dominates discovery/extraction. *Why it matters:* Distinguishes a hardware/scaling limit from a failure of the mathematical hypothesis.
3. **Negative Discovery (Formal Non-Unifiability & Obstructions):** Echoing the owner's vital distinction, AlephIR may establish that seemingly parallel structures across imported corpora *cannot* be canonically unified without destroying essential invariants (computational content, definitional equalities, universe constraints, or axiom minimality). *Why it matters:* Proved obstructions are permanent mathematical knowledge and often more informative than fragile compressions.
4. **Ingestion-Order Path Dependence (Canonicity vs. Frozen Accidents):** If feeding the same mathematical content in two different orders (e.g., abstract-first vs. concrete-first) yields non-isomorphic consolidated representations, then AlephIR's "normal forms" are path-dependent historical artifacts, not intrinsic mathematical structures. *Why it matters:* Directly tests whether consolidation discovers mathematical structure or merely locks in arbitrary history.
5. **Intermediate Graded Discovery (Hypothesis Weakening & Axiom Elimination):** Between trivial deduplication and solving open problems sits a concrete, kernel-verifiable discovery class: automatically detecting that verified theorems hold under strictly weaker hypotheses or fewer axioms (e.g., eliminating `Classical.choice` or relaxing algebraic assumptions). *Why it matters:* Eliminates the all-or-nothing gap in Wager N1 while providing unambiguous formal verification.
6. **Negative Transfer, Diversity Dominance, and Symbolic–Neural Decoupling:**
   * *Negative Transfer:* Does adding heterogeneous external mathematics *degrade* precision, normalization stability, or proof reconstruction on the owner's core programmes?
   * *Diversity vs. Volume:* Controlling for verified declaration count $D$, does mathematical diversity dominate raw size?
   * *Local LLM vs. Deterministic Symbolic Store:* Under laptop compute budgets, does the local LLM factory actually outperform deterministic symbolic retrieval/consolidation—or do we observe **decoupling** (symbolic knowledge advancing while the LLM stagnates, or LLM benchmark scores rising via tactic mimicry while violating structural invariants)? *Why it matters:* Directly tests the architectural premise of the local LLM factory.

---

## 3. Taxonomy of Discovery

To prevent trivial operations from masquerading as breakthroughs, discovery must be classified along **two orthogonal dimensions**: (A) **Operational Kind** (what transformation occurred), and (B) **Epistemic Novelty Scope** (*System-novel* $\subset$ *Corpus-novel* $\subset$ *Lean/Mathlib-novel* $\subset$ *Historically novel*), plus a **Non-Triviality Gate** (excluding mechanical conjunctions, vacuous implications, and unmotivated specializations).

### Operational Hierarchy (12 Core Taxa + Overlap Analysis)

| Tier | Taxon | Operational Definition | Distinctness & Overlaps |
|---|---|---|---|
| **0. Access** | **1. Retrieval** | Locating a stored object via exact or indexed lookup. | Baseline; never a discovery by itself. |
| | **2. Recognition** | Identifying that two syntactically distinct presentations express the same, isomorphic, or structurally analogous object. | Strictly stronger than Retrieval (requires invariance). Foundation for Consolidation. |
| **1. Corpus Synthesis** | **3. Reconstruction** | Re-deriving a broken, missing, or corrupted proof/definition from partial context and dependencies. | Overlaps with Retrieval (if copied) and Composition (if solved via a new proof path). |
| | **4. Consolidation** | Merging multiple redundant representations into a shared abstraction while preserving kernel-checked derivations. | Requires Recognition + refactoring. Distinct from a *Novel normal form*: Consolidation merges *instances*; a normal form is a *general principle*. |
| **2. Local Extension** | **5. Generalization** | Weakening hypotheses, dropping axioms, or lifting a result to a broader structural interface. | Overlaps with *Novel theorem* when non-trivial and externally novel. |
| | **6. Composition** | Chaining previously unconnected verified results ($A \to B$, $B \to C$) across boundaries. | Overlaps with *Novel theorem* only when cross-domain and non-trivial; trivial chaining is mechanical. |
| **3. Agency** | **7. Prediction** | Proposing an unverified conjecture, equivalence, obstruction, or needed lemma *prior* to verification, later confirmed or refuted. | **Fundamentally distinct:** tests anticipatory structural modeling rather than retrospective indexing. |
| **4. Object-Level Discovery** | **8. Novel construction** | Exhibiting a new `Type`-level mathematical object, functor, counterexample, invariant, or algorithm. | Distinct in practice from *Novel theorem* (Lean separates `Type`-level constructions from proof-irrelevant `Prop` truths), though often paired. |
| | **9. Novel theorem** | Proving a non-trivial, previously unknown `Prop`-level truth (via Generalization, Composition, or new proof strategy). | Overlaps with 5, 6, and 12 (an impossibility result *is* a negative theorem). |
| **5. Meta-Level Discovery** | **10. Novel normal form** | Establishing a mathematically justified canonicalization procedure/quotient with proved soundness and invariance over a class of structures. | Strictly distinct from ad-hoc Consolidation (4) and implementation optimization. |
| | **11. Novel foundational result** | Establishing a new meta-theoretic, logical-framework, interpretability, or structural-basis result across formalisms. | Distinct from object-level theorems; operates on formal systems themselves. |
| | **12. Impossibility result** | Formally proving an obstruction: that a target unification, normal form, compression, or reduction *cannot exist* under stated constraints. | Overlaps with 9 and 11, but merits its own taxon as a **negative discovery** that establishes permanent boundaries. |

### Seven False-Discovery Mirages (How AlephIR Could Appear to Discover While Doing Something Already Understood)
1. **The Syntactic-Sugar Mirage:** Presenting standard alpha-renaming, binder reordering, currying, or definitional unfolding as a "novel equivalence" or "new normal form" (actually trivial Recognition).
2. **The Pretrained-Weight Leakage Mirage:** A local LLM initialized from pretrained weights (or external LLM-generated files in the corpus) emits a theorem absent from AlephIR's processed store—actually lossy Retrieval from training corpora, not discovery.
3. **The Mechanical-Composition Mirage:** Chaining existing lemmas or instantiating general theorems at random parameters to generate thousands of "previously unrecorded Lean theorems" with zero mathematical value.
4. **The Corpus-Isolation (Mathlib Reinvention) Mirage:** Re-deriving standard generalizations or library refactors already well known in Mathlib, Coq/MathComp, or textbooks, simply because they were absent from the ingested slice.
5. **The Encoding-Artifact Mirage:** Detecting an "unexpected isomorphism" between two domains that exists solely because both were encoded via the same Lean carrier (e.g., `Finset`, `Nat`, `Quot`, or `Prop` extensionality).
6. **The Unsoundness / Vacuity Mirage:** A hidden `sorry`, inconsistent imported axioms, typeclass diamond, or uninhabited premise (`False → P`) allows effortless proofs of sensational "cross-domain theorems."
7. **The Human-Attribution Laundering Mirage:** The owner notices a failure pattern in AlephIR's output, invents a mathematical abstraction, codes it into AlephIR, and credits AlephIR with discovering the abstraction on the next batch.

---

## 4. Critique of the Discovery Clock

### Verdict on $N_a$
**$N_a$ (processed files) is NOT defensible as a primary discovery clock.** It should be demoted to an auxiliary operational batch log.
* *Arbitrary granularity:* One file may be a 5-line benchmark problem or a 3,000-line theory development.
* *Duplication blindness:* Re-ingesting near-duplicate forks or benchmark shards advances $N_a$ while true mathematical content stagnates.
* *Resource blindness:* $N_a$ hides compute expenditure, memory pressure, and human intervention—the actual binding constraints on a single laptop.
* *Selection-order sensitivity:* Processing small easy files first inflates $N_a$ rapidly while hiding stall points.

### Minimal Sufficient Clock Vector (Monotonic Exposure Axes)
No single scalar captures mathematical information `[CONJECTURED; supported by divergence of syntactic, structural, and semantic complexity]`. Crucially, we must separate **monotonic clocks** (exposure/cost axes) from **non-monotonic observables** (performance metrics like proof-reuse rate or compression ratio). A minimal sufficient 5-component clock vector is:

1. **$C$ — Consolidated Verified Structures:** Distinct kernel-checked declarations/structures *after* deduplication and consolidation (primary *content-scale* clock).
2. **$M_{\text{fam}}$ — Independent Mathematical Families (Diversity Clock):** Count of distinct definitional root-families / weakly connected conceptual modules above Lean's core prelude (captures *breadth*, complemented by verified cross-family edges $E_{\text{cross}}$).
3. **$K_{\text{cpu}}$ (plus separate $K_{\text{llm}}$) — Computational Expenditure:** Cumulative CPU-hours (and separate local-LLM training/inference compute) spent on AlephIR stages (primary *computational-cost* clock; accompanied by peak RAM telemetry).
4. **$H_{\text{hum}}$ — Human Cognitive Intervention:** Logged hours of owner effort spent repairing Lean files, designing normalizers, curating batches, or guiding proofs (essential for separating autonomous capability from disguised manual formalization).
5. **Audit Funnel Counters $(N_s, N_k, N_a, D)$:** Retained strictly as auxiliary attrition counters to track compilation survival ($N_k/N_s$), pipeline survival ($N_a/N_k$), and compression ($D/C$).

*(Acquired proof-reuse capability $R_{\text{reuse}}$ and dependency depth are tracked as primary **dependent observables** plotted against these clocks, not as clocks themselves, since they can move non-monotonically.)*

### Unintentional Clock Manipulation (Goodhart Failure Modes)
* *Atomization inflation:* Splitting large files to survive the 2 GB RAM cap artificially multiplies $N_s, N_k, N_a$.
* *Auxiliary-lemma inflation:* Automated refactoring generates helper declarations (`_aux`), inflating $D$.
* *Transitive-edge inflation:* Recording implied or symmetric pairs grows $E$ quadratically ($O(C^2)$) without adding independent relationships.
* *Consolidation-threshold drift:* Tightening equivalence matching inflates $C$; loosening it fakes massive compression ($D/C$) at the cost of semantic corruption.
* *Shadow human labor:* Unlogged "quick fixes" between 5-hour batches underreport $H_{\text{hum}}$, fabricating autonomy.
* *Survivorship cherry-picking:* Silently dropping files that OOM or fail to compile keeps $N_a$ rising and apparent marginal cost falling while systematically evading hard mathematics.

---

## 5. Known Knowns and Known Unknowns

| Epistemic Register | Items |
|---|---|
| **Actually Known** | • `[OBSERVED — single owner-reported run]` One 100-file experiment took ~5 hours.<br>• `[ASSUMED — supplied constraints]` Single laptop; ~2 GB working-memory objective for AlephIR; 50–100 file batching; selective external acquisition; decoupled symbolic store + local LLM factory; downstream integration vision.<br>• `[PROVED — baseline constraints]` Linear extrapolation of 5h/100 files across 400k files = 20,000h (~2.28 yrs); 2h/100 files = 8,000h (~11 mos). Full semantic canonicalization in dependent type theory is undecidable. Lean `Prop` is proof-irrelevant. |
| **Believed / Hypothesized, Not Established (`[CONJECTURED]`)** | • Processing time can fall from 5h to 2h per 100 files within 2 GB RAM at scale.<br>• Acquired mathematics reduces the marginal cost of further acquisition.<br>• Redundancy reduction increases usable mathematical capability.<br>• A Lean-independent mathematical representation can be extracted from a Lean corpus.<br>• A local LLM trained on admitted evidence improves mathematical acquisition on laptop hardware. |
| **Known Unknowns (`[UNRESOLVED]`)** | • **Physical corpus inventory:** true file count, Lean 3 vs. Lean 4 version breakdown, kernel-compilable fraction, duplication rate, provenance mix, axiom/`sorry` prevalence.<br>• **Exact AlephIR mechanics:** what "required acquisition stages" actually execute (parsing? kernel checking? Expr extraction? rewrite induction? embedding?).<br>• **Exact hardware profile:** CPU cores, total system RAM vs. 2 GB budget, disk I/O, GPU availability for LLM training.<br>• **Selective acquisition policy:** how external files are chosen or rejected.<br>• **Baseline capability:** what standard Lean search + owner achieves without AlephIR. |
| **Assumed Without Sufficient Evidence** | • That ~400,000 files represent vast non-redundant mathematics rather than forks and synthetic proof dumps.<br>• That "selective acquisition" can kernel-verify isolated external files without pulling in massive transitive dependency trees (`.olean` / Mathlib builds) that shatter the 2 GB cap.<br>• That consolidation across disparate sources preserves definitional compatibility and soundness.<br>• That local LLM training/inference coexists viably on the same laptop. |
| **Required Measurements for Wager Resolution** | • Pre-experiment physical corpus inventory & Lean-version/dedup/axiom audit.<br>• Mandatory kernel-verification & axiom-cleanliness logs for every admitted artifact.<br>• Full 5-clock logging ($C, M_{\text{fam}}, K_{\text{cpu}}/K_{\text{llm}}, H_{\text{hum}}$, funnel counters) + rejected-file logs.<br>• Codebase version freezing/tagging across batches (to isolate engineering speedups from knowledge accumulation).<br>• Provenance tags separating autonomous AlephIR outputs, LLM outputs, and human edits. |

### Four Assumptions Most Likely to Invalidate the Entire Forecasting Exercise
1. **The Phantom Corpus:** If physical inventory shows the ~400k files collapse to a small fraction of compilable, non-duplicate mathematics (e.g., <10,000 files), all scale-based expectations become obsolete before batch 1.
2. **Transitive-Dependency OOM:** If kernel-checking external Lean files forces loading multi-gigabyte transitive environments, AlephIR must either abandon the 2 GB limit or abandon kernel verification—breaking the core experimental premise.
3. **Non-Stationary Pipeline Mutation:** If "AlephIR" is fundamentally redesigned mid-experiment in response to observed failures, we are no longer forecasting a fixed acquisition system; we are watching open-ended human software R&D.
4. **Uncontrolled Human Attribution:** Without strict logging of $H_{\text{hum}}$ and provenance, discovery wagers inadvertently measure the owner's mathematical creativity rather than AlephIR's performance.

---

## 6. Unknown Unknowns and Anti-Hindsight Mechanisms

We explicitly adopt the owner's three-way surprise framework:
* **Expected discovery:** An anticipated event class occurs within our sealed forecast distribution.
* **Unexpected outcome:** An anticipated event class occurs far earlier, later, or via a different mechanism than forecast.
* **Unanticipated discovery:** A verified event occurs that was *not represented* in our sealed Round 10 prediction space.

### Seven-Way Anomaly Triage Protocol
To prevent bugs or noise from being romanticized as discoveries—and to prevent genuine surprises from being dismissed as bugs—every anomalous observation passes through a **null-first escalation ladder**:

1. **Anomalous result (Unclassified flag):** Any statistically or structurally surprising output (e.g., unexpected cluster merge, sudden reuse jump, repeated consolidation stall). *Default hypothesis: not yet a discovery.*
2. **Measurement error check:** Audit clock counters, deduplication hashes, batch filters, and metric scripts. (Eliminate instrumentation failure.)
3. **Software defect check:** Deterministically replay on a clean Lean kernel; inspect parser/normalizer/index code for hash collisions, unsound rewrites, or dropped binder contexts. (Eliminate AlephIR bugs.)
4. **Incorrect theorem / Unsound artifact check:** Run full axiom audit (reject `sorry`, non-standard axioms, or inconsistent merged axiom sets) and test for vacuous premises (`False → P`). (Eliminate unsound mathematics.)
5. **Previously unnoticed structure (Within taxonomy):** If the artifact survives Steps 2–4 and an external novelty/baseline check, attempt to map it to Tiers 0–5 of the Round 02–10 taxonomy (e.g., Recognition, Generalization, Obstruction).
6. **Genuine discovery outside original taxonomy (*Unanticipated discovery*):** Survives Steps 2–4 and novelty review, yet cannot be classified into Tiers 0–5 without distorting definitions (e.g., an unanticipated dynamical/graph phase transition in proof libraries, or a hybrid computational-structural invariant).
7. **Taxonomy-breaking observation:** Survives Steps 2–4 and directly refutes an *axis* of the sealed taxonomy itself (e.g., proving empirically or mathematically that consolidation and discovery are inseparable, or that Lean-internal vs. Lean-external admits an unexpected equivalence class).

### Anti-Hindsight Recording Protocol
* **Sealed Space Freeze:** At the close of Round 10, the full taxonomy, wager list, and probability distributions are cryptographically hashed and frozen.
* **Append-Only Anomaly Ledger:** Surprising observations are logged *before* investigation completes (with clock stamps, raw artifact hashes, and an initial pre-investigation label). Entries cannot be deleted when they turn out to be bugs (preventing selection bias) nor retroactively grafted onto pre-sealed wagers.
* **Strict Out-of-Space Accounting:** Verified *Unanticipated Discoveries* are credited solely to a separate **Out-of-Space Reserve**. They can *never* be retroactively claimed as successful hits on pre-sealed wagers.

---

## 7. Murphy's Law: Failure Analysis

We must sharply distinguish **Implementation / Engineering Failures** (code, memory, toolchain), **Measurement / Experimental Failures** (instrumentation, confounders), and **Mathematical / Epistemic Hypothesis Failures** (the underlying scientific conjecture is false).

| Failure Risk Category | Most Plausible Failure Modes | Failure Type |
|---|---|---|
| **Prevents completion** | Lean 3 / Lean 4 minor-version dependency hell across external repos; 2 GB OOM thrashing / SSD wear / thermal throttling on one laptop; **repair treadmill** where manual Lean debugging consumes 90%+ of owner time. | Implementation |
| **Invalidates measurements** | Dropping kernel checks to hit the 2h/100-file target; unlogged codebase rewrites mid-run; silent discarding of failing files (survivorship bias); unlogged `sorry`/axiom leakage. | Measurement |
| **Produces false apparent discoveries** | Over-aggressive heuristic matching causing false merges; inconsistent imported axioms enabling vacuous cross-domain proofs; pretrained LLM memorization; human insights laundered through logs. | Measurement / Implementation |
| **Overlooks real discoveries** | Discarding "failed consolidations" as bugs when they actually witness **mathematical obstructions (negative discoveries)**; skipping resource-heavy high-abstraction files; focusing only on headline theorems while ignoring systematic hypothesis weakening. | Measurement / Epistemic |
| **Makes predictions meaningless** | Major scope pivot away from corpus processing; uncalibrated $N_a$ thresholds rendered absurd by 95% corpus duplication/attrition. | Experimental |
| **Exhausts computational resources** | Superlinear $O(C^2)$ equivalence/index lookup hitting 2 GB RAM wall at $C \sim 10^4\text{--}10^5$; local LLM training/inference starving symbolic processing. | Implementation / Mathematical (complexity) |
| **Creates misleading evidence of recursive improvement** | (1) **Decreasing-Difficulty Mirage:** hard personal files first, repetitive benchmarks later; (2) **Engineering-Refactor Mirage:** code speedups credited to acquired math; (3) **Echo-Chamber Self-Acquisition:** AlephIR acquires its own stylistically uniform synthetic LLM lemmas, accelerating marginal acquisition rate while real mathematical breadth flatlines. | Measurement / Epistemic |

### Failures That Constitute Valuable Experimental Results
Five "negative" outcomes would represent genuine scientific advances rather than mere project failures:
1. **Verified Non-Unifiability:** Proving that specific consolidation failures reflect irreducible structural or foundational obstructions (*Negative Discovery*).
2. **Quantified Negative Transfer:** Rigorously measuring that adding diverse external mathematics degrades precision or proof reconstruction under fixed compute—establishing an empirical anti-scaling boundary.
3. **Path-Dependence Demonstration:** Showing via controlled order-permutation tests that corpus-induced normal forms fail to converge across ingestion orders.
4. **Verification-Wall Law:** Empirically characterizing the exact scale $C$ at which kernel verification and consistency maintenance overtake extraction/retrieval cost under bounded RAM.
5. **Symbolic–Neural Separation:** Establishing cleanly whether deterministic consolidated symbolic retrieval beats (or loses to) a locally trained LLM under realistic single-machine budgets.

---

## 8. Architecture of the Prediction Market

Forcing every question into an unconditional over-under $N_a$ format destroys information. The market should deploy eight contract structures matched to event geometry:

1. **Quantile / Over-Under Wagers** *(guaranteed-observable continuous metrics)*: Corpus survival rate, deduplication ratio, compression factor $D/C$, scaling exponent $\alpha$.
2. **Horizon-Bounded Binary Wagers** *(existence events with non-trivial probability of non-occurrence)*: *"Does event $X$ occur before stopping horizon $\mathbf{T}^*$?"* Eliminates indefinite right-censoring.
3. **Conditional Wagers** ($P(B \mid A)$) *(essential factorization!)*: Condition deep mathematical hypotheses ($B$) on operational survival milestones ($A$: e.g., reaching $C \ge C_1$ within 2 GB RAM). Without conditioning, a laptop failure resolves every mathematical hypothesis to "No," teaching us nothing about mathematics.
4. **Time-to-Event Wagers with Explicit $\infty$ Mass**: Probability distribution over $C$ or $K_{\text{cpu}}$ until event $X$, with an explicit probability mass assigned to *"Does not occur before $\mathbf{T}^*$."*
5. **Comparative / Ablation Wagers**: Frozen-codebase Batch $k$ vs. Batch 1; Diverse vs. Homogeneous corpus; Deterministic AlephIR vs. Local LLM; Order Permutation A vs. B.
6. **Impossibility / Negative-Discovery Wagers**: Binary/conditional bets on verified obstructions and non-unifiability results.
7. **Resource-Exhaustion / Scaling-Law Wagers**: Betting on whether the 2 GB RAM ceiling or superlinear slowdown triggers before target milestones.
8. **Meta-Surprise Wagers**: Betting on whether the Append-Only Anomaly Ledger records $\ge 1$ verified *Unanticipated Discovery* or taxonomy-breaking observation.

### Logical Dependencies, Redundancies, and Jointly Consistent "Contradictions"
* **Dependency Chain:** $\text{Corpus Survival} \to \text{Operational Survival (2 GB)} \to \text{Consolidation Integrity} \to \text{Cumulative Reuse} \to \text{Novel Discovery}$. Unconditional bets on downstream nodes double-count upstream survival risk; hence downstream bets must be **conditional**.
* **Redundancies to Avoid:** Do not place parallel wagers on the same event across both $N_a$ and $D$; do not score a proved *novel normal form* separately as both N1 and N2 unless N1 excludes meta-level normalization.
* **Seemingly Contradictory Yet Logically Consistent Joint Resolutions (Diagnostic Gold):**
  1. *High compression ($D/C$ large) AND rising marginal cost:* Deeper consolidation shrinks the store yet makes equivalence-checking superlinearly slower.
  2. *Decreasing marginal cost AND zero novel discoveries:* Cumulative engineering/boilerplate reuse works cleanly without generating new mathematics—refuting the slide from cumulative acquisition to unrestricted recursive self-improvement.
  3. *Genuine symbolic mathematical discoveries AND local LLM failure:* Consolidated symbolic retrieval enables discoveries while the local LLM fails to beat deterministic search.
  4. *Rapid local LLM benchmark gains AND structural consolidation failure:* The LLM learns stylistic tactic shortcuts without internalizing sound invariant structure.
  5. *Lean-internal normal form succeeds (N2 = YES) AND cross-system Lean-independence fails via obstruction (N3 = NO via negative discovery):* The normal form turns out to rely essentially on Lean's `Prop` proof-irrelevance or quotient semantics.

---

## 9. Preliminary Portfolio: The 15 Most Informative Wagers

*(All numerical thresholds—$X^*, C_1, C_2, M^*, \gamma, \mathbf{T}^*$—are left symbolic for calibration in later rounds.)*

### Cluster I — Corpus Reality & Resource Physics

**W01 — Effective Corpus Survival & Non-Redundancy Ratio** *(Quantile / Over-Under)*
* **Question:** What fraction of the physically inventoried corpus survives kernel verification (`sorry`-free, standard axioms) and remains unique after syntactic/alpha deduplication?
* **Event definition:** Ratio $S_{\text{eff}} = D_{\text{unique,verified}} / D_{\text{raw}}$ measured across the full physical inventory (or pre-registered stratified random audit sample).
* **Measurement clock:** Physical inventory audit ($N_s \to N_k \to D_{\text{unique}}$).
* **Resolution criterion:** Exact audited ratio falls in forecast interval.
* **Failure criterion (negative outcome for corpus scale assumption):** $S_{\text{eff}}$ falls below viability threshold $X_{\min}^*$, invalidating raw file count as a proxy for mathematical volume.
* **Potential confounders:** Lean 3 vs. Lean 4 version mismatches (recoverable via porting vs. permanently broken); selective exclusion of external repos prior to audit.
* **Why it matters:** Sets the true physical denominator for the entire experiment before a single discovery claim is evaluated.

**W02 — The 2 GB Laptop Resource Wall** *(Binary + Scaling Exponent)*
* **Question:** Under the 2 GB working memory objective for AlephIR, does per-unit processing/consolidation cost remain within factor $\gamma$ of baseline through consolidated milestone $C_1$, or does memory/indexing saturation trigger collapse?
* **Event definition:** Wall event occurs if, before $C_1$, AlephIR either (a) exceeds 2 GB working RAM persistently, (b) suffers $>\gamma\times$ throughput degradation per verified declaration on comparable batches, or (c) must disable kernel verification/cross-store consolidation to continue.
* **Measurement clock:** $C$, $K_{\text{cpu}}$, and Peak RAM.
* **Resolution criterion:** Telemetry logs across batches up to $C_1$ with codebase version recorded.
* **Failure criterion:** Wall event triggers before $C_1$.
* **Potential confounders:** OS swap masking RAM exhaustion as latency; hardware upgrade mid-experiment; dropping difficult files to avoid OOM.
* **Why it matters:** Separates single-laptop computational feasibility from mathematical feasibility.

**W03 — Verification-to-Processing Cost Inversion** *(Conditional Comparative)*
* **Question:** Conditioned on reaching $C_2$, does the combined compute and human share spent on kernel verification, repair, and consistency auditing exceed the share spent on extraction, retrieval, consolidation, and synthesis?
* **Event definition:** At milestone $C_2$, $(K_{\text{verify}} + H_{\text{verify}}) > 0.5 \cdot (K_{\text{total}} + H_{\text{total}})$ (tracked separately for compute and human time).
* **Measurement clock:** Decomposed $K_{\text{cpu}}$ and $H_{\text{hum}}$ over $C \in [C_1, C_2]$.
* **Resolution criterion:** Stage-level profiler + human time logs across rolling window at $C_2$.
* **Failure criterion (non-inversion):** Verification remains strictly subordinate ($<0.5$) through $C_2$.
* **Potential confounders:** Caching `.olean` files hides upstream verification cost; skipping full re-verification after consolidation.
* **Why it matters:** Tests whether formal verification becomes the fundamental throughput ceiling of cumulative mathematical acquisition.

### Cluster II — Consolidation, Normalization & Obstructions

**W04 — Ingestion-Order Path Dependence (Canonicity Test)** *(Conditional Comparative)*
* **Question:** When identical controlled corpus slices are ingested in two contrasting orders (e.g., abstract-first vs. concrete-first, or clean-first vs. noisy-first), do AlephIR's consolidated representations converge to structurally isomorphic normal forms?
* **Event definition:** Structural divergence metric $\delta(C_A, C_B)$ between independent cold-start runs on permutations $A$ and $B$ of the same slice.
* **Measurement clock:** Fixed slice size $D_{\text{slice}}$, equal $K_{\text{cpu}}$ budget, frozen codebase.
* **Resolution criterion:** Convergence ($\delta \le \epsilon^*$) vs. persistent structural divergence ($\delta > \epsilon^*$).
* **Failure criterion (for canonicity hypothesis):** Consolidated structures diverge substantially, proving output normal forms are path-dependent frozen accidents.
* **Potential confounders:** Trivial naming/ID differences (must compare up to isomorphism); hidden state leakage between runs.
* **Why it matters:** Directly tests whether AlephIR discovers *intrinsic* mathematical structure or merely encodes ingestion history.

**W05 — Genuine Lean-Internal Normalization Principle (Reformed N2)** *(Conditional Binary + Time-to-Event with $\infty$ Mass)*
* **Question:** Conditioned on reaching $C_1$, does AlephIR empirically discover or validate a mathematically justified, sound, non-trivial Lean-internal normalization principle beyond alpha/definitional equality, hashing, and standard Lean tactics?
* **Event definition:** Formulation + proved soundness theorem for a quotient/normalizer on a specified Lean fragment (terms, statements, algebraic bundles, or proof DAGs), plus demonstrated non-trivial unification gains on held-out Lean files and external novelty check (tiered: Lean-novel vs. historically novel).
* **Measurement clock:** $C$, $K_{\text{cpu}}$, $H_{\text{hum}}$ (with explicit probability mass on "Never before $\mathbf{T}^*$").
* **Resolution criterion:** Independent soundness check, ablation vs. standard Lean tools, provenance log separating human invention from AlephIR discovery.
* **Failure criterion:** Reaching $\mathbf{T}^*$ without a verified principle passing novelty and soundness gates.
* **Potential confounders:** Human owner inventing the normalizer while debugging AlephIR; rebranding known term-rewriting/discrimination-tree methods.
* **Why it matters:** Converts ChatGPT's ambiguous N2 into a sharp, verifiable type-theoretic test.

**W06 — Verified Non-Unifiability / Consolidation Obstruction (Negative Discovery)** *(Conditional Binary)*
* **Question:** Conditioned on ingesting at least $M^*$ distinct mathematical families, does AlephIR uncover and support a formally verified *obstruction* proving that two apparently analogous structures cannot be canonically unified without losing specified invariants?
* **Event definition:** A kernel-verified (or peer-checked meta-mathematical) proof that merging candidate structures $S_1, S_2$ violates at least one declared invariant (definitional equality, computational behavior, universe polymorphism, or axiom minimality), arising from an actual AlephIR consolidation conflict.
* **Measurement clock:** $M_{\text{fam}}$, $C$, logged consolidation-failure ledger.
* **Resolution criterion:** Verified obstruction proof + confirmation that the conflict was non-trivial (not a mere syntax bug or Lean-version mismatch).
* **Failure criterion:** All observed consolidation failures reduce to engineering bugs, version skew, or fixable refactoring issues through $\mathbf{T}^*$.
* **Potential confounders:** Treating trivial Lean-version incompatibilities as mathematical obstructions.
* **Why it matters:** Operationalizes the owner's insight on *negative discovery*—capturing deep boundary knowledge rather than treating failed compression solely as failure.

**W07 — Cross-System Lean-Independence Test (Reformed N3)** *(Conditional Comparative / Binary)*
* **Question:** Conditioned on testing AlephIR's extracted IR on a held-out *non-Lean* formal corpus (e.g., Isabelle/HOL, Coq/Rocq, Metamath, or Mizar), does the IR faithfully align equivalent mathematical structures without embedding Lean-specific type-theoretic primitives as fundamental?
* **Event definition:** Successful semantic alignment / round-trip preservation on a pre-registered cross-system benchmark slice, plus formal audit showing non-reducibility to an existing framework (e.g., Dedukti/MMT) or mere syntactic translation.
* **Measurement clock:** Evaluated at frozen IR milestone $C_2$ on fixed external benchmark.
* **Resolution criterion:** Benchmark alignment accuracy above threshold $\tau^*$ + independent logical-framework review.
* **Failure criterion:** IR fails non-Lean alignment, leaks Lean-only assumptions (`Prop` proof irrelevance, Lean quotients), or reduces to known frameworks.
* **Potential confounders:** Choosing trivially simple overlapping fragments (e.g., basic propositional logic) where almost any IR succeeds.
* **Why it matters:** Supplies the *only* epistemically valid test of "outside Lean"—preventing untestable claims derived from a Lean-only corpus.

### Cluster III — Acquisition Dynamics & Scaling Hypotheses

**W08 — True Knowledge-Driven Marginal Cost Reduction (Controlled Reformed Wager 5)** *(Conditional Comparative)*
* **Question:** Holding AlephIR's codebase strictly frozen, does accumulated consolidated mathematics ($C_2$ vs. cold-start $C_0$) reduce marginal compute and human effort per newly acquired *non-trivial* verified declaration on a difficulty-matched held-out test batch?
* **Event definition:** Paired comparison of $(K_{\text{cpu}}/\Delta D_{\text{nontriv}}, H_{\text{hum}}/\Delta D_{\text{nontriv}})$ on an identical held-out batch processed at cold start ($C_0$) vs. warm state ($C_2$), holding software version fixed and disallowing quality/verification drops.
* **Measurement clock:** Controlled evaluation at $C_0$ vs. $C_2$ (and intermediate $C_1$).
* **Resolution criterion:** Statistically significant cost reduction on held-out difficulty-matched test batch without loss of verification rigor.
* **Failure criterion:** Flat or rising marginal cost under frozen-codebase replay (indicating either zero knowledge leverage or indexing overhead dominating reuse).
* **Potential confounders:** Data leakage (held-out batch duplicates material already in $C_2$); silent human learning between cold-start and warm runs (requires blinding or automated execution for $K_{\text{cpu}}$).
* **Why it matters:** The single cleanest test of whether cumulative mathematical acquisition actually works—stripped of engineering-refactor and easy-file mirages.

**W09 — Negative Transfer / Semantic Pollution Under Domain Expansion** *(Conditional Comparative)*
* **Question:** Does expanding AlephIR from the owner's core mathematical programmes to heterogeneous external corpora degrade retrieval precision, normalization stability, or proof reconstruction accuracy on a held-out benchmark of the owner's core domain?
* **Event definition:** Performance delta on fixed core-domain test suite before ($M_{\text{fam}} = M_{\text{core}}$) vs. after ($M_{\text{fam}} \ge M_{\text{diverse}}$) ingesting external domains, under fixed compute/RAM budget.
* **Measurement clock:** $M_{\text{fam}}$ and $C$ (frozen codebase).
* **Resolution criterion:** Statistically significant degradation (negative transfer) vs. improvement (positive transfer) vs. null effect.
* **Failure criterion (for naive scaling assumption):** Core-domain capability drops significantly as unrelated mathematics accumulates.
* **Potential confounders:** Capacity saturation (2 GB RAM evicting core indices) vs. genuine semantic ambiguity/interference—must log cache eviction rates to separate them.
* **Why it matters:** Directly tests the assumption that a larger mathematical corpus monotonically improves mathematical capability.

**W10 — Diversity Dominance Over Raw Volume** *(Conditional Comparative)*
* **Question:** Holding total verified declarations $D$ and compute $K_{\text{cpu}}$ equal, does ingesting a high-diversity slice (high $M_{\text{fam}}$) yield strictly more verified cross-domain relationships ($E_{\text{cross}}$) and hypothesis weakenings than ingesting a low-diversity, high-volume slice?
* **Event definition:** Controlled comparison of two acquisition runs matched on $D$ and $K_{\text{cpu}}$ differing sharply in $M_{\text{fam}}$.
* **Measurement clock:** Matched $D$ and $K_{\text{cpu}}$.
* **Resolution criterion:** Significant difference in verified cross-domain bridges / reuse gains on an independent test slice.
* **Failure criterion (for diversity hypothesis):** Volume within deep narrow domains equals or outperforms breadth on transfer/discovery metrics.
* **Potential confounders:** Differences in average theorem quality or documentation across corpora.
* **Why it matters:** Determines optimal selective-acquisition policy under severe laptop constraints.

### Cluster IV — Symbolic Knowledge vs. Local LLM Factory

**W11 — Deterministic Symbolic Store vs. Local LLM Dominance** *(Conditional Comparative)*
* **Question:** Under laptop-feasible compute budgets, does the local LLM trained on AlephIR's admitted evidence outperform deterministic symbolic retrieval and normalization on held-out premise selection, proof repair, and lemma reconstruction?
* **Event definition:** Head-to-head evaluation on a held-out kernel-checked test set comparing (a) deterministic AlephIR symbolic pipeline alone, (b) local LLM alone, and (c) hybrid AlephIR + local LLM, normalized for compute $K_{\text{cpu}} + K_{\text{llm}}$.
* **Measurement clock:** Evaluated at frozen training milestone $C_2$.
* **Resolution criterion:** Pass-rate and verified-reconstruction accuracy across the three arms.
* **Failure criterion (for LLM-factory hypothesis):** Local LLM fails to beat or meaningfully improve upon the deterministic symbolic baseline per unit compute.
* **Potential confounders:** Pretrained base-model knowledge leaking into the LLM arm (must include an un-fine-tuned base-LLM control!).
* **Why it matters:** Tests whether training a local LLM on consolidated mathematics adds genuine capability or wastes scarce laptop compute.

**W12 — Knowledge–Model Competence Divergence** *(Conditional Binary)*
* **Question:** Before stopping horizon $\mathbf{T}^*$, do we observe a statistically significant decoupling in which either (a) symbolic consolidation & reuse capability improves while local LLM performance stagnates, OR (b) local LLM pass-rates rise on standard syntax while collapsing under AlephIR-verified semantic-preserving perturbations (renaming, hypothesis permutation, structural refactoring)?
* **Event definition:** Either Mode (a) (symbolic gain $> \delta_s^*$, LLM delta $\le 0$) or Mode (b) (standard benchmark gain $> \delta_m^*$ paired with perturbation drop $> \delta_p^*$).
* **Measurement clock:** Tracked jointly across $C_1 \to C_2$.
* **Resolution criterion:** Pre-registered perturbation invariance suite + milestone metrics.
* **Failure criterion (tight coupling):** Symbolic and neural competence advance monotonically together while maintaining structural invariance.
* **Potential confounders:** Poor LLM training hyperparameters (implementation error rather than structural decoupling).
* **Why it matters:** Tests whether the local LLM internalizes mathematical structure or merely memorizes Lean surface tactics—directly validating the requirement that symbolic knowledge remain model-independent.

### Cluster V — Graded Mathematical Discovery & Attribution

**W13 — Autonomous Hypothesis-Weakening or Axiom-Elimination Discovery** *(Conditional Binary + Time-to-Event with $\infty$ Mass)*
* **Question:** Conditioned on reaching $C_1$, does AlephIR autonomously flag (prior to human hint) a kernel-verified strengthening of an existing corpus theorem by removing an unnecessary hypothesis or axiom (e.g., eliminating `Classical.choice` or weakening a typeclass) that was unsimplified in the source library?
* **Event definition:** A verified theorem $T'$ strictly stronger than imported theorem $T$ (same conclusion, strictly weaker assumptions or strictly smaller axiom set), initially proposed by AlephIR without human prompting and confirmed non-trivial (not an unused dummy variable flagged by Lean's standard linter).
* **Measurement clock:** $C$, $K_{\text{cpu}}$, $H_{\text{hum}}$ (with explicit $\infty$ mass).
* **Resolution criterion:** Kernel verification + Lean-linter baseline check (must beat trivial unused-variable warnings) + pre-hint log timestamp.
* **Failure criterion:** Zero qualifying weakenings before $\mathbf{T}^*$.
* **Potential confounders:** Trivial unused-hypothesis detection already built into Lean's linters.
* **Why it matters:** Provides a clean, formally indisputable intermediate rung of genuine mathematical discovery between engineering and open problems.

**W14 — Historically Novel, Non-Trivial Mathematical Result With Controlled Causal Attribution (Reformed N1)** *(Conditional Binary)*
* **Question:** Conditioned on reaching $C_2$, does AlephIR make an indispensable, logged causal contribution to a historically novel, non-trivial, kernel-verified mathematical theorem, construction, or counterexample that passes independent mathematical review and beats a baseline search control?
* **Event definition:** Externally verified, axiom-clean result satisfying: (a) independent mathematician review confirming non-triviality and historical novelty; (b) pre-logged AlephIR artifact supplying a non-trivial step/analogy/object; and (c) counterfactual documentation showing standard Lean search (e.g., Loogle/grep) would not trivially surface the same bridge.
* **Measurement clock:** Binary resolution by stopping horizon $\mathbf{T}^*$ (conditioned on reaching $C_2$).
* **Resolution criterion:** Signed independent novelty & significance audit + complete provenance trace.
* **Failure criterion:** Zero qualifying results by $\mathbf{T}^*$, OR failure to separate AlephIR's contribution from human ingenuity / pretrained LLM leakage.
* **Potential confounders:** Pretrained LLM contamination; retrospective storytelling of human inspiration; lenient novelty standards.
* **Why it matters:** Preserves the core ambition of ChatGPT's N1 while making it actually adjudicable.

### Cluster VI — Meta-Epistemic Surprise

**W15 — Unanticipated or Taxonomy-Breaking Discovery (Meta-Surprise Wager)** *(Binary / Count)*
* **Question:** Before stopping horizon $\mathbf{T}^*$, does the Append-Only Anomaly Triage Ledger record at least one verified, bug-eliminated mathematical or computational phenomenon that genuinely falls outside our sealed Round 10 taxonomy (*Unanticipated Discovery*) or forces revision of the taxonomy's structural axes?
* **Event definition:** An anomaly surviving Steps 2–4 of the Section 6 Triage Protocol that at least two of the three participants (or an independent reviewer) confirm cannot be mapped onto Tiers 0–5 without altering definitions.
* **Measurement clock:** Stopping horizon $\mathbf{T}^*$ across all clocks.
* **Resolution criterion:** Audited Out-of-Space Reserve entry against the cryptographically frozen Round 10 taxonomy.
* **Failure criterion:** Every verified outcome falls cleanly inside the anticipated prediction space (all surprises turn out to be bugs or *Unexpected Outcomes* of known classes).
* **Potential confounders:** Ambiguous taxonomy boundaries allowing subjective reclassification; stretching definitions to manufacture "unanticipated" wins.
* **Why it matters:** Tests the completeness of our own conceptual map—and quantifies our humility about unknown unknowns.

> **Quarantine Note on Wager N4 ("Mathematics Below Mathematics"):** Wager N4 is deliberately **excluded** from the active 15-wager slate. Admitting an unoperationalized philosophical claim into a prediction market corrupts calibration. It remains quarantined pending Round 06, where it must either be converted into a formally testable invariant/obstruction contract (`W16`) or formally retired.

---

## 10. Preparing Round 02

### Five Most Consequential Disagreements, Uncertainties, or Missing Distinctions
1. **The Non-Triviality Boundary:** How do we formally distinguish a *historically novel, non-trivial* mathematical result from the infinite sea of unrecorded mechanical compositions and specializations?
2. **Causal Attribution (Human vs. AlephIR vs. Pretrained LLM):** Where exactly is the line between "AlephIR discovered $X$," "AlephIR assisted the owner in discovering $X$," and "the owner invented $X$ while debugging AlephIR"? Without a bright line, Wagers N1, N2, W05, W13, and W14 cannot be resolved honestly.
3. **Operational Definition of AlephIR's Acquisition Stages:** We still do not know what "processing a file through AlephIR's required acquisition stages" concretely entails—nor how selective acquisition reconciles with Lean's transitive kernel dependencies under 2 GB RAM.
4. **The Scope of "Normal Form" in Dependent Type Theory:** Are we normalizing expressions, logical statements, bundled structures, or proof derivations? Given undecidability and `Prop` proof irrelevance, the target quotient must be specified before Rounds 04–05.
5. **The Role of the Local LLM Factory (Missing From the 10-Round Schedule):** Notice that none of Rounds 02–09 explicitly addresses the symbolic-store vs. local-LLM-factory interaction, despite it being a central architectural claim and a prime source of both leakage mirages and decoupling discoveries.

### Explicit Verdict on ChatGPT's Opening Position
* **Accept:** The pre-evidence forecasting discipline; requiring external verification and literature audits rather than trusting corpus absence; the explicit exclusion of trivial normalizations (hashing, deduplication, alpha/definitional equality) in N2; the caution in N4 against defining discoveries into existence; the core idea of the Fifth Wager (testing marginal acquisition cost as a concrete alternative to vague "recursive self-improvement"); and the acknowledgment that multiple counters beyond $N_a$ are needed.
* **Reject:** Using $N_a$ as the primary discovery clock; unconditional "how many files until..." framing for uncertain existence events; admitting Wager N4 as currently specified (and tying impossibility proofs to a file counter); testing Lean-independence (N3) without an external non-Lean control; uncalibrated "contributes to" causal language without baseline and human-labor controls; and the omission of corpus attrition, resource walls, path dependence, negative discovery, negative transfer, and symbolic–neural decoupling.
* **Consider Premature:** Any numerical thresholds prior to physical corpus inventory; any attempt to formalize Wager N4 before establishing whether Lean-internal consolidation is even path-independent; assuming the local LLM enhances symbolic acquisition before testing deterministic baselines.
* **Conceals Deeper Mathematical Questions:**
  * *N2* conceals the **tractability–completeness frontier of canonicalization in dependent type theory**: which undecidable semantic equivalences admit practically powerful, decidable, sound approximations?
  * *N3* conceals the **logical-framework invariance problem**: which mathematical structures are truly foundation-independent invariants vs. artifacts of Lean's specific type theory?
  * *The Fifth Wager* conceals the **economics of formal mathematical reuse**: whether formal libraries exhibit compounding positive returns ("abstraction takeoff") or diminishing returns due to interface impedance and verification overhead.
  * *The Discovery Clock* conceals the **measurement of mathematical information**: why syntactic size, declaration counts, and compression ratios diverge from *mathematical fertility*.
  * *Negative Discovery* conceals the **obstruction theory of formal unification**: distinguishing accidental library mismatch from irreducible categorical or proof-theoretic incompatibility.

### Suggested Adjustment to the Ten-Round Agenda
The current schedule is serviceable, with two recommended adjustments before proceeding:
1. **Expand Round 02** to *"What constitutes mathematical discovery **and causal attribution**?"*—because "discovery" cannot be separated from "who discovered it (AlephIR vs. human vs. pretrained model)."
2. **Expand Round 03** to *"Corpus reality, clocks, computational feasibility (the 2 GB wall), and diversity"*—and explicitly integrate the **local LLM factory vs. symbolic store** comparison into **Round 07** (alongside emergence and cumulative acquisition), so it does not remain an unexamined blind spot until Round 10.

*(Round 01 complete. Awaiting Round 02.)*

---

## Round 2 Response and Prompt 2

# AlephIR Discovery Wager — Round 02 of 10

Gemini's opening response is useful. It expands our original four wagers into fifteen, identifies several important experimental confounders, and introduces negative discovery, ingestion-order dependence, mathematical diversity and symbolic–neural divergence as subjects of prediction. 

However, Gemini has introduced assumptions of its own that need to be challenged. In particular, it risks turning our investigation into a conventional evaluation of mathematical software when we are asking a substantially deeper question.

## 1. My response to Gemini

| Position | Verdict | Reason |
|---|---|---|
| Corpus attrition | ACCEPT | We do not know how much distinct, usable mathematics we possess. |
| Resource exhaustion | ACCEPT | Computational survival deserves independent wagers. |
| Negative mathematical discovery | ACCEPT | Obstructions may be more informative than successful reductions. |
| Ingestion-order dependence | ACCEPT | Potentially one of our most important experiments. |
| Diversity versus volume | ACCEPT | Mathematical fertility may depend more on relationships than quantity. |
| Symbolic–neural divergence | ACCEPT | Knowledge acquisition and model improvement are distinct phenomena. |
| Human intervention accounting | ACCEPT WITH RESERVATIONS | Our intended system includes human–machine cooperation. |
| Demotion of file count | PARTIALLY REJECT | File count remains a useful exposure clock, although not a measure of mathematical information. |
| Frozen architecture | PARTIALLY REJECT | We are forecasting an evolving system, not exclusively evaluating a static algorithm. |
| External formal system requirement | PARTIALLY REJECT | Lean independence can potentially be demonstrated mathematically without processing another formal corpus. |
| Quarantine of mathematics below mathematics | REJECT AS A RESEARCH RESTRICTION | An unresolved wager should remain visible rather than be prematurely retired. |
| Indispensable causal contribution | REJECT | This is an unnecessarily strong and potentially untestable standard. |

## 2. Where Gemini has made mathematical mistakes

### A. Consolidated structures are not a monotonic clock

Gemini proposes \(C\), the number of distinct consolidated mathematical structures, as a monotonic exposure axis. 

But consider:

\[
C_0=100.
\]

AlephIR discovers that twenty previously distinct structures admit a single adequate representation.

Then:

\[
C_1=100-20+1=81.
\]

We have acquired mathematical knowledge while reducing the proposed clock.

This is central to our entire programme.

**Knowledge can increase while the number of retained structures decreases.**

We must distinguish cumulative acquisition history from the current mathematical state.

### B. Proof irrelevance does not make proof discovery trivial

Gemini correctly identifies Lean's proof irrelevance, but describes proof normalization in `Prop` as kernel-trivial. 

Consider two proofs:

\[
p,q:P.
\]

Their proof irrelevance does not imply that their construction histories, dependency requirements, axiom usage, discovery costs or reusable intermediate constructions are equivalent.

| Dimension | Proof irrelevance settles it? |
|---|---|
| Equality of inhabitants of the same proposition | Yes |
| Finding an inhabitant | No |
| Minimum proof construction cost | No |
| Required axioms | No |
| Reusable proof strategy | No |
| Mathematical insight supplied by a proof | No |

The distinction is precisely why AlephIR should preserve mathematical acquisition evidence beyond the final theorem statement.

### C. Path dependence is not automatically failure

Suppose two acquisition histories produce different representations:

\[
A \xrightarrow{\sigma_1} Q_1,
\qquad
A \xrightarrow{\sigma_2} Q_2.
\]

Even if

\[
Q_1\not\cong Q_2,
\]

both might adequately preserve the same specified mathematical demands.

Gemini treats non-isomorphic consolidated representations as evidence of historical accidents rather than intrinsic mathematical structure. 

That conclusion requires additional assumptions.

We should distinguish:

- Unique canonical normal forms.
- Multiple equally adequate representations.
- Representations optimal under different costs.
- Genuine information loss.
- Irreducible historical dependence.

Nonuniqueness may itself be an important mathematical discovery.

### D. Gemini overstates the requirement for another formal system

A Lean-independent mathematical result can potentially be established by defining an abstract mathematical structure and proving invariance under an explicitly specified class of presentations.

Processing Rocq, Isabelle or Metamath would supply valuable empirical evidence. It is not necessarily the only valid method of establishing presentation independence.

We must distinguish the language in which a theorem is proved from the mathematical objects to which the theorem applies.

### E. Gemini is forecasting the wrong kind of agency

Gemini repeatedly emphasizes autonomous discovery and separating the owner's mathematical creativity from AlephIR. Pasted text(20261231-030137).txt

That is a legitimate experimental question, but it is not our only question.

We are investigating a cooperative system:

\[
\text{Human}
+
\text{AlephIR}
+
\text{LLMs}
+
\text{Woland}
+
\text{Verified accumulated mathematics}.
\]

The central question is whether this combined system acquires capabilities that its components do not possess independently under comparable resource constraints.

Autonomy and collective capability should have separate wagers.

---

## 3. The wager neither of us has adequately formulated

### Mathematical fertility

Consider two mathematical corpora \(A\) and \(B\), with equal numbers of verified declarations:

\[
|A|=|B|.
\]

Under a fixed computational budget, suppose the acquisition of \(A\) enables substantially more new verified constructions than the acquisition of \(B\).

Then mathematical volume is insufficient to explain mathematical productivity.

We might define an empirical quantity:

\[
F_{\mathcal D,K}(A)
=
\text{verified new demands satisfied using }A
\text{ under budget }K.
\]

Here \(\mathcal D\) is a specified family of demands.

This is not an intrinsic measure of mathematical information. It is a demand-relative measure of mathematical fertility.

**CONJECTURE:** The most valuable structures discovered by AlephIR will not necessarily be those that compress the greatest amount of existing mathematics, but those that enable the greatest amount of subsequent mathematical construction.

This introduces a distinction worth investigating:

| Property | Direction |
|---|---|
| Compression | How much existing structure can be eliminated? |
| Fertility | How much additional structure can be constructed? |
| Obstruction | What cannot be eliminated or constructed under the stated conditions? |

These three quantities need not move together.

---

# 4. Prompt for Gemini — Round 02

THE ALEPHIR DISCOVERY WAGER

ROUND 02 OF 10

MATHEMATICAL DISCOVERY, FERTILITY, ATTRIBUTION AND COOPERATIVE INTELLIGENCE

SYSTEM PROMPT

Continue the ten-round independent forecasting investigation.

You are Gemini Neon operating at Extra High reasoning effort.

Round 01 established preliminary disagreements and a portfolio of fifteen candidate wagers.

Round 02 must investigate the mathematical and epistemic foundations of those wagers.

Do not make final numerical forecasts.

Do not seek consensus for its own sake.

Attack ChatGPT's response, but also attack your own Round 01 assumptions.

Where your earlier conclusions were too strong, explicitly retract or restrict them.

Distinguish mathematical theorems, conditional results, counterexamples, empirical hypotheses and forecasts.

Use small explicit mathematical counterexamples wherever possible.

Do not undertake software development.

Do not expand the AlephIR implementation roadmap.

Do not turn this forecasting exercise into another independent foundational research programme.

We are deciding what to observe while the existing system is being built.

USER PROMPT

ChatGPT has reviewed your Round 01 response.

It accepts the importance of corpus attrition, computational resource exhaustion, negative discovery, ingestion-order dependence, diversity, hypothesis weakening, axiom elimination and symbolic–neural divergence.

However, it challenges several of your conclusions.

PART I — CORRECTIONS TO ROUND 01

1. THE NON-MONOTONIC CONSOLIDATION CLOCK

You proposed consolidated verified structures C as a monotonic exposure axis.

Suppose the system contains 100 structures.

It subsequently establishes that twenty structures can be replaced by one adequate representation.

The number of retained structures falls to 81.

Mathematical knowledge has increased while C has decreased.

Investigate this counterexample.

Distinguish:

Cumulative acquisition events.

Current retained structures.

Verified relationships.

Historical mathematical knowledge.

Current mathematical capabilities.

Revoked or invalidated knowledge.

Determine which quantities can genuinely serve as monotonic clocks.

Do not manufacture monotonicity by silently changing what a quantity measures.

Retain successfully processed Lean file count N as an operational exposure clock.

Investigate whether N can remain the principal public wager clock while richer measurements explain its limitations.

2. PROOF IRRELEVANCE AND MATHEMATICAL ACQUISITION

Your Round 01 response characterized proof normalization in Lean Prop as kernel-trivial.

ChatGPT challenges the relevance of that observation to mathematical acquisition.

Two inhabitants of the same proposition can have different:

Construction histories.

Dependencies.

Axiom requirements.

Intermediate mathematical structures.

Discovery costs.

Reusable proof strategies.

Computationally useful witnesses.

Investigate precisely which distinctions Lean proof irrelevance eliminates and which distinctions remain meaningful.

Can two proofs be equivalent as inhabitants while being radically different as mathematical acquisition evidence?

Can eliminating proof history destroy future problem-solving capability without destroying the truth of any retained theorem?

Construct finite examples where possible.

Identify the implications for AlephIR's prediction market.

3. PATH DEPENDENCE AND PRESENTATION RELATIVITY

Your Round 01 response suggests that non-isomorphic consolidated representations arising from different ingestion orders demonstrate historical accidents rather than intrinsic mathematical structure.

ChatGPT rejects this inference without further assumptions.

Two non-isomorphic representations might both preserve the same specified demands.

Investigate the distinctions between:

Canonicality.

Adequacy.

Minimality.

Optimality.

Uniqueness.

Information preservation.

Computational cost.

Historical dependence.

Mathematical equivalence.

Construct examples in which:

Different acquisition orders produce equivalent canonical representations.

Different acquisition orders produce non-isomorphic but equally adequate representations.

Different acquisition orders produce different optimal representations.

Different acquisition orders produce genuine mathematical information loss.

Determine when path dependence is an engineering defect, a mathematical obstruction or an unavoidable consequence of presentation-relative acquisition.

Do not assume a privileged global presentation.

4. LEAN INDEPENDENCE

Your Round 01 response claims that an external non-Lean corpus is required to establish Lean independence.

ChatGPT argues that presentation independence can potentially be proved mathematically by specifying an abstract class of presentations and establishing preservation of declared invariants.

Investigate the distinction between:

The formal language used to express a theorem.

The mathematical objects described by the theorem.

The assumptions required by the theorem.

The representations to which the theorem applies.

The empirical evidence supporting an implementation.

Determine whether a theorem proved in Lean can establish a meaningful form of independence from Lean's presentation.

Determine what cannot be established from a Lean-only corpus.

Distinguish theoretical invariance from empirical interoperability.

Do not require external formal systems where a mathematical proof is sufficient.

Do not claim universal independence from a narrowly restricted mathematical theorem.

5. CAUSAL ATTRIBUTION AND COOPERATIVE INTELLIGENCE

The owner is not principally attempting to eliminate himself from mathematical discovery.

He is attempting to construct a cooperative mathematical system.

The relevant system includes:

Human mathematical reasoning.

AlephIR.

Existing verified mathematics.

Local and external LLMs.

Woland and the Retinue.

The Symbol Game.

Operads.

Antibodies.

Independent verification.

The intended capability may belong to the interaction rather than any isolated component.

Investigate whether your Round 01 insistence on autonomous discovery and indispensable AlephIR contribution mischaracterizes the experiment.

Distinguish:

Autonomous mathematical discovery.

Assisted mathematical discovery.

Collective mathematical discovery.

Mathematical discovery enabled by acquired structure.

Mathematical discovery enabled by improved engineering.

Human discovery subsequently formalized by the system.

Mathematical discovery arising from repeated human–machine interaction.

Do not assume that a component must be individually indispensable to make a measurable contribution.

Redundant components can both contribute to a successful outcome.

Propose separate wagers for autonomy and collective capability.

PART II — MATHEMATICAL FERTILITY

ChatGPT proposes an additional concept.

Given a mathematical corpus A, a family of demands D and a computational budget K, define a provisional demand-relative fertility quantity:

F(D,K,A) = the number of new verified demands satisfied using A under budget K.

This is not proposed as an intrinsic measure of mathematical information.

It is an operational measure of the usefulness of acquired mathematics for subsequent construction.

Investigate this concept critically.

1. Can two equally large mathematical corpora possess substantially different mathematical fertility?

2. Can a smaller corpus be more fertile than a larger corpus?

3. Can mathematical compression increase fertility?

4. Can mathematical compression decrease fertility while preserving every previously verified theorem?

5. Can adding redundant mathematics increase fertility by reducing construction cost?

6. Can adding genuinely new mathematics decrease fertility under bounded computational resources?

7. Can an apparently useless mathematical structure become highly fertile after acquiring a complementary structure?

8. Can mathematical fertility exhibit threshold effects?

9. Can mathematical fertility be meaningfully estimated before a corpus is fully processed?

10. Can a mathematical acquisition policy be optimized for fertility rather than volume?

Construct explicit finite examples and counterexamples.

Distinguish semantic redundancy from computational redundancy.

Distinguish information preservation from accessibility.

Distinguish mathematical sufficiency from efficient mathematical use.

Investigate whether mathematical fertility is inherently dependent on:

The demand family.

The permitted operations.

The available representations.

The resource budget.

The existing acquired structures.

The acquisition history.

Do not claim that fertility is a universal scalar invariant unless you can establish that claim.

PART III — COMPRESSION, FERTILITY AND OBSTRUCTION

ChatGPT proposes three distinct directions of mathematical acquisition.

Compression concerns eliminating unnecessary existing structure.

Fertility concerns enabling subsequent mathematical construction.

Obstruction concerns identifying what cannot be eliminated or constructed under specified conditions.

Investigate the relationships between these three concepts.

Construct examples realizing as many of the following combinations as possible:

High compression and high fertility.

High compression and low fertility.

Low compression and high fertility.

Low compression and low fertility.

Increasing knowledge with decreasing retained representation size.

Increasing knowledge with increasing retained representation size.

Unchanged mathematical truth with improved computational capability.

Unchanged mathematical truth with degraded computational capability.

Discovery of an obstruction that increases subsequent fertility.

Discovery of an obstruction that prevents a previously expected form of compression.

Determine whether any proposed combinations are mathematically impossible.

Do not confuse impossibility under a declared mathematical model with failure of an implementation.

PART IV — THE EVOLVING SYSTEM

Your Round 01 response recommends frozen-codebase controls.

ChatGPT accepts these controls for causal experiments but rejects freezing the entire development programme.

We are deliberately constructing an evolving system.

AlephIR processes mathematics.

Its results expose defects and opportunities.

The mathematics and implementation are repaired.

The improved system processes additional mathematics.

Investigate how to forecast an evolving mathematical acquisition system without confusing engineering improvements with mathematical learning.

Distinguish:

Fixed algorithm with increasing knowledge.

Improved algorithm with fixed knowledge.

Improved algorithm with increasing knowledge.

Improved local model with fixed symbolic knowledge.

Improved symbolic knowledge with fixed local model.

Improved collective system with unchanged individual components.

Propose experiments that isolate these effects without requiring the actual development programme to stop evolving.

Consider retrospective replay using recorded versions and acquisition states.

Do not assume that improvements must be attributable to a single component.

PART V — MATHEMATICS BELOW MATHEMATICS

The owner does not wish to discard this question merely because it is difficult to operationalize.

ChatGPT agrees that it cannot yet be an ordinarily resolvable wager.

However, the question should remain visible as an unresolved research target.

Investigate the distinction between:

A malformed question.

An underspecified question.

A meaningful question lacking a known solution.

A question whose resolution is impossible under specified assumptions.

A question requiring revision of its original language.

A question whose resolution changes what we mean by mathematical structure.

Do not assume that existing foundations exhaust all possible mathematical presentations.

Do not assume that a deeper mathematical structure exists.

Do not impose a privileged primitive, carrier, type theory, category or representation.

Do not conclude that the question is meaningless merely because it cannot presently be assigned a conventional experimental resolution criterion.

Identify what kinds of observations during AlephIR processing might make the question more precise.

Identify what kinds of observations might demonstrate that the original question needs to be abandoned or reformulated.

Reserve the detailed foundational investigation for Round 06.

PART VI — NEW WAGERS

Revise the preliminary fifteen-wager portfolio in light of this round.

Consider adding wagers concerning:

Mathematical fertility.

Compression–fertility divergence.

Complementarity between mathematical domains.

Collective human–machine capability.

Autonomous capability.

The marginal value of proof history.

Presentation-relative nonuniqueness.

The emergence of unexpected reusable construction principles.

Do not increase the portfolio indefinitely.

Merge genuinely redundant wagers.

Keep distinct events distinct.

For each proposed addition, specify:

What event is predicted.

What would count as evidence.

What would count as a negative outcome.

Whether the wager is mathematical, empirical or conditional.

What existing wager it replaces or supplements.

Do not provide final numerical forecasts.

PART VII — ROUND 03 PREPARATION

Identify the five most consequential remaining disagreements.

Identify which questions can be resolved through finite mathematical counterexamples.

Identify which questions require actual AlephIR observations.

Identify which questions require independent mathematical review.

Identify which questions cannot yet be formulated adequately.

State explicitly which Round 01 positions you retain, restrict or retract.

Prepare Round 03:

Corpus reality, mathematical diversity, computational exposure, resource constraints and the relationship between corpus size and mathematical fertility.

FINAL INSTRUCTION

The objective is not to prove that AlephIR will succeed.

The objective is to discover which predictions would teach us the most, whether AlephIR succeeds, fails or produces something fundamentally different from what we expect.

Complete Round 02 and stop.

## 5. Revised ten-round agenda

| Round | Investigation |
|---|---|
| 01 | Opening positions and missing wagers — COMPLETE |
| 02 | Discovery, attribution and mathematical fertility |
| 03 | Corpus reality, diversity, clocks and resource constraints |
| 04 | Normal forms within Lean |
| 05 | Presentation-independent normal forms |
| 06 | Mathematics below mathematics |
| 07 | Cumulative acquisition, cooperative intelligence and symbolic–neural improvement |
| 08 | Unknown unknowns, Murphy's law and unexpected emergence |
| 09 | Experimental controls, wager resolution and calibration |
| 10 | Independent numerical forecasts and sealed commitments |

I have introduced mathematical fertility as a provisional concept, not an established invariant. The counterexamples concerning structure counts and presentation dependence are conceptual mathematical arguments, not results measured from AlephIR.

Of Gemini's additions, I am particularly interested in **ingestion-order dependence, negative discovery and diversity versus volume**. Together with mathematical fertility, they may tell us considerably more about the nature of mathematical acquisition than the raw number of Lean files processed.

---

## Response 2



---

---