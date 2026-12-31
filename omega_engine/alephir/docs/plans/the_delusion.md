# AlephIR — From mathematical compression to mathematical infrastructure

The larger opportunity is not to build the best Lean compression utility. It is to build the infrastructure through which machine-generated mathematics becomes **verified, organized, reusable, discoverable and cumulatively productive**.

The distinction matters commercially and mathematically. LLMs are making mathematical generation increasingly inexpensive. They are not making mathematical organization, verification, integration or understanding inexpensive at the same rate.

AlephIR should address that asymmetry.

**Review limitation:** I have not successfully retrieved the attached document or the contents of the three newly supplied repository revisions in this turn. The following is therefore a strategic proposal grounded in our previous AlephIR audits and Omega Engine development, not a completed review of those revisions. I cannot yet identify the page containing “Sloppacalypse.”

---

## 1. The Sloppacalypse is a structural problem

Consider what happens when millions of people and autonomous agents begin generating Lean.

| Problem | Lean kernel alone | Proposed AlephIR capability |
|---|---|---|
| Invalid proof | Rejects | Rejects and records failure patterns |
| Unnecessary axioms | Permits declared axioms | Audits transitive axiom dependencies |
| Duplicate theorem | Accepts | Discovers equivalence candidates |
| Vacuous theorem | Accepts valid proof | Identifies vacuity candidates |
| Incorrect formalization of intended mathematics | Cannot generally determine | Compares against explicit specification contracts |
| Unnecessary hypotheses | Accepts | Searches for stronger formulations |
| Repeated mathematical construction | Accepts | Extracts reusable schemas |
| Unnecessarily complicated proof | Accepts | Searches for economical constructions |
| Contradictory documentation | Does not adjudicate | Binds claims to verified declarations |
| Fragmented mathematical libraries | Does not consolidate | Discovers and verifies correspondences |
| Contaminated training corpus | Does not manage | Enforces training-data admission policies |
| Mathematically valid but unproductive work | Accepts | Evaluates against explicitly supplied demands |

Lean solves an indispensable problem: proof checking.

**AlephIR should solve the problem of what to do with the mathematics after it has been checked—and what questions should be asked before more mathematics is generated.**

That is a substantially larger product category.

---

# 2. The delusional target: a mathematical clearinghouse

Imagine a continuously operating AlephIR installation ingesting:

- Every available public Lean repository.
- Mathlib and its historical revisions.
- Newly published formalized mathematics.
- LLM-generated mathematical repositories.
- Alternative formalizations of existing mathematics.
- Successful and unsuccessful theorem-proving attempts.
- Mathematical counterexamples.
- Informal claims associated with formal declarations.

Instead of accumulating another enormous repository, it maintains a continuously revised mathematical index.

For every incoming declaration, AlephIR attempts to determine:

| Classification | Meaning |
|---|---|
| Known | Already represented by an existing verified declaration |
| Equivalent | Different presentation of an established result |
| Instance | Specialization of a known construction |
| Generalization | Candidate extension of existing mathematics |
| Composable | Can be combined with existing results |
| Redundant | Adds no capability under a specified demand |
| Obstructed | Cannot satisfy a specified demand |
| Contaminated | Depends on disallowed or unverified assumptions |
| Unresolved | Insufficient evidence for classification |
| Novel candidate | No corresponding result found within the declared search boundary |

Novelty must remain search-relative. Failure to find a theorem does not prove that nobody has discovered it.

### The ambitious objective

The world's mathematical repositories could continue growing exponentially while AlephIR's representation of their reusable mathematical content grows substantially more slowly.

Whether that happens is an empirical research question. It is also an excellent commercial benchmark.

We should measure not only bytes compressed but **mathematical capabilities acquired per unit of additional representation**.

---

# 3. Stop measuring compression primarily in bytes

Our previous audit found that schema compression did not yet outperform ordinary compressed DAG storage on the measured corpus.

That is an important negative result, but it may also indicate that we are measuring the wrong primary value.

AlephIR needs several independent compression measures.

| Measure | What is reduced? |
|---|---|
| \(C_0\) | Source bytes |
| \(C_1\) | Expression representation |
| \(C_2\) | Duplicate declarations |
| \(C_3\) | Distinct mathematical constructions |
| \(C_4\) | Proof search effort |
| \(C_5\) | Future LLM token consumption |
| \(C_6\) | Time required to solve subsequent problems |
| \(C_7\) | Human effort required to maintain the corpus |
| \(C_8\) | Training examples required to acquire a capability |

These are not equivalent quantities.

A mathematical schema could increase archive size by 10% while reducing the cost of solving subsequent problems by 90%. That would be a valuable result.

Conversely, a 100:1 archive compression ratio that provides no mathematical reuse may be commercially uninteresting.

The decisive experiment is **prospective compression**:

\[
\text{Does the representation acquired from yesterday's mathematics reduce the cost of tomorrow's mathematics?}
\]

This also provides an experimental connection to the open hypotheses in Apeiron without assuming that learning and compression are identical.

---

# 4. AlephIR as the mathematical memory of Omega Engine

I would not merge all the Omega Engine components into AlephIR.

AlephIR should remain independently useful and commercially deployable. Omega Engine should become its most sophisticated consumer.

The following is a proposed division of responsibilities, not a verified description of the current implementations.

```text
                   OMEGA ENGINE
                         │
               Prompt Civilization
                         │
                    Government
                Anomalon Councils
                         │
                   Woland Retinue
                         │
          ┌──────────────┼──────────────┐
          │              │              │
        CogOps       Symbol Game     Operads
          │              │              │
          └──────────────┼──────────────┘
                         │
              Epistemic Immune System
                         │
                      AlephIR
                         │
                Verified mathematics
                         │
                     Lean kernel
```

This is a responsibility diagram, not a mandatory execution hierarchy.

## 4.1 AlephIR

**Responsibility:** retain and retrieve mathematical evidence.

AlephIR provides declaration identities, dependency closures, equivalence certificates, proof artifacts, counterexamples, schema candidates, normal forms, provenance, axiom censuses and verified reconstruction results.

It should not decide what the Omega Engine ought to believe merely because a declaration exists.

## 4.2 Woland Retinue

**Responsibility:** adjudicate competing proposals.

Woland should receive evidence packets from AlephIR rather than repeatedly asking an LLM to review thousands of lines of mathematics.

For example, an agent proposes a new theorem. AlephIR finds an equivalent declaration, an alternative formulation requiring fewer hypotheses, and a counterexample to the agent's informal generalization.

Woland's adjudication can then operate on these specific differences.

The Retinue becomes progressively less dependent on expensive, repetitive natural-language review.

## 4.3 Symbol Game

**Responsibility:** discover and execute transformations.

AlephIR supplies the mathematical material from which Symbol Game can acquire verified transformations.

The Symbol Game attempts compositions, substitutions and rewrites. AlephIR records the resulting evidence, applicability conditions and failures.

This is potentially a mechanism for acquiring mathematical procedures without requiring an LLM to rediscover those procedures during every encounter.

## 4.4 Operads

**Responsibility:** compose reusable capabilities.

A mathematical operad should be more than a prompt template describing how to solve a problem.

It could reference:

- A verified input contract.
- A collection of mathematical constructions.
- A transformation procedure.
- Applicability conditions.
- A verification procedure.
- Known failure witnesses.
- Composition constraints.

AlephIR provides the mathematical evidence underlying those references.

An operad becomes an executable capability when its procedure and contracts are implemented and verified—not simply when an LLM has written a plausible description.

## 4.5 Epistemic Immune System

**Responsibility:** recognize previously encountered failure mechanisms.

This may be the most commercially important connection.

AlephIR should preserve failures as carefully as successes.

An invalid generalization, an incorrect rewrite, a stale provenance receipt or a vacuous formalization should produce a reusable failure record.

Where the failure admits a mechanically recognizable pattern, it becomes an antibody.

The next agent encountering the same pattern should not need to spend 50,000 tokens rediscovering the objection.

## 4.6 Prompt Civilization

**Responsibility:** cumulative acquisition of problem-solving practices.

A prompt should have a history.

Its successful constructions, failed assumptions, useful subproblems, discovered operads and applicable antibodies should persist independently of the conversation that produced them.

AlephIR supplies stable references to the mathematical content of that history.

The civilization grows by acquiring reusable capabilities, not merely by accumulating conversations.

## 4.7 CogOps

**Responsibility:** execute cognitive procedures.

CogOps should consume the acquired capabilities.

Instead of treating every problem as a new natural-language generation task, it can attempt retrieval, comparison, substitution, composition, verification and obstruction analysis before requesting new LLM reasoning.

This is where the operational value of AlephIR becomes measurable.

---

# 5. Government: Anomalon Councils

The government concept becomes particularly useful if the councils manage actual authority boundaries rather than simply simulate discussions among personas.

I propose the following functional jurisdictions, subject to reconciliation with the existing council implementation.

| Council | Jurisdiction | Required evidence |
|---|---|---|
| Mathematical Integrity | Admission of mathematical claims | Kernel receipts and exact declaration identities |
| Representation | Equivalence, normalization and consolidation | Demand-preservation certificates |
| Acquisition | Admission of new mathematical sources | Provenance, licensing and source identity |
| Discovery | Selection of unresolved mathematical problems | Obstructions and unresolved claims |
| Immune System | Admission and retirement of antibodies | Reproducible failure witnesses |
| Operads | Admission and composition of capabilities | Contracts and verification results |
| Computation | Execution strategy and resource allocation | Cost and performance measurements |
| Education | Local model training and evaluation | Corpus eligibility and held-out evidence |
| Publication | External mathematical and software releases | Release-specific acceptance evidence |
| Treasury | Token, compute and storage expenditure | Actual resource consumption |

The councils should not be ten additional LLM calls.

Most decisions should be mechanically determined by existing policies, evidence and constraints. LLM deliberation is appropriate where those procedures cannot resolve the issue.

### Constitutional constraint

No council should possess the authority to make a mathematical claim true.

A council can authorize expenditure, select a research direction, admit evidence under a policy or publish a result. It cannot substitute its judgment for the required mathematical verification.

This is an operational application of CODA.

---

# 6. The mathematical immune system

Consider a simple example of an agent proposing:

\[
\forall a,b\in\mathbb N,\qquad a-b=b-a.
\]

AlephIR records the rejected claim and the finite counterexample:

\[
a=2,\qquad b=1.
\]

Then:

\[
2-1=1,\qquad 1-2=0.
\]

But storing that counterexample is only the first step.

The more useful acquisition is a failure pattern involving the unjustified treatment of truncated natural-number subtraction as a commutative operation.

| Level | Acquired information |
|---|---|
| 0 | This particular proof failed |
| 1 | This particular proposition is false |
| 2 | A finite counterexample exists |
| 3 | A recognizable family of invalid transformations exists |
| 4 | A mechanically checked guard prevents that transformation |
| 5 | The guard can be reused in other problem-solving procedures |

Levels 3–5 require additional work. They cannot be inferred automatically from a single counterexample.

Nevertheless, this is the kind of acquisition that could make the Epistemic Immune System genuinely cumulative.

**A failure should become an asset whenever its mechanism can be identified and verified.**

---

# 7. The mathematical metabolism

The central Omega Engine process could be understood as a repeated transformation of proposals into acquired capabilities.

```text
New mathematical proposal
           │
           ▼
  Existing evidence search
           │
           ▼
  Operad / antibody lookup
           │
           ▼
  Deterministic execution
           │
           ▼
    Verification attempt
           │
      ┌────┴─────┐
      │          │
   Success     Failure
      │          │
      │       Obstruction
      │          │
      │       Counterexample
      │          │
      │       Antibody candidate
      │          │
      └────┬─────┘
           ▼
    AlephIR acquisition
           │
           ▼
  Improved future capability
```

The LLM is one possible producer of proposals and transformations. It is not the permanent center of the system.

The long-term objective is to increase the proportion of mathematical work performed by acquired, verified procedures.

Define:

\[
R_{\mathrm{reuse}}
=
\frac{
N_{\text{tasks solved by acquired procedures}}
}{
N_{\text{tasks attempted}}
}.
\]

Measure this on a frozen, independently constructed problem distribution, alongside correctness and cost.

If the system learns effectively, we should see an increase in \(R_{\mathrm{reuse}}\) without an unacceptable increase in false acceptance.

---

# 8. The mathematician in a box

The local LLM should not simply be trained on 200,000 Lean files.

It should be trained on the mathematical relationships AlephIR discovers within those files.

| Training task | Expected output |
|---|---|
| Statement recognition | Existing mathematical identity |
| Hypothesis analysis | Candidate unnecessary assumptions |
| Equivalence recognition | Candidate equivalent presentation |
| Proof reconstruction | Verified proof |
| Counterexample generation | Checked finite witness |
| Schema instantiation | Valid mathematical instance |
| Operad selection | Applicable capability |
| Obstruction recognition | Typed failure |
| Dependency prediction | Required mathematical prerequisites |
| Representation selection | Economical adequate representation |

The training corpus should include hard negatives, not just successful proofs.

For example, two statements can have nearly identical expression trees while differing in a mathematically decisive hypothesis.

Teaching a model that difference is potentially more valuable than teaching it to reproduce thousands of equivalent proofs.

### The architectural advantage

A local model does not need to memorize every mathematical theorem if it can reliably retrieve, select and compose verified mathematical capabilities.

That suggests an alternative to scaling model parameters indefinitely:

\[
\text{Small model}
+
\text{Large verified mathematical memory}
+
\text{Acquired executable procedures}.
\]

This is a hypothesis worth testing against conventional fine-tuning and retrieval-augmented generation.

---

# 9. Commercial product family

AlephIR could support several products without requiring several independent codebases.

| Product | Customer | Value |
|---|---|---|
| AlephIR CLI | Lean developers | Search, audit and consolidation |
| AlephIR Gate | AI mathematics companies | Admission control for generated Lean |
| AlephIR Observatory | Research institutions | Mathematical corpus analysis |
| AlephIR Registry | Formal mathematics ecosystem | Verified declaration and provenance index |
| AlephIR Foundry | Model developers | Curated mathematical training data |
| AlephIR Engine | Agent developers | Retrieval and executable mathematical capabilities |
| Omega Engine | Advanced AI users | Governed, cumulative problem-solving system |

The names are provisional. The important decision is to preserve a common implementation.

The most immediate commercial entry point is likely **AlephIR Gate**: a tool that can be placed inside the CI pipeline of an organization generating substantial quantities of Lean.

Its report should answer:

- What mathematics was actually added?
- What was duplicated?
- What assumptions were introduced?
- What existing results were affected?
- What verification evidence is available?
- What remains unresolved?

This could be useful before the more ambitious learning-engine capabilities are complete.

---

# 10. The flagship demonstration: one million declarations

Rather than announce another theoretical development phase, I would establish a public benchmark.

## Project Sloppacalypse

Ingest one million mathematical declarations from heterogeneous Lean sources, subject to availability and licensing.

Measure the following:

| Metric | Aspirational target |
|---|---:|
| Declaration ingestion | 1,000,000 |
| Silent ingestion failures | 0 |
| Unauthorized mathematical promotions | 0 |
| Reproducibility | Identical logical input produces identical logical results |
| Exact duplicate detection | Complete on the supported normalization contract |
| Interrupted ingestion | Recoverable without corpus contamination |
| Mathematical schema discovery | Measured on real corpora |
| Verified reconstruction | Independently measured |
| Prospective problem-solving improvement | At least 2× on a declared benchmark |
| LLM expenditure reduction | At least 50% on a declared benchmark |

These are targets, not established AlephIR capabilities.

The benchmark should include deliberately contaminated declarations, near-equivalent statements, duplicated theorem families, changed upstream definitions, irrelevant hypotheses and unsuccessful proofs.

Publish the unfavorable results alongside the favorable ones.

A credible independent benchmark could establish AlephIR as a reference implementation for mathematical corpus hygiene.

---

# 11. The research result that would matter most

I would formulate the central conjecture as follows.

### CONJECTURE — Cumulative Mathematical Acquisition

There exist mechanically verifiable representations of mathematical experience such that acquiring additional verified mathematics reduces the expected cost of solving previously unseen mathematical problems drawn from a specified distribution.

Let:

\[
K_n
\]

denote the admitted mathematical knowledge after \(n\) acquisition episodes.

Let:

\[
C(K_n,p)
\]

denote the total cost of solving problem \(p\), including retrieval, search, model calls and verification.

For an independently specified problem distribution \(\mathcal D\), investigate whether:

\[
\mathbb E_{p\sim\mathcal D}
[C(K_{n+1},p)]
<
\mathbb E_{p\sim\mathcal D}
[C(K_n,p)].
\]

This is not universally true. Additional knowledge can increase search cost, introduce irrelevant candidates or provide no assistance for the problem distribution.

The research challenge is to identify acquisition and retrieval procedures under which the improvement occurs.

If we can demonstrate that repeatedly on substantial mathematical corpora, we have something more consequential than a compression utility.

We have evidence of a mechanically supported, cumulative mathematical learning process.

---

# 12. What I would authorize next

Given the amount of infrastructure already developed, I would explicitly prohibit another wholesale rebuild.

The next major update should have five objectives.

| Priority | Deliverable |
|---|---|
| P0 | Close the outstanding independent AlephIR integrity audit |
| P1 | Establish a stable mathematical evidence interface for Omega Engine |
| P2 | Implement one complete acquisition loop connecting AlephIR, CogOps, operads and antibodies |
| P3 | Demonstrate measurable improvement on unseen mathematical problems |
| P4 | Package the standalone AlephIR corpus audit product |

The first integrated demonstration need not involve every council or every member of Woland's Retinue.

It needs to establish one complete cycle:

1. Encounter a mathematical problem.
2. Retrieve existing mathematical capabilities.
3. Attempt a solution.
4. Identify an obstruction.
5. Acquire a verified construction or failure pattern.
6. Encounter a different problem.
7. Reuse the acquired capability.
8. Demonstrate lower total solution cost.

That is the minimum convincing demonstration of the larger vision.

---

# 13. The genuinely ambitious position

Most contemporary AI systems accumulate parameters, documents, conversations or embeddings.

Omega Engine could accumulate **verified capabilities and verified knowledge of their limitations**.

AlephIR could provide the mathematical memory. Symbol Game could provide transformations. Operads could provide compositional capabilities. The Epistemic Immune System could retain failure mechanisms. CogOps could execute acquired procedures. Woland could adjudicate unresolved proposals. Government could manage authority and resources. Prompt Civilization could preserve the cumulative history.

These components would then serve one operational purpose rather than remain a collection of individually interesting research programmes.

**The Sloppacalypse is not merely a threat to formal mathematics. It is a potentially enormous supply of unorganized mathematical material.**

AlephIR's opportunity is to turn that material into something that can be verified, understood within explicit limits, reused and improved upon.

The commercial product is mathematical infrastructure. The scientific programme is cumulative mathematical acquisition. The Omega Engine is the system in which we test whether that acquisition produces increasingly capable intelligence.

**Outstanding review work:** the attached document, the pinned AlephIR implementation, Anomalon Councils and CogOps still need to be examined before converting this proposal into an implementation specification. The component interfaces, council jurisdictions, product names and benchmark targets above are my proposals, not verified existing features. No repository changes have been made.