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



---