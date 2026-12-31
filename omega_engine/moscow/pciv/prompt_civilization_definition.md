# Prompt Civilization (PCiv): one definition

**AuthorityEffect:** None.
**Status:** Reading of a limited source set, not a verified specification. Nothing here was run.

## Definition

A **Prompt Civilization** is a bookkeeping system in which prompts are kept as immutable, hash-identified records, related to one another only by witnessed causal links, scored by receipts rather than by opinion, and changed only by proposals that a host checks on its own terms. It lets a population of prompts evolve (mutate, recombine, die, resist known failures) while every claim about a prompt stays tied to the receipts it was booked against.

It is a calculus with no authority. It never decides that a prompt is good, correct or allowed to act. It records what was done, what was checked, and what follows from those receipts.

## The parts

1. **Genome and occurrence.** A prompt is a `PromptGenome`: canonical bytes plus protected spans, identified by SHA-256 over canonical JSON (no floats, no timestamps, no metrics). Running it creates an *occurrence*, never a new genome. Views (maturity, eligibility, scores) are derived at a declared revision and re-derived on check; a mismatch is refused.
2. **Two graphs, kept apart.** The *inheritance* graph holds links that exist only for a witnessed causal relation (parent to child). The *reference* graph holds citations. Matching objectives never creates an inheritance link. Descent follows declared inheritance links only, to depth at most 5.
3. **Custody tiers.** Wild, Candidate, Reviewed, Admitted, Suspended, Revoked. New and recombined prompts start Wild. Promotion is a host act on review receipts; no operator, detector or model can grant it. (Code names in the archive say `ADMITTED`; current wording is "terms", per CLAUDE.md.)
4. **Forge.** Mutation operators are proposals only and carry no promotion field. Protected spans (the canalized core) are immutable; a scaffold is plastic. Reserves are split by largest remainder (6/3/1 at N=10). Changes to the checker set take effect only in a later external epoch.
5. **Fitness without a scalar.** Evidence is integer counts of receipts (passes, failures, inconclusive, valid refusals, task-success credit). Selection uses Pareto fronts over (accuracy, cost, robustness) as exact rationals, with a declared tiebreak. A candidate replaces an active prompt only if it weakly dominates on all three and strictly on one. Success credit counts only receipts for the obligation it was issued for; validity or emptiness earns none.
6. **Rank.** Exact rational PageRank over the reference graph, with a certificate the verifier rebuilds. A fitter child lifts its parent. Budget exhaustion is reported, not hidden.
7. **Society and ecology.** Prompts live on finite islands with one best member per behavior cell, so unlike behaviors survive. Pareto migration is capped per epoch and limited by taxonomy. Unmeasured prompts get an exploration quota. Retrieval eligibility (Active, Dormant, Shelved) gates what a query may use; recognizing a domain never makes a prompt eligible, and eligibility needs both local terms and read scope. Convergence is only a finite stopping policy, not a convergence theorem.
8. **Lamarckian immunity.** A falsifying receipt (nonzero cochain residuals) mints an antibody. It propagates along inheritance links in both directions with weight (1/2)^hops for at most 10 hops, keeps its original acquisition and origin (no horizon reset), and is disarmed when the antibody is suspended or revoked. Taint moves forward along causal links under host policy. Protected core invariance: a core never changes across generations.
9. **Pharmacy and the immune kernel.** Detectors (anti-skills) are review operations. They report findings and never repair; a clean report only says named detectors ran on named bytes. An exact immune kit (danger gate needing two signals, thymus self-check, clonal decay, Treg, quorum, proofreading delay, bounded complement cascade, epitope windows) regulates detectors.
10. **Prompt families and workbench.** A family records repair steps, each linked to a DDC letter, an operad operation (named by catalog digest), receipts, calls and a checker verdict; a step counts as linked only when all are present. The workbench composes prompts from proposed operations with host-checked replies; its catalog also claims no admission.
11. **Metabolism.** Failure episodes are mined for motifs (compost to antibody), as the textbook describes for the engine's immune system.

## Laws that hold throughout

- Zero authority: every module carries `AuthorityEffect: None`.
- Zero float: exact rationals and integers only.
- Witness before link: no causal link, antibody or credit without a sealed witness; a constant string is not a digest.
- Detection is separate from repair; proposal is separate from promotion.
- Host owns the trust root: custody, authentication and epoch enactment sit outside the calculus. The crate checks that receipts are present and keeps them; it does not authenticate their issuer.
- Terms, not certainty: a result has force only on the terms that hold between the parties that use it.

## What it is not

- Not a measure of prompt quality, and not a proof that any prompt is correct.
- Not an evolutionary-optimality or population-convergence claim.
- Not the Omega Engine's perception, Hodge healing or Born-weight layer. Those are neighbors that PCiv's antibody and compost story connects to, and the grounding note labels most of that textbook layer as construction, not proved.
- Not a live system in this tree: the Rust crate sits under `src/_archive_omega_engine/prompt_civ`, the Python host in `omega_engine_pciv`, and the experiment data is a record of past runs.

## Source reading and gaps

- Read closely: `prompt_civ` crate docs and headers (society, record, genealogy, immunity, forge, fitness, rank, ecology, pharmacy, immune, prompt_family, matching), the 400-track lesson files, the controller header, the workbench crate header and op catalog, and the experiment files by their first lines.
- Textbooks (`000_grounding_analysis`, `001_the_omega_engine`, `textbook`): they say almost nothing about PCiv by name. They supply the antibody and compost context and the Layer A / Layer B habit of marking what is proved.
- Not read in full: most Python files, the Rust bodies, tests, and the JSONL experiment data. The experiment folder looks like fitness, genealogy and curator-journal records from February 2026 runs; I did not verify what they show.
- The 400-track lessons label themselves "verified"; under the current rule that label is a claim, not a receipt, and I did not check it.
