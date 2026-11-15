# Parked S5 proposal: bounded worker composition and evidence reuse

Status: **parked on 2026-11-14; no S5 implementation authorized or performed**.
The [scope decision](README.md) supersedes the proposed work schedule below.
The January 1, 2027 physical reminder is disabled; there is no scheduled restart.

Prepared 2026-11-14 and retained as an unapproved historical proposal. The
deliverables, effort allowance and benchmark thresholds below are possibilities,
not an active work queue. The existing S4 software remains available; no physical
acceptance is claimed.

The question is: **can several workers share checked results and dependencies
to reduce repeated work, while retaining the same acceptance guarantees and
completion under a fixed budget?** A tie or slowdown against competent ordinary
Rust is an acceptable experimental result. Approval would cover this bounded
experiment, not subsequent LLM integration or a general distributed engine.

## Sources and existing boundary

- The S5 row and experiment design in [EXPERIMENTS.md](../../dag/derivations/integration/omega_products_2026-11-13/EXPERIMENTS.md): three
  task families, controlled workers, ablations, fair baselines; allowance
  **48 engineering hours including up to 7 hours of user participation**.
- Inspected code at `f934db57784988958a2e562ec5646164a161c704`. Its tracked tree
  equals the merged S4 tree at `156b9733b32a613d63dbfe57baf9b8bf7d449198`.
  Pin the actual implementation baseline again when implementation is agreed.
- S1 [contract](../../code/rust/autop_s1/contract.json), independent
  [checker](../../code/rust/autop_s1/src/verify.rs), and C5 finite kernel;
  DER-342/338/339 provide exact edit minima and the hidden-chord read model.
- S2 [contract](../../code/rust/autop_s2/contract.json), interpreter and
  [capability boundary](../../code/rust/autop_s2/src/bridge.rs); S3
  [selected core](../../dag/derivations/integration/omega_products_2026-11-13/s3/README.md) and its query membership/evaluation results.
- S4's [review](../../dag/derivations/integration/omega_products_2026-11-13/s4/review/REVIEW.md): live evidence requires the exact binding
  and issuing ledger; replay is not a new authority. Its hardware path is
  not needed to run S5.
- DER-39 [BehavioralQuotient.lean](../../lean4/WitnessedDifference/BehavioralQuotient.lean)
  distinguishes equality of one report from equality under all declared
  continuations. It motivates a negative reuse test; this proposal does not
  claim a general executable equivalence solver or prompt-equivalence theorem.

Current practical limits matter. S2 permits at most **4,096 rows per materialized
relation**, with cumulative allocation and fuel caps. The roadmap's exploratory
10,000-row figure is therefore narrowed here. Also, S1 receipts contain the
specified planner-work accounting; S5 must not relabel that as measured CPU
work or alter those receipts to advertise cache savings.

Incremental computation and checked certificates already have substantial prior
art: [differential dataflow](https://www.microsoft.com/en-us/research/publication/differential-dataflow/)
and [proof-carrying code](https://www.cs.cmu.edu/~fox/pcc-bib.html) are comparison
points. This experiment tests a particular integration and its costs; it does
not establish novelty by combining familiar mechanisms.

## Assumptions for agreement

1. One laptop, existing Rust dependencies and pinned Lean 4.33.0. All test
   environments are deterministic synthetic fixtures. Hardware, paid API calls,
   cloud services, new model downloads and purchases are unnecessary.
2. Workers are small deterministic Rust proposers that exchange bounded typed
   requests/results with one coordinator. They can return wrong, stale,
   duplicated, missing or reordered messages. The coordinator, checker,
   observation fixture and dependency extractor are trusted infrastructure.
   In-process encapsulation is not protection from hostile native code.
3. Use a deterministic event scheduler for **one or four logical workers**.
   This tests composition, order and accounting. It makes no claim about
   distributed consensus, OS process isolation or parallel CPU throughput.
4. Snapshots are immutable and versioned. An update supplies a new snapshot;
   no worker commits a real edit. C5 remains the admitted five-edge F2 problem
   with Hamming edit price and the existing offered-instrument semantics.
5. Only the fixture authority owns the hidden chord. Public task IDs, seeds,
   budgets and scheduling order are allocated independently of it. The
   evaluator's ground truth is unavailable to workers and the scheduler.
6. Evidence reuse has two distinct forms. Pure results can be reused only under
   the declared dependency/query equality. A live C5 reading or checked live
   result can be referenced by multiple workers only within the **same exact
   invocation and still-open issuing session**. New requests, versions or
   sessions need new evidence. A cached plan is never a cached physical read.
7. Hashes locate data; exact canonical payload/context comparison validates a
   hit. No digest-injectivity axiom is admitted. Similar outputs or prompts
   are not sufficient reuse criteria.
8. Fix the total work, observation and memory allowances per episode before
   comparing worker counts. Four workers do not receive four times the budget.
   S1 abstract read/edit prices, S2 semantic fuel, actual operations, cache
   bookkeeping, and elapsed time remain separate fields.

## Intended runnable result

A proposed `autop-s5` runner would execute a bounded task graph, collect
candidate results, verify them, and return either a checked result, an explicit
unresolved obligation, a budget stop or a refusal. A machine-readable run
report would record dependencies, worker messages, actual authority calls,
check results, invalidations, work counters, timings and failures.

The coordinator owns issuance and acceptance. Workers can propose an operation
or a candidate; they cannot write the live ledger, declare their own work free,
or turn a saved receipt into authority. Identical pending invocation requests
may be coalesced into one execution. Each waiter receives a reference to that
execution, not a second claim of an independent observation. Every lookup,
delivery and binding check still incurs work.

A cache hit must not bypass the original S1/S2 budget, permission, fuel or
allocation admission. If a cached pure value carries a reference semantic-work
summary, revalidate that summary and apply the original admission before reuse;
charge the actual cache work separately. If this cannot be done soundly for an
operation, execute it normally. S5 does not issue a freshly rewritten S2 receipt
claiming that skipped execution happened. Benchmark the chosen query only where
its reference execution fits the fixed limits; test resource stops separately.

For pure computations, a cache key includes the query/operation identity,
contract, exact typed dependencies and relevant versions. Irrelevant display
metadata may be omitted only for a named projection whose sufficiency is proved.
Changing the question, permissions, prices, source, or a relevant input invalidates
the associated result. Dependency sets are derived by the coordinator from the
selected operations, not accepted solely because a worker declared them.

Start with at most 32 graph nodes and four workers per episode, 128 cache
entries and a 32 MiB cache payload cap, plus a 64 MiB transcript cap. Exceeding
a limit returns a recorded stop. Preserve existing AutoP input, output and fuel
limits. These are proposed engineering bounds, not minima or performance claims.

Use the existing `omega_autop_s2` package for an additional binary/support
module and tests, with no new dependencies or workspace members. S4's firmware
fingerprint includes the workspace manifest and lockfile; avoiding unnecessary
changes to those inputs preserves the corrected image while hardware is
deferred. Adding Lake targets/gates still changes evidence closures: create
new S5 regression receipts and select them explicitly, preserving every S3/S4
receipt and bundle. If an actual firmware input must change, stop and explain
that dependency before widening the slice.

## Three deliberately small task families

| Family | Workload and useful output | Independent check and comparison |
|---|---|---|
| Information acquisition | Existing C5 hidden-chord corpus, with repeated requests from workers, missing/zero-price offers, changes of version and exhausted budgets. Produce the existing checked AutoP repair or residual. | Retain S1/S2 verification and the issued ledger. Compare read-all as a diagnostic, the cheapest sufficient instrument policy, and ordinary Rust using the same optimal C5 policy and coalescing opportunities. |
| Relational updates | One fixed typed selection/equijoin/projection/count pipeline. Insert, delete or replace keyed rows over at most 100 updates. Recompute affected join-key partitions; projection retains the partition key. Start with 256 rows, stress selected cases at 1,024; every intermediate remains within 4,096 and existing fuel limits. | Full AutoP recomputation plus an independently written set oracle after every update. Compare full recomputation, indexed Rust recomputation, and ordinary Rust using the same partition invalidation/cache algorithm. Include duplicate projection support, key changes and high-fanout updates. |
| Constraints and repairs | Fully supplied C5 edge word and edit permissions: all 32 x 32 cases, repeated across tasks with changed masks/versions. Bounded workers propose edit masks and vertex-label witnesses; identical obligations may share a checked pure result. | Independent enumeration of permitted masks and all 16 label assignments checks feasibility, minimum Hamming cost and tie order. Compare the existing packed-bit C5 kernel and an ordinary memoized implementation. Do not grow this into arbitrary sparse boards or generic Gaussian-elimination optimization. |

The third family intentionally supplies the complete board: it tests candidate
composition/check reuse separately from the hidden-information problem in the
first. Its S5 envelope is not an S1 observation receipt. Likewise ordinary
AutoP values retain `Evaluated`/`EvaluationReplayed`; S5 reports an additional
independent finite check without relabeling them as Lean-proved or as physical
`AnswerChecked` observations.

The relational optimization is partition recomputation, not a general
incremental database. Restricting the projection to retain its partition key
makes dependency completeness reviewable. Dropping that key, arbitrary nested
queries, recursive queries and external mutation are outside this slice.

## Baselines, ablations and measurements

Run each family with one worker, four workers sharing only candidate outputs,
and four workers sharing checked results plus dependencies. All variants use
the same task data, available observations, candidate algorithms, deterministic
schedules and total budgets. The ordinary baseline may use the same indices,
deduplication, batching, memoization and checking policy. A single efficient
solver is also a baseline; workers are not assumed to help.

Individually disable observation planning, pure result reuse, targeted
invalidation, and reuse of a successful exact-context check. Each variant
retains mandatory evidence validation. Invalid-context acceptance is a mutant
to reject, never a deployable performance baseline. Include cold starts,
repeated work, mostly unique tasks, frequent invalidation and adversarial
high-fanout workloads so a cache cannot win only on convenient duplicates.

Freeze a versioned correctness corpus and separate development/evaluation
seeds before optimization. No policy is learned in S5; a held-out split here
limits benchmark tuning, not a claim about AI generalization. Keep related
versions of one generated task in the same split. Use at least 10 paired
timing repetitions, alternating variant order, and report distributions and
all seeds rather than the best run.

Measure completed correct tasks, false accepts, valid candidates rejected,
residuals/stops, authority calls and abstract prices, candidate/label checks,
rows/partitions visited, scheduling and cache work, verification time, total
runtime, retained/peak memory where measurable, and serialized evidence bytes.
Charge work before execution and never refund failed attempts. Cache lookup,
key construction, validation, invalidation and serialization are not free.
Do not sum observations, bytes and CPU operations into an unexplained scalar.

Runtime timing includes the actual production checks and orchestration, and
reports both cold and amortized compilation/setup. The independent test oracle
is timed separately and excluded identically from all runtime comparisons.
Release builds and pinned source/toolchain/environment details accompany the
report. OS peak-memory measurements and logical retained bytes are distinct;
if a metric cannot be measured faithfully, report it unavailable.

## Proposed Lean statements and executable checks

Add a small executable finite coordinator/cache model alongside the AutoP Lean
sources. These are **theorem targets**, not results already obtained:

1. **Acceptance remains justified.** A reachable accepted coordinator result
   is either freshly checked or references a prior successful check with
   matching relevant inputs; live evidence additionally belongs to the same
   active issuance context. Prove this by transition invariants. Semantic
   soundness is conditional on the family checker, with the concrete C5 case
   linked to the existing finite specification.
2. **Budget preservation and duplicate delivery.** Every admitted transition
   keeps spent plus outstanding reserved work within its supplied budget;
   duplicated delivery cannot reissue an already completed observation or
   refund work. Message delivery and cache lookup costs remain charged.
3. **Dependency-preserving reuse.** For the selected pure query, equality of
   its complete named dependencies preserves the answer. Updating one key
   partition and recomputing that partition produces the same canonical
   relation as full recomputation, including deletion of the last supporting
   row. Unknown dependencies force recomputation/refusal.
4. **Invalidation.** A relevant input or context change removes eligibility of
   stale entries before acceptance. Add a concrete counterexample where two
   states agree on today's output but differ after a permitted update, so
   caching by output equality fails. General behavioral equivalence is not
   inferred from that finite check.

No new axioms or `sorry`; report actual signatures and each theorem's actual
dependencies, with the existing `propext`/`Quot.sound` ceiling. Operational
JSON dependencies remain separate as in S3. These proofs cover the chosen
transition system and query semantics, not arbitrary Rust, hardware, agents
or distributed execution.

| Required check | Acceptance condition |
|---|---|
| Rust/Lean model comparison | Enumerate all reachable traces of the reduced model: two workers, two tasks, two versions, budgets 0..3, length at most six events. Publish exact event alphabet/counts; every compared state/outcome agrees. This does not cover arbitrary-length interleavings. |
| C5 correctness | Preserve the existing 2,048-case S3 offer/price corpus; exhaust all 1,024 complete-board/edit-mask cases for the repair family, including infeasibility and ties. |
| Relational correctness | Compare every valid single update on every pair of subsets of the four-row small universe with the direct-set oracle; also run frozen larger update streams. All intermediate outputs agree, or both correctly stop/refuse under the stated contract. |
| Binding and fault attacks | Reject forged evidence, old versions/requests, wrong source/query/permissions/prices, cross-task/cross-session replay, resealed receipts, premature acceptance, dropped/reordered/duplicated messages and budget bypass. Unavailable results never become successful ones. |
| Cache/dependency mutants | Removing a required key field, omitting an invalidation, treating one equal output as reusable behavior, or dropping the last projection support must fail on a concrete witness. |
| Saved reports | Serialize, reload and independently audit the result/work/dependency record. Saved replay does not reconstruct live observation authority. |
| Regressions | Offline locked Rust workspace, full pinned Lake build, S1/S2/S3/S4 gates and any other path-required gates. Verify fresh S5 receipts again with recording disabled; preserve existing evidence. The unchanged firmware bundle consistency check must still pass. |

## Completion, utility and effort limits

S5 is delivered when all three bounded families run reproducibly, the stated
checks pass, exact proof/evidence limits are published, and a fair comparative
report includes negative results. On the declared valid corpus require zero
false accepts and no unexplained false rejection; budget stops remain explicit.

The roadmap's 20% continuation target needs an unambiguous cost measure. For
this slice, propose a **net runtime criterion**: at least 20% lower median
end-to-end runtime on one predeclared evaluation family against its strongest
applicable ordinary baseline, at equal completion and budget, with the paired
run distribution reported. Report work-counter savings separately. A reduction
in oracle calls that is erased by orchestration overhead is not a net speed win.
If results tie, favor the simpler design; if slower, report the regression and
stop the performance claim. Correct integration alone may still be useful.
Neither outcome proves novelty or predicts language-model swarm performance.

Plan 48 engineering hours: 6 for contracts/corpora/baselines, 10 for the bounded
coordinator and ledger, 12 for the three family adapters and reuse paths,
10 for Lean/comparison/mutation checks, and 10 for benchmark/regression/report
work. User participation is at most 7 hours within that total, primarily scope
and result review; Codex handles implementation and execution. Aim for one
working week, subject to the measured effort cap. Do not assume an unmeasured
portion of the overall 300-hour programme remains available or invent past logs.
If the allowance cannot cover the selected result, report the gap and rescope
before continuing; do not silently add a general engine or another slice.

## Decisions and remaining questions

Proposed defaults for agreement: all three bounded families above; deterministic
logical workers; no LLM or network integration; exact dependencies and limited
proved pure reuse; no cross-session observation reuse; the unchanged S1/S2
language and receipt semantics; the explicit net-runtime continuation criterion.

The experiments must resolve whether any sharing benefit survives a strong
ordinary baseline, whether dependency bookkeeping costs more than recomputation,
and which workloads make four workers worse than one. A remaining formal
question is how much of the concrete cache/partition implementation can be
connected directly to the Lean model within this cap; anything checked only by
finite comparison must remain labeled that way.

This proposal is the review boundary requested in [AGENTS.md](../../AGENTS.md):
"Before implementing a new reconstruction slice, present its source,
assumptions, intended result, checks, and unresolved questions. Wait for the
user's agreement on that slice." No S5 code, test, benchmark, commit or PR is
performed by this planning record.
