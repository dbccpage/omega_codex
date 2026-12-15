Typed workflow planning and claim-hygiene comparison
==================================================

This first release binds the existing five `glossa.*` operations, searches ordered
typed trees, and delegates execution and comparison evidence to Woland. Candidates
remain `Unadmitted`, with `AuthorityEffect: None`. Lexical findings are warnings;
suggestions are never applied and agreement does not establish correctness.

The source baseline is `61bb44bfdb9be097540174bdc7dc2b9f1ec674e3`. The supplied
research report and the baseline rule bytes are pinned in
[baseline.json](../receipts/typed_planning_v1/baseline.json). The clean checkout's
rule matches the existing lesson digest. No lesson was repinned and the original
dirty checkout was preserved.

The review sequence comprises canonical declarations and native bindings,
bounded planning, then the comparison runner, CLI and retained evidence.

| Implemented surface | Owner and behavior |
| --- | --- |
| `load_claim_hygiene_family` | OEOP loads five canonical declarations and generates both `OperationV3` documents and legacy inventory entries. No source selects Python imports. |
| `plan_workflow(request, catalog, validate_graph=...)` | OEOP searches and compiles candidates using only their used source documents. The validator is the existing native workflow adapter. |
| `ClaimHygieneRuntime` | Woland binds deterministic or explicitly configured LLM scanners and runs the existing native ordered plan. Source, implementation, schema, guard and occurrence bindings are checked. |
| `compare_workflow(request, repo_root=..., output_directory=...)` | Woland owns attempts, the existing budget controller, immutable per-attempt files, route scores, and incomplete reports. |
| Immune evaluation and lineage | Remain with OEEIS and Prompt Civilization. This change adds no admission or promotion path. |

`Audit.hype_hits` and `Audit.lint_diff` retain their historical inventory spelling.
Their typed ports use the base colour `Audit` with different schema and validator
identities. Existing wire formats and historical inventory readers are unchanged.

Run from the checkout using its Python environment:

```powershell
python -m omega_engine_operads.frontend.cli.main --workspace . plan-workflow
python -m omega_engine_operads.frontend.cli.main --workspace . compare-workflow --request omega_engine_operads/receipts/typed_planning_v1/deterministic/request.json --output-directory scratch/oeop-deterministic-new
```

`plan-workflow --request request.json` accepts the strict
`oeop.workflow-planning-request.v1` wire in
`contracts/workflow_planning_v1.py`. Its ordered inputs and output each specify
`name`, `colour_id`, `schema_ref`, `schema_digest`, `validator_ref`, and
`validator_digest`. The request also declares allowed operation IDs, effects,
tools and search limits. The CLI's built-in catalog is the claim-hygiene family;
the Python API accepts other source-bound catalogs.

Defaults are 32 operation occurrences, depth 8, 10,000 expanded states and three
candidates. Search consumes each external input occurrence exactly once, keeps
slot order, and invokes no executors. It introduces no copying, dropping,
permutation, feedback or sharing. Candidates rank by operation count, UTF-8
instruction bytes, then structural digest. `FOUND` and `NO_PLAN_WITHIN_BOUNDS`
mean enumeration completed within the declared limits; `SEARCH_BUDGET_EXHAUSTED`
means it did not, and can still carry valid compiled candidates. The default
claim-hygiene search returns one five-operation candidate before exhausting its
state budget. Setting `max_nodes` to 5 completes enumeration for this family.
No result claims global optimality. Positive-operation trees use the existing
`TypedWorkflowV1`; no new identity-only wire is introduced.

The syntax digest compares typed trees across execution profiles. Workflow,
source, operation and execution digests still bind their respective evidence;
the syntax digest does not replace them.

The fixed bank contains five cases in each category: clean, prose violations,
code violations, and mixed. Expectations are explicit data authored separately
from model outputs. Both routes receive the same lexical rules. A direct LLM
call sees both inputs; composed execution calls one prose scanner and one code
scanner. Both use deterministic replacement suggestions and reporting; composed
execution also merges the separate finding lists. Equality compares normalized
path/line/term identities and disposition, excluding suggestion wording.

Historical v1 live requests require an explicit model and cannot exceed 20 cases, 60 total
attempts, 5,000,000 micro-USD or 1,024 output tokens per call. Model fallback and
automatic retries are disabled. A fresh output directory is required, preventing
silent reuse or accidental redispatch on resume. Prompts, raw replies when any
exist, validation failures, provider attempt identities, usage, latency,
reservations and incomplete pairs remain in the report directory. Ledger debits
include pending maximum-liability reservations; they are not all final billed
costs. Missing settlement evidence is reported explicitly.

Retained results:

| Check | Observed result |
| --- | --- |
| Focused Python regression | 123 tests passed; the planner's later test-only isolation refactor also passed its 18 tests. |
| Fresh native kernel targets, `-j 1` | 32 tests passed across `kernel_tests`, `canonical_parity`, and `operad_term_unit`. |
| Deterministic comparison | 20/20 completed pairs agree; each route has 20 true positives, no false positives, no false negatives. Precision and recall are 1.0 for this fixed bank. |
| Replay and mutations | Deterministic replay passed. Controls detect dropped findings, swapped inputs, changed bindings, transplanted receipts and altered score summaries. |
| Live attempt | `INCOMPLETE`, `MODEL_NOT_ALLOWED`; configured model `stealth/space-bunny-alpha`, one admission attempt, zero provider dispatches, zero completed pairs, $0 spent. No model was substituted. |
| Broader native build | Blocked by six existing `omega_functional` compilation errors; no Rust source was changed. |
| Repository governance checks | Domain dependency, test isolation and release checks pass. The broader architecture check reports four unchanged import violations in `omega_engine_operations`. |

The Python integration tests used the pre-existing native host identified by its
SHA-256 in each run. Its build revision was not independently established. The
broader fresh build failed before the `omega_operads` tests could execute. These
results do not establish full-suite or fresh-host-build success.

The [deterministic report](../receipts/typed_planning_v1/deterministic/report.json)
and [live report](../receipts/typed_planning_v1/live/report.json) retain their
source and execution profiles, including bindings for the refused live route.
[SHA256SUMS.json](../receipts/typed_planning_v1/SHA256SUMS.json) binds the evidence
files. Receipt bytes are exempted from Git line-ending conversion in that folder.

Replay the deterministic report without contacting a provider:

```python
from pathlib import Path
from omega_engine_woland.infrastructure.workflow_comparison_replay import replay_deterministic_report

replay_deterministic_report(
    Path("omega_engine_operads/receipts/typed_planning_v1/deterministic"),
    repo_root=Path.cwd(),
    expected_receipt_digest="sha256:c205991bb859a6486764132aa665ba6d507d927439b4b6bbf8f1545471445755",
)
```

Replay requires the recorded implementation and native binary bytes. A binary's
absolute local path may change; its digest may not. The digest is a custody check,
not authentication or admission.

At the v1 delivery, live completion remained open. It required an explicitly configured, allowlisted,
priced model and an existing transport capable of supplying enforceable maximum
liability. The general OpenRouter transport returns no such guarantee, so even
an allowlisted model would encounter the existing hard-budget refusal. Estimated
pricing was not substituted for the requested hard ceiling.

The authorized [v2 extension](claim_hygiene_pilot_v2.md) adds a narrow provider
adapter with enforced price/token bounds and a 50-case, two-case-batch protocol
within 120 attempts and $25. The historical v1 evidence above is unchanged.
The [direct Anthropic continuation](claim_hygiene_anthropic_pilot.md) subsequently
ran all 50 cases within those cumulative ceilings; all 75 responses failed strict
JSON validation, leaving semantic comparison unavailable. Its full negative
result and offline replay are retained separately.
The authorized [structured JSON rerun](claim_hygiene_json_rerun.md) then covered
all 50 cases in 30 more calls, with zero JSON failures, 43 comparable pairs, and
106 cumulative attempts / $23.311168 retained reservations. Scoring failures
remain explicit; the failed run was preserved.

Explicit multi-output networks and the NumPy learning experiment remain the
subsequent releases from the supplied plan. No graph format, feedback loop,
automatic quotienting, repository rename or replacement orchestrator is added by
this first release.


The [retained-response completion](claim_hygiene_retained_completion.md) subsequently
completed all 50 paired comparisons without additional inference: 29 agreements,
106 total attempts, and $23.311168 retained reservations. It preserves the earlier
reports and adds explicit Anthropic prompt-cache accounting for future bindings.
