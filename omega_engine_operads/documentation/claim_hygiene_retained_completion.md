# Complete scoring from retained Anthropic responses

The operator authorized repairing the seven scoring errors, reusing retained
responses, preserving earlier evidence, and retaining the original cumulative
120-attempt / $25 limits. This completion uses **zero new provider calls**.

## Scoring policy v2

`oeop.claim-hygiene-scoring.v2` normalizes capitalization in the quoted lexical
term, consistent with the scanner's case-insensitive contract. It preserves path
and line, ignores suggestion wording, and compares report disposition separately.
An unknown quoted term remains a literal prediction: `fundamental` is a false
positive, never an inferred `fundamentally`. A missing or ambiguous quoted term
still refuses normalization. Each route is scored independently, so a direct
route failure cannot suppress a valid composed score.

This is a newly authorized reevaluation under an explicitly different scoring
policy, not a rewrite of the earlier result. Before scoring, the existing offline
reader validates the v4 source receipt, raw responses, fixed fixtures, original
execution/source/model/schema bindings, per-case native execution, and budgets.
The new receipt binds that parent and the scorer source bytes. No model output,
fixture, expected finding, prior report, or prior budget ledger is changed.

```powershell
oeop --workspace . rescore-workflow --input-directory omega_engine_operads/receipts/typed_planning_v4/live --expected-receipt-digest sha256:7b4eed392631ca3b6db7f873c94a24fd812caa55b53f658bc05c8af097911fc5 --output-directory omega_engine_operads/receipts/typed_planning_v5/retained
```

The output directory must be new. `verify_rescore` rechecks the source report,
replays the retained native execution, recomputes all scores, and rejects changed
bindings, metrics, budget totals, or scorer bytes.

Run this command from the source-bound checkout recorded by the v4 receipt. A
later checkout whose execution-driver bytes differ refuses with
`REPLAY_SOURCE_MISMATCH`; that refusal preserves the historical evidence rather
than rewriting it to match newer code.

## Prompt caching

The new opt-in `CachedStructuredAnthropicTransport` works with Woland's existing
`OearsLlmGateway`, `GatewayPolicy`, `BudgetController` and durable budget ledger.
Use `cached_prices()` from the same module for its price observation. Historical
v3/v4 uncached profiles stay pinned; this adapter is for a new execution binding.
Its stable system block carries `cache_control: {type: ephemeral, ttl: 5m}` while
variable user documents stay after the breakpoint. Model, schema, thinking and
system settings participate in a recorded prefix digest. Calls sharing a prefix
refresh the cache through normal use; the implementation sends no paid keepalive
requests and does not pad prompts solely to meet a threshold.

The [Anthropic cache contract](https://platform.claude.com/docs/en/build-with-claude/prompt-caching)
requires 4,096 tokens for this Haiku 4.5 snapshot. Every previous Anthropic call
was shorter: **105 calls, maximum 1,862 input tokens, zero cache-write/read tokens**.
There was no eligible prefix to cache in those calls. A marker alone cannot
produce savings below the threshold. Changing a structured-output schema can
also invalidate reuse, so the prefix digest deliberately includes it.

The [published model tariff](https://platform.claude.com/docs/en/models/haiku-4-5/overview)
is $1/M uncached input, $1.25/M five-minute writes, $0.10/M reads, and $5/M output.
The cache transport reserves the entire 200,000-token input window at the cold
write rate plus 4,096 possible output tokens: **270,480 micro-USD per call**.
No anticipated cache hit reduces admission cost. Usage evidence records all three
input buckets and output separately, with exact nano-USD arithmetic and upward
rounding to micro-USD; no invoice settlement or reservation refund is inferred.
One-hour writes, unexpected service tiers, malformed counts, total input beyond
the context limit, or excess output are refused with raw evidence retained.
The verified tariff expires October 24, 2026 at 00:00 UTC, matching the existing
fail-closed provider policy. Production cache hits were not claimed or purchased
for this zero-inference completion; synthetic cache-write/read tests validate
the request shape, price arithmetic, budget refusal and retention behavior.

Example wiring for a future, separately accounted execution:

```python
from omega_engine_woland.infrastructure.providers.anthropic_cached_bounded import (
    CachedStructuredAnthropicTransport, cached_prices,
)
# Existing gateway/policy/ledger setup, with the run's remaining authority:
gateway = OearsLlmGateway(
    ModelAllowlist.builtin(),
    GatewayPolicy(cached_prices(), BudgetController(remaining_microusd, ledger=ledger), 4096),
    CachedStructuredAnthropicTransport(api_key=credential),
)
```

The prior full suite was not rerun. No Rust code changed; earlier native build
and broader architecture limitations remain documented in the prior delivery.
All results remain Unadmitted with AuthorityEffect: None.

## Completed 50-case result

The retained-response comparison completed with **50/50 paired cases** and
**29/50 agreements (58%)**. All seven previous scoring errors are resolved under
policy v2. Eight finding identities required capitalization normalization across
the routes. The composed `mixed-12` prediction `fundamental` remains a literal
false positive; the expected `fundamentally` remains missed. No synonym repair or
model-answer correction was applied.

| Route | Scored cases | Exact cases | True positive | False positive | False negative | Precision | Recall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct | 50/50 | 27 | 19 | 1 | 40 | 95.00% | 32.20% |
| Composed | 50/50 | 37 | 48 | 4 | 11 | 92.31% | 81.36% |

These metrics now cover the same 50 cases in both routes. Agreement includes
normalized finding identities and report disposition. The pilot demonstrates
limited lexical evaluation on these fixtures; agreement alone is not correctness
or admission.

The completion reused all 30 retained structured-output responses and made
**zero new attempts, with zero new provider cost**. Cumulative accounting remains
**106/120 attempts** and **$23.311168/$25 reserved**, including prior failed runs.
Historical Anthropic usage-priced cost remains **$0.168485**, not invoice-settled;
unused reservations were not released or treated as extra spending authority.

All **35 focused tests passed**, including the actual 50-case offline CLI rescore
and verification with provider requests blocked, ambiguous-identity refusal,
independent route scoring, forged-score rejection, cache write/read accounting,
and hard-budget refusal before dispatch. The generated report also passed a
separate offline native replay. Test-isolation, Git-release and domain inward
dependency checks passed. Hash verification confirmed all **403 prior evidence
files** unchanged across v2, v3 and v4.

The implementation revision is `be3160e6ec73e3517d20b4b6e79df18386cd11ab`.
The completion receipt is
`sha256:28ce3dda1acf9c52a83a8d9de546bb39669700da13f46ccdcdf152d144d67b25`.
The source snapshot and validation manifest bind the exact implementation bytes.

- [Pilot summary](../receipts/typed_planning_v5/pilot-summary.json)
- [Full retained-response report](../receipts/typed_planning_v5/retained/report.json)
- [Independent offline replay](../receipts/typed_planning_v5/retained/replay.json)
- [Historical cache audit](../receipts/typed_planning_v5/cache-audit.json)
- [Source and validation manifest](../receipts/typed_planning_v5/manifest.json)
- [Evidence hashes](../receipts/typed_planning_v5/SHA256SUMS.json)
- [Unchanged previous structured-output report](../receipts/typed_planning_v4/live/report.json)
