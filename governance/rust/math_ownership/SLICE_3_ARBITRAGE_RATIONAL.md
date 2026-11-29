# Slice 3: arbitrage rational carrier and checked products

The [pre-edit routine](slice3_arbitrage_rational_routines.jsonl) moves the
complete private rational carrier, normalization and multiplication into an
actual checked i128 number-theory API. Existing num-rational 0.4.2 owns reduction.
Its CheckedMul cross-cancels; the old caller checks component products before
reduction and may refuse a cancellable product. Preserve that exact boundary.

The math type privately stores `Ratio<i128>`, refuses zero denominator and either
MIN before reduction, and compares canonical parts directly. Its checked
product checks numerator then denominator products before constructing the
result. The economics import name Frac refers to that real math type; domain
adapters retain error mapping. Keep graph validation, traversal, seeding and
report tuples unchanged. No new backend, Cargo edge or unused constant.

Six new provider units include bounded independent rational representatives
and products, literal full-width/sign/zero/MIN cases and product-boundary
controls. Two new caller units retain public results and old refusal policy.
Retain three old caller and three wide-GCD units: fourteen selected methods.
Keep the scalar finding open until native execution passes.

The [graph counterexample](arbitrage_reverse_edge_counterexample.json)
independently checks a valid exact assignment for one reverse edge, which the
old code refuses. Its source-extraction methods are historical reproduction,
not package test coverage. The [separate graph routine](slice3_arbitrage_graph_routines.jsonl)
requires an actual solver survey and correctness repair. Add that open finding;
the file stays dirty after scalar ownership is repaired. This batch does not
certify graph completeness. Historical plans and receipts remain frozen;
per-file unit-only coverage is unmeasured, with no workspace-wide or Lean run.

Current focused local verification

Local verification at c4434dc3d2bf22364cec95b3171cc084a9b9710a: 14 unit and 0
integration methods passed, zero failed or ignored. The actual --lib/--test
commands and reversible raw logs are recorded in
arbitrage_rational_local_verification.json. Per-file unit-only coverage remains
unmeasured.

The [local integration record](arbitrage_rational_local_verification.json) binds
the current ownership artifacts and verifies the original receipt at its own
historical revision. Original plans and published evidence remain frozen. The
user authorizes local Rust tests and review as the merge gate, ignoring CircleCI
credit failures and app goal status.

Upstream fixture integration

The later main integration adds two checks_g07 fixture files. Both are
non-math; the S4b interval-pair complex product receives a separate open
math-ownership finding. The scalar package dependency sources and lock entries
remain identical to the fourteen-method passing snapshot, so that exact result
is reused. The original verification is frozen; the
[new integration record](arbitrage_rational_upstream_integration_local_verification.json)
binds the expanded census and explicit reuse proof. No new Rust run is claimed.
