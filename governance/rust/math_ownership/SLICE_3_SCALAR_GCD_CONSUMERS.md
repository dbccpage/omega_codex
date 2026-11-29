# Slice 3: signed and unsigned GCD consumers

The [pre-edit routines](slice3_scalar_gcd_consumers_routines.jsonl) bind three
audited consumers to the actual existing number-theory GCD APIs. Retire the
private Core witness and CAPM signed loops and the inline learning-rate loop. No
new math backend, carrier, alias, wrapper or provider body is needed.

Core witness retains denominator-zero refusal before denominator-sign checked
negations and checked scalar magnitudes. The existing canonical signed GCD also
refuses either i64 minimum, even when a reduced result could fit. Public
exact_trichotomy and enum fields remain unchanged. CAPM retains its positive
denominator constructor, degree check, market subtraction, checked product and
ordered divisions. Its retired private both-zero fallback is unreachable through
the public constructor. Learning rate retains label, step and unit interval
guards and the full-width NotReduced GCD payload; it never silently normalizes
supplied spelling.

The science crates already normally depend on number theory. Add only the
already locked normal Core types dependency, after verifying that the provider
has no dependency path back to it. The exact lock change must be one dependency
edge, with no new package or unrelated manifest change. All thirteen other
original functions and historical receipts stay byte-identical.

Add six literal full-width/sign/zero/error-order unit methods. Retain three
canonical signed and two unsigned provider units, one old Core witness unit, one
old CAPM unit and two old learning-rate units: fifteen selected methods. Keep
the findings open until focused native package tests pass. Per-file unit-only
coverage remains unmeasured; no whole-workspace or Lean run is claimed.

 Current focused local verification

Local verification at 568fc11077e9029cf5efb6944651d5e454823794: 15 unit and 0
integration methods passed, zero failed or ignored. The actual --lib/--test
commands and reversible raw logs are recorded in
scalar_gcd_consumers_local_verification.json. Per-file unit-only coverage
remains unmeasured.

The [local integration record](scalar_gcd_consumers_local_verification.json)
binds the current ownership artifacts and verifies the original receipt at its
own historical revision. Original plans and published evidence remain frozen.
The user authorizes local Rust tests and review as the merge gate, ignoring
CircleCI credit failures and app goal status.
