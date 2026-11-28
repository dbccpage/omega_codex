# Slice 3: physics GCD callers

The base is merged PR #628 at
`98aed97caaf220398c84200fc10f9e8c65b0c928`. The
[source-bound routines](slice3_weyl_routines.jsonl) are recorded before editing.
This batch addresses the Weyl module's sole GCD finding and an unused CLI-test
copy. It does not depend on the checked signed-GCD batch in PR #627.

Replace the Weyl determinant check's `gcd(2, p)` directly with the existing
`engine_number_theory::rational::gcd_usize`. Both implementations use full-width
unsigned integers, return zero for `(0, 0)` and return `n` for `(0, n)`.
The sole current call uses 2 and a validated odd prime. The provider delegates
to `num_integer::Integer::gcd`; no local algorithm or public forwarding facade
is introduced. Retire the CLI test's unused `gcd_pos`; its complete syntax tree
has no caller. Preserve every other pre-existing function body in both files.

Add a number-theory unit test for zero and word-boundary GCD cases. Add focused
Weyl unit tests for literal schema counts and the existing over-budget refusal
payload. Preserve the existing sample-prime, composite and CLI regressions.
Hosted CI must run the provider test, the complete selected Weyl unit group and
the CLI target. No local native build resumes after the recorded disk stop.

Re-review changed source bytes, refresh discovery, inspect all remaining local
GCD declarations and validate both audit views. Keep findings open until their
actual focused tests pass. Existing engineering-score and historical receipts
retain their original source bindings. These finite tests establish neither
the listed theorem obligations nor the per-file 85 percent unit-only floor.
