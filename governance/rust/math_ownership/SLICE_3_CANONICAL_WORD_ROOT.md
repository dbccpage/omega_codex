# Slice 3: canonical roots for checked word inversion

The canonical-start-word census implemented a private u128 floor-square-root
search. Its sole caller, square-shell inversion, now calls the existing
number-theory checked_integer_sqrt API directly and converts the result back
with checked to_u128. The [pre-edit routine](slice3_canonical_word_root_routine.json)
was committed before implementation. The
[receipt](slice3_canonical_word_root_receipt.json) records source checks and
pending native execution; the ownership finding remains open.

Inputs widen losslessly from u128 to BigInt. A floor root needs at most 64 bits,
so the checked conversion preserves the full old input range without signed
narrowing, a scalar-work cap or a default-zero fallback. This uses a small BigInt
allocation instead of the local stack-only search; allocation-free behavior is
not claimed. Both provider and caller APIs are real existing code.

Every other inverse check remains byte-identical: square multiplication,
next-root addition, next-square checked multiplication, shell bound and offset.
The upper shell still returns None when its exclusive next square cannot fit
u128, including u128::MAX. This batch does not broaden that separate refusal.
All 26 other original function bodies, including both existing census units,
are byte-identical. The census, its fixed arguments, 259-row cost, claim prose
and Lean files remain unchanged.

Two new caller unit methods cover fourteen accepted literal cases and two
checked-overflow refusal cases. They include zero/small squares and neighbours,
inputs around 2^126, the last accepted shell and the existing upper-shell refusal.
A bounded Python math.isqrt/square-shell preflight checks those expectations;
it does not execute Rust or establish a general theorem.

The kernel gains one normal engine_number_theory dependency and its lock entry.
Its existing BigInt and num-traits dependencies supply lossless construction and
checked conversion. Full offline locked metadata resolves 369 packages / 92
workspace members and confirms no normal/build dependency path back from number
theory. The provider source, exports, dependencies and tests are unchanged.

CI retains all 15 previous Rust commands and selects three existing provider
integer-root unit methods and four caller unit methods, including the two new
ones. All seven selected executions are UNRUN at publication. Rust/YAML parsing
and metadata resolution do not establish native compilation or test success.

Discovery and complete ownership data are regenerated at the committed source
revision. The five census artifacts and raw Git inputs are checked. Only one
source review changes; the existing provider catalog entry is reused unchanged.
Historical receipts, pre-edit plans and mutation metadata stay frozen. The file
remains pure_math and dirty pending native verification. Other remediation PRs
are independent snapshots and are not resealed by this batch.

CircleCI reports exhausted free-plan credits for currently published jobs. The
CI-route choice remains pending and no local native build resumed after the disk
stop. Per-file 85% unit-only executable-line coverage remains unmeasured; no full
workspace test, general computation theorem or authority result is claimed.
