# Slice 3: canonical binomial counts for bounded consumers

Two private binomial kernels are retired: the NMR multiplet coefficient helper
and the H3 seed integration helper. Their actual callers now use
engine_combinatorics::enumeration::binomial directly, with explicit count
conversion at each call site. The [pre-edit routines](slice3_bounded_binomial_routines.jsonl)
and [provider test plan](slice3_bounded_binomial_plan.json) were committed before
implementation. The [receipt](slice3_bounded_binomial_receipt.json) records source
checks and pending native execution; both findings stay open.

NMR checks an empty label before accepting only degrees 0 through 32. The largest
coefficient is C(32,16)=601080390, so the canonical to_u64 conversion and lossless
u128 widening preserve every reachable coefficient. The constructor retains its
error variants, intensity order, sum/power-of-two checks and physical multiplet
meaning. Eight other original function bodies are byte-identical. Two new units
cover literal zero/small/maximum multiplets and label-before-degree refusal.

The H3 helper was private to an integration test. Its callers use rows 0 through
16 for bit-mask counts and row 100 for a sum. Direct provider calls use u64
arguments and checked BigUint-to-u128 conversion; the largest old intermediate
product on this bounded domain fits u128. All 16 other original bodies, the
three-site model/BFS, ranges, order and fixed claim assertions are byte-identical.
The bounded state enumeration remains an independent integration oracle with no
production API; it is not replaced by another binomial implementation.

The canonical provider's limit is min(k,n-k)<=16384. These callers need at most
50, so neither loses a reachable input or gains a mathematical resource refusal.
Other unbounded/public binomial copies have different overflow and refusal terms
and are outside this batch. No new counting API, scalar family or facade is added.

All 15 original provider function bodies are unchanged. Two new provider units
exercise literal coefficients, full-u64 arguments, output beyond u128, explicit
work-bound refusal, k>n behavior and u64 narrowing. Exact expected coefficients
come from bounded standard-library binomial calculations and are stored as test
constants; the source preflight is separate from Rust execution.

Chemistry gains a normal combinatorics dependency. checks_g10 gains only a test
dependency and uses its existing num-traits conversion dependency. Both matching
lock entries are updated. Full offline locked metadata resolves 369 packages /
92 workspace members, confirms the actual integration target and finds no normal
or build dependency path back from combinatorics to either consumer.

CI retains all 15 previous Rust commands and selects two provider units, five NMR
caller units and one H3 integration method: seven unit / one integration execution.
Four unit methods are new. All eight selected executions are UNRUN at publication;
parsing and resolution do not establish compilation or test success.

Discovery and complete ownership data are regenerated at the committed source
revision. All five census artifacts and raw Git input bytes are checked. Three
source review rows and one real provider catalog entry change; unrelated rows,
historical receipts, pre-edit plans and mutation metadata remain frozen. The
provider remains pure_math and clean for ownership; both remediated consumers
retain their pending findings and dirty flags until native verification.

CircleCI reports exhausted free-plan credits for current published jobs. The
CI-route choice remains pending and no local native build resumed after the disk
stop. Per-file 85% unit-only executable-line coverage remains unmeasured; no full
workspace test, general theorem or authority result is claimed.


Current focused local verification

Local verification at b8e62943ace64fd66868f8b30e5c813724c88207: 7 unit and 1 integration methods passed, zero failed or ignored. The actual --lib/--test commands and reversible raw logs are recorded in bounded_binomial_local_verification.json. Per-file unit-only coverage remains unmeasured.

The [local integration record](bounded_binomial_local_verification.json) binds the current ownership artifacts and verifies the original receipt at its own historical revision. Original plans and published evidence remain frozen. The user authorizes local Rust tests and review as the merge gate, ignoring CircleCI credit failures and app goal status.
