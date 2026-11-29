# Slice 3: QM campaign totient ownership

## Historical implementation plan

The [pre-edit routine](slice3_qm_totient_routines.jsonl) pins the actual campaign
and canonical provider sources. Despite its physics location, this file's
behavior is pure number theory: count totients twice and check a fixed identity.
Its classification remains pure_math; relocation belongs to a later round.

Retire its private Euclidean gcd and both local totient algorithms. Keep the
private conductor-zero refusal, then call the actual canonical
`engine_number_theory::polynomial::euler_phi(usize)`. That provider returns zero
at zero, which is intentionally not the campaign's policy. No narrowing,
backend, Cargo edge or source move is needed. The public verify body and its
checked product, result four and error strings remain byte-identical.

The local readings-disagree self-check is retired with its duplicated
algorithms. The canonical provider already has an independent definition-count
and divisor-sum test over 1..200, plus literal 0/1/97/120 cases. Its division
bound avoids the old saturated square guard; a native-word power-of-two caller
case tests the full usize width without an impractical large-prime search.

Two new caller methods cover the fixed campaign result and zero/unit/native-word
boundaries. Run the existing canonical provider unit as well, unless an exact
matching completed result can be reused. Three methods are planned; native
execution is unrun and the finding stays open until verified.

Keep original evidence frozen. Use the shared cache, host lock, one core/job,
and disk guards. Prune the previous graph batch's completed owned outputs at
the next free slot. No full workspace or Lean run is claimed, and per-file
unit-only coverage remains unmeasured.

Upstream source refresh

The [checker source review](qm_totient_upstream_source_review.json) records two
merged source updates to Cargo registration/dispatch and error handling. The
existing Kahn traversal finding remains open; its source prefix is byte-identical.
No new math capability was added. This update is integrated before the first
totient native run; the scoped units do not execute those checker dispatchers.

Direct-source test refinement

The [stopped attempt](qm_totient_monolithic_stopped.json) preserves the one
passing provider unit and the author-stopped monolithic QM code-generation
command. No caller method ran in that attempt. The
[pre-manifest refinement](slice3_qm_totient_test_refinement.json) registers the
actual pure-math source as a number-theory test target, with no copy or move.
The new evidence ceiling is one provider unit and two source integration
methods. A complete QM crate test build is not claimed; unit-only coverage
remains unmeasured.

## Completed native execution and ownership review

The [pause handoff](qm_totient_pause_handoff.json) preserves the completed run
at e8246999982f88a96174cdcd8f67e832b68311ef, including reversible raw receipt and
logs. It reports one provider unit and two direct-source integration methods,
zero failed or ignored. The exact provider tree, caller, workspace manifest
and lockfile still match after current-main integration, so this review reuses
that run. It does not add the stopped attempt's counts.

The [completion record](qm_totient_review_completion.json) binds that evidence,
resolves only the selected totient finding, and retains the previous review
rows. Integrated source reviews are refreshed, including the repaired normal
form checkers and coordinate guards; unrelated findings and every mathematical
proof obligation keep their states. Unit-only coverage remains unmeasured.
