# Boundary-quotient repair (FSP)

Route a write against the declared boundary of a cached select-project-join-aggregate query. A witness for ω = d₀α licenses an additive repair.

[Contract](nf.change.bqnf_fsp.yaml) · [Route diagram](nf.change.bqnf_fsp.svg) · [Earlier catalog edition](nf.change.bqnf.md)

## Scope and evidence

On the declared additive fragment, applying the witnessed delta recovers the query result after the write. The boundary, aggregate, and repair policy must travel with the delta. An exact repair of one query gives no dependency cover for another.

Check the write against the boundary, then check the repair witness or report the residual. Missing evidence takes the declared fallback route.

This operational contract has **draft** status. The source contract lists verification as **absent**. The four-pillar assessment leaves relational true-normal-form qualification false. [FSP audit](../atlas/archive/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/docs/normal_form_audit.md)

## Terminal routes

| Local disposition | Canonical terminal |
| --- | --- |
| `Preserve` | `Preserve` |
| `Repair` | `Repair` |
| `Invalidate` | `Invalidate` |
| `Recompute` | `Recompute` |
| `Serialize` | `Serialize` |
| `Lift` | `Lift` |
| `Unsupported` | `Unsupported` |
| `ConservativeInvalidate` | `ConservativeInvalidate` |
| `Escalate` | `Escalate` |
| `ClosureFailure` | `ClosureFailure` |
| `Residual` | `Escalate` |

Certification grants no authority. [Archived source contract](https://github.com/dbccpage/omega_codex/blob/070233394d1dce4eef5a74dbad8700d36776b37c/atlas/archive/quantum_like_files/fsp/normal_forms/nf.change.bqnf.yaml)
