# Overlap fermions and chiral residuals (FSP)

Measure the Ginsparg–Wilson residual, change in fermionic action, spectral gap and index of a declared finite overlap operator.

[Contract](nf.physics.cdt_overlap_fermions_fsp.yaml) · [Route diagram](nf.physics.cdt_overlap_fermions_fsp.svg) · [Earlier catalog edition](nf.physics.cdt_overlap_fermions.md)

## Scope and evidence

The overlap construction supplies a finite operator whose chiral residual and index can be measured. A measured residual does not reconstruct the input geometry. Chiral consistency, the gap, locality and the index depend on the same supplied operator. Each uses its own criterion.

Compare the finite operator residual and action change with their tolerances and inspect the gap and index diagnostics.

This operational contract has **active** status. The source contract lists verification as **executable**. The four-pillar assessment leaves relational true-normal-form qualification false. [FSP audit](../atlas/archive/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/docs/normal_form_audit.md)

## Terminal routes

| Local disposition | Canonical terminal |
| --- | --- |
| `ExactChiralOverlapPreserved` | `Escalate` |
| `GinspargWilsonLocalityObstruction` | `Escalate` |
| `GinspargWilsonRelationBreach` | `Escalate` |
| `ChiralInvarianceViolation` | `Escalate` |

Certification grants no authority. [Archived source contract](https://github.com/dbccpage/omega_codex/blob/070233394d1dce4eef5a74dbad8700d36776b37c/atlas/archive/quantum_like_files/fsp/normal_forms/nf.physics.cdt_overlap_fermions.yaml)
