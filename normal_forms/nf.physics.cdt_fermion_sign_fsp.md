# Finite determinant signs and cancellation (FSP)

For a finite model with a real determinant, a supplied fixed-point-free involution cancels opposite-sign rows of equal weight.

[Contract](nf.physics.cdt_fermion_sign_fsp.yaml) · [Route diagram](nf.physics.cdt_fermion_sign_fsp.svg) · [Earlier catalog edition](nf.physics.cdt_fermion_sign.md)

## Scope and evidence

Adding the surviving signed rows recovers the original signed sum once all pairs pass the involution check. Cancellation depends on both the sign and the weight of each pair. The quotient distance alone places no lower bound on the average sign.

With equal weights and signs +1 and −1, the average sign is zero. Taking d₀ to be the identity makes the quotient distance zero as well. This witness refutes the proposed bound ⟨sign⟩ ≥ 1 − Φ₁/‖c₁‖₁.

Check that the supplied pairing is an involution without fixed points and compare the signs and weights of its pairs.

This operational contract has **active** status. The source contract lists verification as **executable**. The four-pillar assessment leaves relational true-normal-form qualification false. [FSP audit](../atlas/archive/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/docs/normal_form_audit.md)

## Terminal routes

| Local disposition | Canonical terminal |
| --- | --- |
| `ExactCancellation` | `Preserve` |
| `OpenSignObstruction` | `Escalate` |
| `InvalidInvolutionWitness` | `Refuse` |
| `DivergentSignDecay` | `Escalate` |

Certification grants no authority. [Archived source contract](https://github.com/dbccpage/omega_codex/blob/070233394d1dce4eef5a74dbad8700d36776b37c/atlas/archive/quantum_like_files/fsp/normal_forms/nf.physics.cdt_fermion_sign.yaml)
