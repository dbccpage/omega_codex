# Kähler–Dirac projection and doubling (FSP)

Test a finite Kähler–Dirac complex, its orientifold and its spinor projector against the declared nilpotence, trace and commutator conditions.

[Contract](nf.physics.cdt_kd_doubling_fsp.yaml) · [Route diagram](nf.physics.cdt_kd_doubling_fsp.svg) · [Earlier catalog edition](nf.physics.cdt_kd_doubling.md)

## Scope and evidence

The image of the supplied projector retains its selected spinor components. Components in the kernel cannot be recovered from that image. Nilpotence, rank, idempotence and commutation with the Dirac operator each require a check on the supplied matrices.

Evaluate the matrix residuals and trace at the stated tolerances. Flat and curved complexes have distinct commutator routes.

This operational contract has **active** status. The source contract lists verification as **executable**. The four-pillar assessment leaves relational true-normal-form qualification false. [FSP audit](../atlas/archive/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/docs/normal_form_audit.md)

## Terminal routes

| Local disposition | Canonical terminal |
| --- | --- |
| `MinimalSpinorRecovered` | `Escalate` |
| `KahlerDiracIndexObstruction` | `Escalate` |
| `BoundaryNilpotenceBreach` | `Escalate` |
| `NonIdempotentProjection` | `Escalate` |

Certification grants no authority. [Archived source contract](https://github.com/dbccpage/omega_codex/blob/070233394d1dce4eef5a74dbad8700d36776b37c/atlas/archive/quantum_like_files/fsp/normal_forms/nf.physics.cdt_kd_doubling.yaml)
