# Wheeler–DeWitt kernel diagnostics (FSP)

Check the normalization and Hamiltonian residual of a finite joint clock–system state, then inspect its clock-conditioned evolution.

[Contract](nf.physics.wdwnf_fsp.yaml) · [Route diagram](nf.physics.wdwnf_fsp.svg) · [Earlier catalog edition](nf.physics.wdwnf.md)

## Scope and evidence

Conditioning the supplied joint state gives a system state at a clock reading with nonzero weight. A single slice does not reconstruct the joint state. The basis, Hamiltonian, amplitudes and clock choice must be shared when comparing constraint and evolution tests.

Inspect the amplitudes, state norm and Hamiltonian residual at the declared tolerance. This is an instance check on the submitted state.

This operational contract has **active** status. The source contract lists verification as **executable**. The four-pillar assessment leaves relational true-normal-form qualification false. [FSP audit](../atlas/archive/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/docs/normal_form_audit.md)

## Terminal routes

| Local disposition | Canonical terminal |
| --- | --- |
| `CertifiedTimelessKernel` | `Escalate` |
| `ConstraintBreach` | `Escalate` |
| `NonNormalizedState` | `Escalate` |

Certification grants no authority. [Archived source contract](https://github.com/dbccpage/omega_codex/blob/070233394d1dce4eef5a74dbad8700d36776b37c/atlas/archive/quantum_like_files/fsp/normal_forms/nf.physics.wdwnf.yaml)
