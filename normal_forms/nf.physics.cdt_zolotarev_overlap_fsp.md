# Zolotarev overlap diagnostics (FSP)

Check a finite rational overlap approximation using its solver residuals, spectral gap and measured work.

[Contract](nf.physics.cdt_zolotarev_overlap_fsp.yaml) · [Route diagram](nf.physics.cdt_zolotarev_overlap_fsp.svg) · [Earlier catalog edition](nf.physics.cdt_zolotarev_overlap.md)

## Scope and evidence

The supplied coefficients and shifted solves produce an approximate operator on the declared matrix. The residual bounds the tested defect. Convergence, gap, deflation and work estimates use the same matrix and solver record. A residual alone gives no asymptotic complexity estimate.

Check shifted residuals and the Ginsparg–Wilson tolerance. A subcubic work claim also needs iteration and sparsity bounds as dimension grows.

This operational contract has **active** status. The source contract lists verification as **executable**. The four-pillar assessment leaves relational true-normal-form qualification false. [FSP audit](../atlas/archive/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/docs/normal_form_audit.md)

## Terminal routes

| Local disposition | Canonical terminal |
| --- | --- |
| `SubcubicZolotarevCertified` | `Escalate` |
| `ZolotarevSpectralStiffeningObstruction` | `Escalate` |
| `ZolotarevToleranceBreach` | `Escalate` |
| `LanczosDivergenceDefect` | `Escalate` |

Certification grants no authority. [Archived source contract](https://github.com/dbccpage/omega_codex/blob/070233394d1dce4eef5a74dbad8700d36776b37c/atlas/archive/quantum_like_files/fsp/normal_forms/nf.physics.cdt_zolotarev_overlap.yaml)
