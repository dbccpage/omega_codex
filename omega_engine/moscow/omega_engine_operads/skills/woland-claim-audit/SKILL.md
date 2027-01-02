---
name: woland-claim-audit
description: "Audit a typed claim against declared evidence scope with a replayed Woland falsifier before reporting it."
metadata:
  omega-arity: "2"
  omega-contract: "omega_engine_operads/catalog/contracts/v1/woland_claim_audit.json"
  omega-contracts-digest: "sha256:14a594f4cd26b999efdef814e2b217f110d373612f5efb40a3d3bd8bf1534ecd"
  omega-generated: "oewas.typed-capability.v1"
  omega-kind: "skill"
  omega-residual: "unknown"
  omega-source-colours: "[\"Audit\", \"Contract\"]"
  omega-target-colour: "Receipt"
---

# woland-claim-audit

Generated from the OEOP typed catalog. Edit the canonical contract and instruction resource.

Review one typed claim subject with the scope falsifier before reporting its audit.
Read claim_scope and evidence_scope from the supplied subject, without inferring
additional evidence from prose or a catalog entry. Report the exact subject ID,
contract binding, fixture evaluation and observed hits in the audit receipt.
A clean scope comparison says only that the declared claim scope is contained in
the declared evidence scope. It does not establish that either declaration is true.
Keep production guard activation at HOLD. Independently signed instruction
consumption remains separate from detector admission and execution permission.

Ordered signature: `(findings: Audit, subject: Contract) -> receipt: Receipt`.

## Evidence and execution boundary

Contracts: `sha256:14a594f4cd26b999efdef814e2b217f110d373612f5efb40a3d3bd8bf1534ecd`

Spec: `sha256:d4fcfbe9150cf7c7d7283f0ccd347bde85846624abd2111357df4305e56a1a64`

Fixtures: `sha256:e8e0394005f3ba7f15adacd0e7c5722c54d0a5e45f052d92cb390bb9a526b938`

Evaluation: `sha256:4a4c03751dae78057582000b31f401856e6f68bf10c1406b77559475aa1734c1`

Implementation: `sha256:7170d64e4675814d7a50bcf118da1368e2ed342c689a67bb16a504c18ac104d4`

Source admission: `Unadmitted`. AuthorityEffect: None.
The finite detector reports findings. It does not activate a production guard.

From the repository root, run the offline audit with:

```text
python -m omega_engine_operads.infrastructure.typed_contract_compiler --repo-root . --audit-subject <subject.json>
```
