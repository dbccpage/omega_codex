# Woland pilot corpus relocated to PFP

The directory `omega_engine_woland/tests/pilots/` has been moved to the local
`dbccpage/proposal_fidelity_protocol_pfp` checkout at
`pilots/anomalon_woland/`. The source directory is intentionally absent here.

Source baseline: `16f3247e4415f8301d722f41ef1443d5504ad084`.
The filesystem move preserved 25,330 files (223,481,649 bytes): 9,962 tracked
files and 15,368 ignored local files. Every file's SHA-256 and directory layout
were verified after the move. The destination retains its custody manifest at
`dag/migrations/anomalon_pilots_move.json`.

This removal is a draft migration checkpoint. It is not an assertion that the
old pilot consumers still run: a bounded import scan found 138 references in
53 remaining Python files. Pilot-backed challenge execution, numbered prompts,
registries, test fixtures and packaging/replay paths need explicit retirement
or adaptation before this removal is ready to merge. No compatibility copy or
shim remains at the old pilot path.

The destination corpus is awaiting review for reusable workflows. Stubs,
repetitions, trivial examples and overly domain-specific pilots will be assessed
there. This commit does not perform that triage, rewrite historical evidence,
execute models, or claim an improvement in accuracy, cost, tokens or time.

Destination repository: https://github.com/dbccpage/proposal_fidelity_protocol_pfp
The import is currently preserved in the destination working checkout; it has
not been published to that repository's main branch by this removal commit.

## Local lint custody after relocation

The challenge-harness evaluator no longer registers the relocated pilot snapshots
or manifest trees as local historical exemptions. The former 20 config pins and
five manifest descriptors are preserved, inactive, in
[the archived registrations](../../omega_engine_operations/receipts/relocated_pilot_lint_registrations_20261110.json).
That inventory records the old registrations; it does not verify the destination
corpus or claim replay or publication.

The evaluator does not search another checkout or silently skip missing registered
artifacts. Any new local registration still requires complete inventory and byte
verification. Restoring files at the old pilot paths grants no historical exemption.
