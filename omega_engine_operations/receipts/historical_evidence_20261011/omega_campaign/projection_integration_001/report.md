# Post-integration projection checkpoint

AuthorityEffect: None.

Windows-only offline source: `70fefe118ee1bd10585cac9cb3086cd029acf23d`; tree `827603b5f4299d5955a89503ed276eed9ac43406`.

This source integrates merged PRs 256 and 257. The new PR targets main.
The prior projection_registry_001 capsule is historical and remains unchanged.

## Executed checks

Python: 163 collected, 163 executed, 163 passed.
Failures 0; errors 0; skips 0; xfails 0.
One sequential batch, three explicit files, eight workers, importlib and external basetemp.

| Native target | Executed | Passed |
| --- | ---: | ---: |
| projections | 11 | 11 |
| corpus | 1 | 1 |
| images | 4 | 4 |
| math-drift | 5 | 5 |
| binding-drift | 7 | 7 |
| packet-drift | 6 | 6 |

All-target omega_contracts Clippy passed with warnings denied.
The math, binding and packet targets include finding-baseline drift checks;
their passing results do not discharge the recorded findings or establish
operational contract completeness. These are not campaign completion gates.

## Still-open obligations

Projection review accounts for 57 reviewed and 258 unreconciled definitions.
Strict completion still exits 2. The complete-input native audit exits 1
with STATIC_INCOMPLETE and 1,405 unbound Rust sources. M1-M5 remain open.
No mutations were rerun for this integration checkpoint. Earlier mutation
receipts remain bound to their own source, with no blanket final-state credit.

The clean-checkout runner, raw outputs, tool/lock/binary identities and
input digests are retained here. The large native stdin remains external
and is reconstructible from this source's Git objects. index.json covers
every retained artifact but itself. Linux and live providers are unverified.
