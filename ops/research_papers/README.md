# Research paper operations

This package brings Anomalonâ€™s paper-authoring workflow into Omega Codex. Run these commands from the Codex repository root with Python 3.12.

```powershell
py -3.12 -m ops.research_papers edition scaffold --dest "paper directory" --slug example --title "Example"
py -3.12 -m ops.research_papers edition align --paper-path "paper directory"
$env:OMEGA_SYMBOL_GAME_HOST = 'C:\path\to\omega_symbol_game.exe'
py -3.12 -m ops.research_papers preflight --paper-path "paper directory"
```

Scaffold creates a package in a new or empty directory. Use a lowercase slug with letters, digits, underscores, or hyphens. Align adds missing kit files and leaves existing files in place. The [paper template](kits/paper_template/README.md) and [obstruction paper kit](kits/obstruction_paper_kit/readme.md) contain the authoring assets.

Preflight calls a trusted prebuilt Anomalon `omega_symbol_game` executable using the native v1 paper-rules protocol. Supply an absolute path for the executable. The engine checks verifier presence, PDF consistency, the dual-witness requirement, Windows path length, and directory structure. A blocked check or an unavailable engine produces a blocked receipt and a nonzero exit. A pass records these local checks with `AuthorityEffect: None`.

## Source and scope

[ANOMALON_IMPORT.tsv](ANOMALON_IMPORT.tsv) lists the destination, source revision, source path, Git mode, blob ID, and SHA-256 for each source file before Codex edits.

| Source | Anomalon commit | Destination |
| --- | --- | --- |
| `.agents` | `51f0d235a9a1eabeedc4f47f89e36cf5359de505` | `.agents` |
| `omega_engine_research_papers` | `51f0d235a9a1eabeedc4f47f89e36cf5359de505` | `ops/research_papers` |
| `omega_engine_atlas/_kits` | `2c018380dd75d6e904c8c0f2654b5039ff12cd11` | `ops/research_papers/kits` |
| `omega_engine_operations/domain/rop` | `51f0d235a9a1eabeedc4f47f89e36cf5359de505` | `ops/research_papers/infrastructure/rop` |

The [Anomalon license](LICENSE) and [notice](NOTICE) accompany the import. Paper packages retain their own license files. The Codex CLI loads the authoring and preflight use cases. The other Anomalon sources and tests remain available as upstream reference.

- Full rebuild and release ZIP validation need the paperâ€™s pinned Lean toolchain, rendering tools, and the original rebuild workflow.
- Review, republication, and swarm commands depend on the Anomalon Woland, governance, Operads, and PFP runtime modules. The preflight registry self-check uses Anomalonâ€™s immune-system registry.
- The imported agent library includes upstream hook definitions. The Codex paper workflow uses the two updated paper skills without installing the upstream hooks.

Run the focused checks with `py -3.12 -m unittest ops.research_papers.tests.test_codex_authoring`. Set `OMEGA_SYMBOL_GAME_HOST` to include native preflight. See the [migration verification](docs/codex_migration_verification.md) for the recorded results.
