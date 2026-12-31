# Research paper operations

This package brings Anomalon's paper-authoring workflow into Omega Codex. The [operations entry point](../../../anomalon/omega_engine/operations/operations/omega_codex_research_papers/README.md) runs the same CLI. Run these commands from the Codex repository root with Python 3.12.

```powershell
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_papers edition scaffold --dest "paper directory" --slug example --title "Example"
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_papers edition align --paper-path "paper directory"
$env:OMEGA_SYMBOL_GAME_HOST = 'C:\path\to\omega_symbol_game.exe'
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_papers preflight --paper-path "paper directory"
```

Scaffold creates a package in a new or empty directory. Use a lowercase slug with letters, digits, underscores, or hyphens. Align adds missing kit files and leaves existing files in place. The [paper template](kits/paper_template/README.md) and [obstruction paper kit](kits/obstruction_paper_kit/readme.md) contain the authoring assets.

Preflight calls a trusted prebuilt Anomalon `omega_symbol_game` executable using the native v1 paper-rules protocol. Supply an absolute path for the executable. The engine checks verifier presence, PDF consistency, the dual-witness requirement, Windows path length, and directory structure. A blocked check or an unavailable engine produces a blocked receipt and a nonzero exit. A pass records these local checks with `AuthorityEffect: None`.

## Rebuild and review

Install the Python [paper dependencies](requirements.txt) into the environment that runs the CLI. A full rebuild needs the paper's pinned Lake toolchain, `pandoc`, `xelatex`, and Poppler's `pdftotext` on PATH. Rebuild and verification execute the selected paper's scripts and notebooks, so use a trusted paper package.

```powershell
py -3.12 -m pip install -r omega_engine_applications/omega_codex_apps/codex_papers/requirements.txt
py -3.12 "paper directory/scripts/paper_spine.py" init
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_papers edition rebuild --paper-path "paper directory"
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_papers edition verify --paper-path "paper directory" --output "receipts/review.json"
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_papers edition republication-gate --paper-path "paper directory" --output "receipts/gate.json"
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_papers edition publish --paper-path "paper directory" --output "receipts/author-signoff.json"
```

Run spine `init` once for a new manuscript that uses the kit's canonical spine. The script also supplies `sync`, `check`, and `verify`. Rebuild regenerates figures, the Lean census, rendered files, manifests, and the release ZIP as applicable. The seven-stage review returns a local receipt and embeds the adversarial audit findings. The 52-point republication gate accepts an optional hash-bound `--evidence` bundle. `publish` runs rebuild and the gate to prepare a local author-signoff receipt. Write each receipt to a new path outside the paper package.

### Build a copy

`edition build-copy --paper-path "paper directory" --build-dir "new directory"` copies the package, rebuilds the copy, and prints a receipt with the SHA-256 of each root file it wrote, including files rebuilt to the same bytes. The source package is only read: an earlier release ZIP is left out of the copy, and links that lead out of the package are refused. This is the command behind `/woland paper`; see the [paper build reference](../../../.claude/skills/woland/references/paper_build.md) for its requirements and observed limits.

### Woland paper review

Use a configured Anomalon runtime checkout and its Python environment for Woland's paper review. The runtime owns its governance, provider configuration, and receipt stores.

```powershell
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_papers edition swarm-review --paper-path "paper directory" `
  --runtime-root "C:\path\to\anomalon-runtime" `
  --runtime-python "C:\path\to\anomalon-runtime\.venv\Scripts\python.exe" `
  --id example --output "receipts/woland.json"
```

Use `--ledger` to supply an explicit claim ledger. The command records the Woland deliberation result and exits successfully only for a consensus receipt backed by the native terminal result.

## Source and scope

[ANOMALON_IMPORT.tsv](ANOMALON_IMPORT.tsv) lists the destination, source revision, source path, Git mode, blob ID, and SHA-256 for each source file before Codex edits.

| Source | Anomalon commit | Destination |
| --- | --- | --- |
| `.agents` | `51f0d235a9a1eabeedc4f47f89e36cf5359de505` | `.agents` |
| `omega_engine_research_papers` | `51f0d235a9a1eabeedc4f47f89e36cf5359de505` | `omega_engine_applications/omega_codex_apps/codex_papers` |
| `omega_engine_atlas/_kits` | `2c018380dd75d6e904c8c0f2654b5039ff12cd11` | `omega_engine_applications/omega_codex_apps/codex_papers/kits` |
| `omega_engine_operations/domain/rop` | `51f0d235a9a1eabeedc4f47f89e36cf5359de505` | `omega_engine_applications/omega_codex_apps/codex_papers/infrastructure/rop` |

The [Anomalon license](LICENSE) and [notice](NOTICE) accompany the import. Paper packages retain their own license files. Codex reuses the imported edition and review stages. The upstream registry self-check uses Anomalon's immune-system registry.

- The imported agent library includes upstream hook definitions. The Codex paper workflow uses the two updated paper skills without installing the upstream hooks.

Run the focused checks with `py -3.12 -m unittest omega_engine_applications.omega_codex_apps.codex_papers.tests.test_codex_authoring omega_engine_applications.omega_codex_apps.codex_papers.tests.test_codex_lifecycle`. Set `OMEGA_SYMBOL_GAME_HOST` to include the real-engine tests. See the [import verification](docs/codex_migration_verification.md) and [lifecycle verification](docs/codex_lifecycle_verification.md).
