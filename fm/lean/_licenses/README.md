# Third-party licenses and attributions for FM Lean

Use this directory to find the terms and credits for a particular Lean file or dependency patch. The original notices remain in the sources. A single source can credit several projects or credit someone for one proof.

| Record | What it identifies |
| --- | --- |
| [OpenAI](oai/README.md) | The pinned OpenAI math package, its Apache license, and the provenance map for the flat checkpoint. |
| [Google DeepMind](google/README.md) | The Formal Conjectures authors, their license and contributor list, and the separate AlphaProof collaboration credit. |
| [Anthropic](anthropic/README.md) | The ThreeSumApsp notice and the pinned complexitylib dependency that names the adapted modules. |
| [Invariant Systems](invariant-systems/README.md) | Noah Erlwein’s dimension-six rook and cyclic-line proofs adapted in the Weyl–Heisenberg module. |
| [Local source notices](source_notices.tsv) | Provider folder, path relative to `fm/lean`, source line numbers, exact excerpts and recorded credits. Look up a file, person or project here. |
| [Upstream license and notice texts](upstream_notices.tsv) | The upstream source, Git blob ID and local copy of each retained license, author list or notice. Identical texts share one file. |
| [Upstream patch headers](patch_headers.tsv) | Pinned upstream files, line links, Git blob IDs and the scope of each recorded credit. |

## Finding a credit

From the repository root, search for a name or filename and verify the records offline.

```sh
rg -i 'Paul Lezeau|CrossingIntegral|Isofibrations' fm/lean/licenses/source_notices.tsv
python fm/code/audit_lean_licenses.py
```

For each local credit the audit checks every listed line in the source, including author lists that follow a copyright line. Multiple numbers in `notice_line` correspond in order to the excerpts joined by ` | `. A provider folder groups a recorded attribution. A source can credit an author, a proof contribution or an adaptation without identifying the owner of the entire file.

For the register introduced at `dd26a6ffd783d9a2edf093575314c440c8d3ef66`, the 30 retained notice records were compared byte for byte with 29 GitHub files at their pinned commits and the Creative Commons legal code at its published URL. The retained Creative Commons text also matches the [file at its verified source revision](https://github.com/creativecommons/cc-legal-tools-data/blob/826555da0ca72638982991429a9c2a48de3ddb65/docs/licenses/by/4.0/legalcode.txt). Those records share 11 retained texts. The 132 patch-header records were checked against the linked passages of the six upstream repositories at the indicated revisions. Each row gives the upstream file's Git blob ID. The offline audit recomputes the blob IDs of the retained texts and checks the local excerpts. For upstream patch files it checks the register as reviewed. To repeat the upstream comparison, fetch the file at the linked revision, check its Git blob ID and read the cited lines.

The audit pins the three TSV files to preserve the reviewed associations among providers, paths, passages, credits and scope. Registers use SHA-256 with LF line endings. To revise a row, compare the affected passage or notice with its source, inspect the register diff and update its fingerprint in [the checker](../../code/audit_lean_licenses.py) in the same change.

The first review searched the tracked Lean sources and patches under `fm/lean` for copyright, author, license, adaptation and proof-assistance notices. It also followed the [27 dependency patches](../Math/Patches/) to the revisions in the [Lake manifest](../Math/lake-manifest.json). Files with no identifying notice can still have a third-party origin. The [Genesis intake record](../Math/README.md) explains which revisions were missing when the sources arrived.

## Adding a discovery

Keep the existing copyright, author, modification and license notices in the source. Record the local path and the credited passage in `source_notices.tsv`. Use a provider or project folder for the original terms, with the upstream revision and the portion of the file they cover. If a retained license is byte-identical to one already stored, add the upstream record and point it at the existing copy. Use the upstream’s exact file when its text or copyright notice differs. The Google and Lean FRO directories illustrate this distinction.

When the source names a contributor but the original project is uncertain, record the name and the evidence available. The [named contributor register](named-contributors/README.md) shows this case. License scope still needs review for parts of the [Lemmata](lemmata/README.md), [Gromov](gromov/README.md), [StrongPNT](strong-pnt/README.md) and [lana-agents](lana-agents/README.md) patches. Two local sources identify CC BY 4.0 material from one particular Lemmata entry. Its credit and license apply to that material. [Scoped Lemmata credit](lemmata/README.md)
