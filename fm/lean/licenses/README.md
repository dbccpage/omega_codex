# Third-party licenses and attributions for FM Lean

Use this directory to find the terms and credits for a particular Lean file or dependency patch. The original notices remain in the sources. A single source can credit several projects or credit someone for one proof.

| Record | What it identifies |
| --- | --- |
| [OpenAI](oai/README.md) | The pinned OpenAI math package, its Apache license, and the provenance map for the flat checkpoint. |
| [Google DeepMind](google/README.md) | The Formal Conjectures authors, their license and contributor list, and the separate AlphaProof collaboration credit. |
| [Anthropic](anthropic/README.md) | The ThreeSumApsp notice and the pinned complexitylib dependency that names the adapted modules. |
| [Local source notices](source_notices.tsv) | Provider folder, path relative to `fm/lean`, source line, exact excerpt and named credits. Look up a file, person or project here. |
| [Upstream license and notice texts](upstream_notices.tsv) | The upstream source, Git blob ID and local copy of each retained license, author list or notice. Identical texts share one file. |
| [Upstream patch headers](patch_headers.tsv) | File-specific terms found while reviewing projects without a repository-wide license file at the pinned revision. |

## Finding a credit

From the repository root, search for a name or filename and verify the records offline.

```sh
rg -i 'Paul Lezeau|CrossingIntegral|Isofibrations' fm/lean/licenses/source_notices.tsv
python fm/audit_lean_licenses.py
```

The audit checks local attribution lines and retained legal texts. The first review searched the tracked Lean sources and patches under `fm/lean` for copyright, author, license, adaptation and proof-assistance notices. It also followed the [27 dependency patches](../math/patches/) to the revisions in the [Lake manifest](../math/lake-manifest.json). Files with no identifying notice can still have a third-party origin. The [Genesis intake record](../math/README.md) explains which revisions were missing when the sources arrived.

## Adding a discovery

Keep the existing copyright, author, modification and license notices in the source. Record the local path and the credited passage in `source_notices.tsv`. Use a provider or project folder for the original terms, with the upstream revision and the portion of the file they cover. If a retained license is byte-identical to one already stored, add the upstream record and point it at the existing copy. Use the upstream’s exact file when its text or copyright notice differs. The Google and Lean FRO directories illustrate this distinction.

When the source names a contributor but the original project is uncertain, record the name and the evidence available. The [named contributor register](named-contributors/README.md) shows this case. License scope still needs review for parts of the [Lemmata](lemmata/README.md), [Gromov](gromov/README.md), [StrongPNT](strong-pnt/README.md) and [lana-agents](lana-agents/README.md) patches. Two local sources identify CC BY 4.0 material from one particular Lemmata entry. Its credit and license apply to that material. [Scoped Lemmata credit](lemmata/README.md)
