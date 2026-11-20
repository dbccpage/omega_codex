# CODA Specification: Canonical Paper Header

**Canonical Locus:** `coda_atlas/_kits/paper_frontmatter_specification.md`  
**AuthorityEffect:** None  
**Scope:** Every monograph manuscript (`paper.md`, `<slug>.md`, or `<slug>_monograph.md`).

---

## 1. Four centered lines

The top of a monograph file is four lines, and only four lines. Each line is centered.

1. **Title.** The manuscript title, as a Markdown heading: `# Title`.
2. **Author.** The author name, with no label. The canonical author is `Jeremy H. Carroll`.
3. **Date.** The publication date, `YYYY-MM-DD`, with no label.
4. **Version.** The semantic version, written `Version X.Y.Z`.

No status, license, authority line, affiliation, note, or horizontal rule is part of this header. Rights grants stay in `LICENSE` and `README.md`.

The checker is `coda_atlas/_kits/paper_header_schema.py`.

```bash
python -m omega_engine_atlas.coda_atlas._kits.paper_header_schema check <path_to_paper_markdown>
```

## 2. Subtitle

When a manuscript has a subtitle, add one line, and only one line, directly between Title and Author. That line is centered and contains the subtitle text. A manuscript without a subtitle does not get an empty subtitle line.

## 3. The next section is Abstract

The section after Version is Abstract, written `## Abstract`. Nothing else — no architecture table, refusal box, or second header — stands between Version and Abstract.

```markdown
<div align="center"># [Full Monograph Title]</div>
<div align="center">[Subtitle, only when the manuscript has one]</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">YYYY-MM-DD</div>
<div align="center">Version 1.0.0</div>

## Abstract

[Abstract text.]
```

Omit the subtitle line when there is no subtitle. That file then opens with exactly four centered lines.

## 4. LaTeX title block

The rendered title block is the same rows inside `\begin{center} ... \end{center}`, in the same order. Pandoc `\maketitle` is prohibited. The next section is Abstract.

```latex
\begin{center}
{\LARGE\bfseries [Full Monograph Title] \par}
{\large [Subtitle, only when the manuscript has one] \par}
Jeremy H. Carroll\par
YYYY-MM-DD\par
Version 1.0.0\par
\end{center}
```
