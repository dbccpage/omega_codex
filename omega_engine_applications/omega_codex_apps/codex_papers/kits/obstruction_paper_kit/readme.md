Obstruction-Calculus Paper Kit
==============================

A strict, reusable LaTeX house style + a flawless Markdown -> PDF pipeline.
Author your papers in Markdown; every paper compiles through ONE shared
preamble and comes out in the same style.

Why this setup
--------------

* **Source stays Markdown.** No rewriting papers into raw LaTeX.
* **Engine is pdfLaTeX**, not LuaLaTeX/XeLaTeX. pdfLaTeX has no OpenType font
  cache to corrupt, exists on every TeX install, and -- via the Unicode map in
  the preamble -- renders literal glyphs (ℓ¹, Φ₁, κ¹, Q¹, ⊗, →) right next to
  `$...$` math. This is the single biggest reliability decision.

* **One file = the style.** Edit `obstruction_preamble.tex` once; every paper
  changes together. Never style a paper individually again.

Requirements
------------

* **pandoc** >= 3.0 — <https://pandoc.org/installing.html>
* **A TeX distribution with `pdflatex`:**
  * Linux:   `sudo apt install texlive texlive-latex-extra`
  * macOS:   MacTeX (or BasicTeX + the packages below)
  * Windows: MiKTeX (auto-installs missing packages on first build), or TeX Live
* LaTeX packages used (all standard): `amsmath amssymb amsthm newunicodechar
  geometry microtype xcolor titlesec mdframed tcolorbox booktabs titling
  hyperref lmodern`. MiKTeX installs these on demand; on TeX Live run
  `tlmgr install <pkg>` if any is reported missing.

Files
-----

| File | Purpose |
|---|---|
| `obstruction_preamble.tex` | The house style. The standard. |
| `breakcode.lua` | pandoc filter: wraps long inline-code identifiers and slash-lists so narrow table cells never overflow (no page overruns). |
| `build_all.ps1` | **The build.** Builds every paper listed in its `$files` array (`.md` -> `.tex` -> `.pdf`, written next to each source). Register new papers here. |
| `makefile` | `make` builds every `*.md` **in this folder** -> `*.pdf`. Papers no longer live here, so `make all` is normally a no-op; use `make one paper=<path-without-.md>`. |
| `build.sh` | Build one file without make, from anywhere: `./build.sh "../<paper-dir>/paper.md"`. |
| `preprocess_md.py` | Optional Markdown linter (trims trailing whitespace, collapses blank-line runs). Not wired into the build. |
| `readme.md` | This file. |

Quick start
-----------

**This kit is tooling only — do not author papers inside it.** Each paper lives in its own
`research/published/<paper-dir>/` folder; the kit reaches out to build them there.

> Paper 000 v2.5 once sat in this folder and was built by the `makefile` wildcard *merely by
> being here*. That made a second maintained copy of a paper that also lived in
> `published/002_finite_obstruction_calculus/000_Primitive Axiomatics.../`; the two drifted apart, and the divergence shipped a
> real defect (a section renamed in one copy and left self-contradictory in the other). v2.5 is
> now retired to that paper's `.archive/`. Do not recreate this — keep sources in one place.

1. Author the paper at `../<paper-dir>/<name>.md`, then register it in the `$files` array of
   `build_all.ps1`.

2. Build all: `pwsh ./build_all.ps1`
   Build one: `./build.sh "../002_finite_obstruction_calculus/000_primitive_axiomatics/000_primitive_axiomatics_v2_6.md"`

3. `.tex` and `.pdf` appear beside the source. They are **build artifacts — do not commit them**;
   the papers this kit builds (000, 001) track only their `.md`. Nothing gitignores them, so they
   will show up as untracked in `git status` — leave them there.

Per-paper header (one small edit each)
--------------------------------------

Give every paper this YAML header at the very top. Replace the old `# Title`
line and the `**Author:** / **Date:** / **Version:**` lines with it; KEEP the
Main-claim / Non-claim / Status lines in the body.

```yaml
---
title: "Projection Obstruction for Factorized States"
subtitle: "Nonlinear Dynamics, Conditional ℓ¹ Diagnostics, and Finite-Time Defect Bounds"
author: "Jeremy H. Carroll"
date: "June 2026"
---
```

That is the entire change needed to bring an existing paper into the style.

What flows through automatically
--------------------------------

* Inline/display math `$...$`, `$$...$$`.
* Literal Unicode math glyphs in text (mapped to math in the preamble).
* Blockquoted theorems (`> **Theorem 3.1 ...**`) -> uniform left-ruled callouts.
* Pipe tables -> booktabs tables. Fenced code -> highlighted listings.
* Long inline-code identifiers (`Pkg.Module.long_snake_case`) and slash-joined
  lists wrap inside narrow table cells (via `breakcode.lua`), so dense ledger
  tables never run off the page.

* `[PROVEN, CONDITIONAL]` etc. tags render as bold (consistent across papers).
* Links are colored via build flags, not hard-coded in the style.
* To use the "What this does not claim" box, wrap that paragraph in a raw-LaTeX
  fence in the Markdown: a fenced block of type `{=latex}` containing
  `\begin{nonclaim} ... \end{nonclaim}`.

Customizing (all in `obstruction_preamble.tex`)
-----------------------------------------------

* **Font:** default is Latin Modern (`lmodern`) when present, else Computer
  Modern. For another, stay on pdfLaTeX with a T1 package, e.g.
  `\usepackage{newpxtext,newpxmath}` (Palatino-like).

* **Margins / size:** the `\geometry{...}` line; size via `-V fontsize=11pt`.
* **Colors:** the `\definecolor{ob...}` block (links + claim-tag palette).
* **Headings:** the `titlesec` block.

Troubleshooting
---------------

* **`Unicode character X (U+...) not set up for use with LaTeX`** — a glyph not
  yet in the map. Add one line to the `newunicodechar` block:
  `\newunicodechar{X}{\um{\command}}` (or `{\textsuperscript{...}}`). One fix,
  one place, all papers.

* **Section numbers doubled** — do not pass `--number-sections`; papers number
  their own headings and the makefile already omits it.

* **Missing package** — TeX Live: `tlmgr install <pkg>`; MiKTeX installs on demand.
* **Math looks plain** — that is Computer Modern; install `lmodern`
  (`tlmgr install lmodern`) for sharper Latin Modern.
