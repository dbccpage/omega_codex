# CODA Specification: Single-Version Unicode Word-Document Standard for descriptions.md

**Canonical Locus:** `coda_atlas/_kits/descriptions_specification.md`  
**Scope:** All `docs/descriptions.md` companion files across the CODA repository.  
**Supersedes:** Any dual-target (ZENODO-HTML vs ZENODO-TEXT) or raw HTML/TeX split.

---

## 1. Executive Standard: The "One and Only One" Rule

Every research preprint and package in CODA must contain **one and only one version** of `docs/descriptions.md`.

### Core Axioms of descriptions.md

1. **One Single Source of Truth:** Never provide multiple diverging targets (such as `Target 1: ZENODO-HTML` alongside `Target 2: ZENODO-TEXT` or MathOverflow code blocks). The file must present one single, cohesive, authoritative text.
2. **Zero HTML:** Do NOT include any HTML tags (`<p>`, `<strong>`, `<em>`, `<ul>`, `<ol>`, `<li>`, `<code>`, `<pre>`, `<blockquote>`, `<div>`, `<span>`, `<a>`, etc.).
3. **Zero LaTeX / TeX Math:** Do NOT include raw TeX math environments or symbols (`$...$`, `$$...$$`, `\(...\)`, `\[...\]`, `\varepsilon`, `\to`, `\mathbb{R}`, `\frac{...}{...}`).
4. **Clean Unicode & Typographic Text:** Use standard, universally readable Unicode mathematical glyphs, Greek letters, arrows, and relational symbols directly (e.g., `ε`, `→`, `·`, `im(p)`, `dist(a, b) = 0 ⇒ a = b`, `≥`, `≤`, `−`, `⊗`, `ℓ¹`).
5. **Executive Word-Document Formatting:** Structure the text cleanly as if authoring an executive summary or Word document:
   - Clear Markdown structural headings (`# Document Title`, `## Section Title`).
   - Clean paragraph blocks separated by single blank lines.
   - Clean bulleted lists (`- Item text`) with bold lead-ins for readability.
   - Plain text code and command reproduction blocks.

---

## 2. Canonical Structure of descriptions.md

Every `docs/descriptions.md` must follow this exact section structure:

```markdown
# [Paper Canonical Title] ([Paper Abbreviation / Code])

Subtitle: [Descriptive Subtitle]

## Abstract
[Single or multi-paragraph executive summary in plain Unicode text. Explains the central mathematical setting, primary factorization/descent result, key bounds, and failure modes.]

## Why This Matters
[Concise summary of theoretical and practical significance: why a researcher, mathematician, or verifier cares about this exact result.]

## Core Theorems
- Theorem [CODE]-T1 ([Theorem Name]): [Plain Unicode statement and meaning.]
- Theorem [CODE]-T2 ([Theorem Name]): [Plain Unicode statement and meaning.]
- Theorem [CODE]-T3 ([Theorem Name]): [Plain Unicode statement and meaning.]

## Formal Verification and Computational Artifacts
- Lean 4 Mechanization: [Module counts, Lake compilation status, axiom whitelist audit: propext, Quot.sound, Classical.choice.]
- Python Reference Engine: [Unit and property test counts, exact rational solver guarantees, test directory.]
- Jupyter Review Notebooks: [Descriptions of headless-executable, interactive verification notebooks.]
- Standalone Solvers & Bundled Dependencies: [Self-containment and lack of ambient dependencies.]

## Scope Boundaries and Non-Claims
- [Explicit boundary disclaimers: what the paper does not prove, non-claims, continuum/separation assumptions.]
- [Explicit statement that authority certificates are not minted automatically.]

## Reproduction
[Plain shell instructions for environment setup, test execution, linter checks, and Lean build.]

## Related Identifiers & Citations
- Source Derivation: [Tag / commit reference]
- Companion Papers: [DOIs and citations]
```

---

## 3. Unicode Typographic Replacement Table

When converting mathematical prose into `descriptions.md`, use the following standard Unicode glyphs:

| LaTeX Mathematical Concept | Forbidden in descriptions.md | Canonical Unicode Replacement |
|---|---|---|
| Epsilon (error bound) | `\varepsilon`, `\epsilon`, `$\varepsilon$` | `ε` |
| Right arrow (maps, limits) | `\to`, `\rightarrow`, `$\to$` | `→` |
| Centered dot (multiplication) | `\cdot`, `$\cdot$` | `·` |
| Minus sign | `-` (hyphen as minus), `$-$` | `−` (true Unicode minus U+2212) |
| Greater / Less than or equal | `\ge`, `\le`, `$\ge$` | `≥`, `≤` |
| Implication arrow | `\Rightarrow`, `$\Rightarrow$` | `⇒` |
| Tensor product | `\otimes`, `$\otimes$` | `⊗` |
| Real numbers, Integers | `\mathbb{R}`, `\mathbb{Z}` | `ℝ`, `ℤ` |
| Norms | `\|\cdot\|`, `\ell^1` | `‖·‖`, `ℓ¹`, `ℓ²`, `ℓ∞` |
| Function composition | `\circ` | `∘` |
| Image / Fibre notation | `\operatorname{im}(p)` | `im(p)`, `fib(p)` |
| Quotients | `X / \sim` | `X / ~` or `X / R` |

---

## 4. Compliance and Audit Standard

Any `docs/descriptions.md` file that contains `<p>`, `<ul>`, `<code>`, `<pre>`, raw TeX math dollar fences (`$...$`), or multiple labeled targets (`ZENODO-HTML`, `ZENODO-TEXT`) will be flagged as **NON-COMPLIANT** under CODA documentation preflight.
