# Vocabulary divergence: anomalonpy ↔ CODA Atlas

**AuthorityEffect:** None. Agreement of vocabulary is not agreement of fact.
**Measured:** 2026-08-25, against `coda_atlas/terminology.md` on
`feat-atlas-add-fda-certificate-packet-contract` (CODA PR #97).

Two repositories have been defining the estate's terms independently and nothing
has ever compared them. They have diverged. This records what the checker found
so the divergences are resolved deliberately rather than discovered later in a
review.

Reproduce with:

```text
python -m omega_engine_governance._types.vocabulary check <path>/coda_atlas/terminology.md
python -m omega_engine_governance._types.vocabulary export > canonical.json
```

The export carries a `canonical_digest`. Pin it when you align, so "we agree"
carries a version rather than a memory.

---

## 1. Resolved: the Ξ collision

**Ruling (2026-08-25): anomalonpy renames. CODA keeps Ξ.**

The collision was real -- Ξ denoted a curvature functional here and a Dual
Witness Functional (an element of the subdifferential with bounded
infinity-norm) in the Atlas. The initial recommendation in this document was
that CODA should rename, on the grounds that anomalonpy held the binding
contracts. That was wrong, and the evidence is:

- **Ξ is not a conventional curvature symbol.** Its established uses are the
  Riemann Ξ function and the Ξ baryon. Curvature is conventionally κ, K, R/Ric,
  or Ω.
- **κ already carries curvature in this repository**, correctly: the F2
  classifier computes `κ = D₁a` as the local curvature syndrome.
- **Γ₂ is already the curvature functional.** Calling Ξ curvature as well was
  internally redundant.

So Ξ has been renamed here to the **Xi Tie-Break Invariant** -- named for its
role, which is what `xi_tiebreak.contract.yaml` and the OEOS layer specification
always said it did. The mathematics is unchanged: it still measures deviation
from topological flatness and evaluates to zero on exact coboundaries. Only the
name changed, and `contract_id: urn:omega:crate:xi:v2.0.0` is untouched.

**Nothing is required of CODA.** Ξ as a dual witness is free. Worth noting that
`y` (LP duality) and `W` or `g` (subgradient) are the stronger conventional
choices if the Atlas ever wants one.

## 2. Review: same term, different content

### Primitive Difference

**Ruling (2026-08-25): the Genesis definition is canonical.**

- **Symbol.** CODA writes $\Delta_0$; anomalonpy writes $\delta_0$. Conventionally
  distinct glyphs. Not blocking, but they should match.
- **Definition.** CODA: *"the elementary, discrete step of distinguished
  non-identity across finite states."* anomalonpy, following the Lean-backed
  result in 19L57G1 `paper/primitive_difference.md` S7: *a witnessed irreflexive
  relation*.

  The difference is load-bearing. `bool_irrefl_witness_classification` and the
  accompanying counterexample `selfdiff_consistent` establish that **bare
  assertion of non-identity is not defensible as difference** -- it is consistent
  with the two points being one point. "Distinguished non-identity" without a
  witness is exactly the case that result excludes. The CODA phrasing describes
  the refuted candidate rather than the surviving one.

### Carrier

- CODA: *"the finite underlying set ... that supports a cochain or operator system."*
- anomalonpy: what differences **force into being**.

  Ordering is reversed. `no_witness_on_subsingleton` shows the witness forces the
  two-element carrier; the carrier is not prior scaffolding the relation lives on.

### Presentation

- CODA: *"declared data or a declared relation on a carrier."*
- anomalonpy: data on a carrier **together with the transformations under which
  that data counts as the same** -- carrier plus gauge.

  Without the gauge there is no way to say when two presentations are the same
  presentation, which is precisely what MUR-level transport requires.

---

## 3. Promoted Terms (15) -- Resolved (2026-08-25)

Defined in CODA, previously absent from the canonical lexicon. These have now been
promoted directly into `lexicon.yaml` and `abbreviations.yaml` to maintain single-source
truth across both repositories:

1. **Witnessed Succession** (`Ontology & Cochains`)
2. **Cochain Complex** ($C^*$, `Homological Algebra`)
3. **$\ell_1$-Coboundary Norm** ($\|\cdot\|_d$, `Homological Algebra`)
4. **Discrete Deformation Calculus** (`DDC` / `DDA`, `Deformation & Homotopy Algebra`)
5. **Oblique Projection** ($P_{\text{obl}}$, `Projectors & Endomorphisms`)
6. **Hilbert Lift** ($\mathcal{H}_{\text{lift}}$, `Functional Analysis`)
7. **Conditional Descent** (`Descent & Transport`)
8. **Dual Witness Functional** ($\Xi$, `Convex Optimization & Duality`)
9. **CPTP Trace Norm Geometry** (`Quantum Information & Operator Theory`)
10. **Evidence vs. Authority** (`Epistemic Hygiene`)
11. **Bounded Toy Evaluator** (`Epistemic Hygiene`)
12. **Certified Relation** (`Proof & Verification`)
13. **CODA-FDA Certificate** ($\mathcal{C}_{\text{FDA}}$, `Proof & Verification`)
14. **Presentation-Obstruction Complexity** (`Complexity Theory`)
15. **Terminal Status** (`Protocol & State Machines`)

**Ruling (2026-08-25, updated 2026-10-01): Standardized on Discrete Deformation _Calculus_ (DDC).**
Updated across `lexicon.yaml`, `abbreviations.yaml`, and system contracts.

---

## 4. A defect found on this side

The checker's first run against the canonical lexicon compared it with *itself*
and reported a divergence. That was correct: this work had added a term
`Difference` claiming `Primitive Difference` as an alias, while a separate
`Primitive Difference` entry already existed with an incompatible definition --
the same duplication this document exists to prevent, committed while writing
it.

Resolved by merging into one entry under the established name, carrying the
Lean-grounded definition. The checker was also fixed: an alias may no longer
shadow a real term name.

Recorded because the failure mode is instructive. Two vocabularies do not
diverge through disagreement; they diverge through two people defining the same
thing in different places without looking.

---

## 5. Automated Lexical Symmetry Hunting (`auto-symmetry-hunter`)

The `/auto-symmetry-hunter` operad skill now incorporates the `LexicalSymmetryHunter`
sibling protocol to continuously enforce:

- **Misspelling & Typo Detection**: Uses string distance algorithms against `lexicon.yaml`
  and `abbreviations.yaml` to flag corrupted terms or mangled symbols.
- **Abbreviation Misuse**: Flags deprecated acronyms (e.g. `GTOC` $\to$ `CODA`) and conflicting
  expansions across candidate PRs and preprints.
- **New Term Scaffolding**: Detects unregistered concepts (`NEW_TERM`) and scaffolds them
  for direct promotion into `lexicon.yaml` and `abbreviations.yaml`.
