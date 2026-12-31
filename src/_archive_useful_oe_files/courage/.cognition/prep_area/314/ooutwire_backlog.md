--- yaml
title: ooutwire_backlog
file_name: ooutwire_backlog.md
file_location: .sprints/314/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
version: 1
---

# Sprint 314 — Domain Expert Skills Expansion

## Objective

Extend the skill library so `tower-ascent-pontius-pilate` can semantically verify
every scientific domain represented in the Ascent Tower (`omega_core/src/ascent/algebra/lambdas/`).
Currently the Tower spans 420 Lambdas across 40+ domains but only 2 domain verification
skills exist (physics, mathematics). This sprint closes that gap.

---

## O1: Extend Existing Skills

### O1.1 — Extend `/physics` skill

Cover all physics domains present in the Tower that are currently missing:

| Domain | Lambda(s) | Status |
|--------|-----------|--------|
| Continuum mechanics & elasticity | L055 | Missing |
| Optics & electrodynamics | L055_1 | Missing |
| Materials science & crystallography | L038 | Missing |
| Condensed matter | L097/SBE, L055_1 | Missing |
| Information geometry | L050 | Missing |
| Cosmology (CCC, cosmic topology) | L055, L068, L281-L290 | Missing |

### O1.2 — Extend `/mathematics` skill

Cover all math domains present in the Tower that are currently missing:

| Domain | Lambda(s) | Status |
|--------|-----------|--------|
| Number theory | L025, L037, L038 | Missing |
| Combinatorics | L006, L007, L039 | Missing |
| Complex analysis | L009, L006 | Missing |
| Functional analysis | L030 | Missing |
| Representation theory | L026 | Missing |
| Algebraic geometry | L036, L073, L171 | Missing |
| Set theory & cardinals | L251-L260 | Missing |

---

## O2: Create New Domain Expert Skills

Each skill follows the pattern established by `/physics` and `/mathematics`:
domain-specific verification checks, invariant lexicon, known pitfalls,
and integration with tower-ascent-pontius-pilate.

### O2.1 — `/computer-science`

Covers: distributed consensus (L041), computational complexity (L070),
cryptography (L092, L092_1), type theory & lambda calculus (L046-L048),
logic programming (L087), Turing computability (L271-L280),
quantum computing (L066_1, L074, L105_1).

### O2.2 — `/oncology`

Covers: oncological topology (L037), Ricci flow on tissue manifolds,
treatment optimization, tumor heterogeneity modeling.

### O2.3 — `/linguistics`

Covers: computational linguistics & NLP (L034, L050, L051),
semantic manifolds, hallucination detection, formal grammar theory.

### O2.4 — `/philosophy`

Covers: epistemic topoi (L035), formal ethics (L043),
Goedel incompleteness (L261-L270), Wittgenstein language games (L291-L300),
modal & multi-valued logic (L201-L220), intuitionistic logic (L231-L240),
Alembic distillation (L351-L400).

### O2.5 — `/biology`

Covers: biological cobordisms & cell biology (L030),
Waddington epigenetic landscapes (L044), evolutionary topology,
metabolic networks, cell cycle dynamics.

### O2.6 — `/chemistry`

Covers: quantum chemistry (L016_2, L058_1), topological chemistry,
molecular topology, periodic table abstraction, electronic structure.

### O2.7 — `/cosmology`

Covers: string theory (L068), AdS/CFT (L069), Penrose CCC (L281-L290),
spin networks, twistor geometry, cosmic topology.
Note: may consolidate into extended `/physics` if scope is small.

### O2.8 — `/geology`

Covers: materials crystallography (L038, cross-ref), geophysical dynamics,
plate tectonics as manifold flows, seismological wave equations.
Note: L038 is shared with materials science — assess whether this is
a standalone skill or a section within `/physics`.

### O2.9 — `/geography`

Covers: topological data analysis applied to geospatial data,
network flows on geographic graphs, GIS topology.
Note: assess whether this warrants a standalone skill or is better
served by extending `/mathematics` with TDA patterns.

### O2.10 — `/russian-language`

Covers: Russian text analysis (L050 information geometry),
morphological analysis, case/declension verification,
transliteration standards, Cyrillic encoding gotchas.
Scope: linguistic verification of Russian-language content
in the Tower and content/ directory.

---

## O3: Tower Orchestrator Agent

### Problem

`meta-10-fsp` is too narrowly focused on the Fermion Sign Problem to serve as
a general Tower domain verification orchestrator. `meta-20-giordano` is closer
but designed for symmetry breaking and lambda hunting, not domain verification routing.

### Proposal

Create a new orchestrator agent (working name: `domain-oracle` or `meta-11-scholar`)
that:

1. Receives a Lambda ID or domain query from `tower-ascent-pontius-pilate`
2. Identifies which domain(s) the Lambda covers (from codex metadata)
3. Invokes the appropriate domain expert skill(s) in parallel
4. Collects semantic verification reports
5. Returns a consolidated verdict to the tower audit

This agent replaces the "cognitive shapeshifting" anti-pattern (one agent pretending
to be all experts) with proper delegation (one orchestrator routing to specialized skills).

### Integration with tower-ascent-pontius-pilate

Add a new Phase 0 sub-step (e.g., 0i) to the tower skill:
- Before structural audit, invoke the domain oracle for semantic verification
- Domain oracle returns VERIFIED / REJECTED / REQUIRES_CORRECTION per domain
- Structural audit proceeds only for VERIFIED domains
- REJECTED domains get flagged as H1 tears in the *science*, not the code

### meta-10-fsp disposition

Options:
- **A)** Retire meta-10-fsp, fold FSP-specific routing into domain-oracle
- **B)** Keep meta-10-fsp as a specialized sub-agent that domain-oracle can invoke
  for FSP-specific queries (preserves existing FSP workflow)
- **C)** Rename and broaden meta-10-fsp scope (risk: loses FSP specialization)

ooutwire preference: assess during sprint planning.

---

## Velocity & Capacity

| Item | Estimate |
|------|----------|
| O1.1 Extend physics | 3 pts |
| O1.2 Extend mathematics | 3 pts |
| O2.1-O2.10 New skills (10 skills) | 2 pts each = 20 pts |
| O3 Domain oracle agent | 5 pts |
| **Total** | **31 pts** |

This may need to be split across 2-3 sprints depending on capacity.

---

## Acceptance Criteria

- [ ] `/physics` covers all physics domains in the Tower
- [ ] `/mathematics` covers all math domains in the Tower
- [ ] 10 new domain expert skills created and registered
- [ ] Domain oracle agent can route queries to correct skill(s)
- [ ] `tower-ascent-pontius-pilate` Phase 0 includes domain verification step
- [ ] Each new skill has sovereign YAML header, constraints section, related skills
- [ ] meta-10-fsp disposition decided and executed
