--- yaml
title: sprint_314_plan
file_name: sprint_314_plan.md
file_location: .sprints/314/
status: Coal
invariance_level: Tier 11
logic_system: Sprint Planning
substrate: Markdown
version: 1
---

# Sprint 314 Plan — Domain Expert Skills Expansion

## Sprint Goal

Extend the skill library so `tower-ascent-pontius-pilate` can semantically verify every scientific domain in the Ascent Tower, by extending 2 existing skills, creating 5 new domain expert skills, and evolving the omniversal scholar into a routing oracle.

## Scope: 16 points

| Story | Points | Description |
|-------|--------|-------------|
| STORY-314-001 | 3 | Extend `/physics` skill with 6 missing domains |
| STORY-314-002 | 3 | Extend `/mathematics` skill with 7 missing domains |
| STORY-314-003 | 2 | Create `/computer-science` skill |
| STORY-314-004 | 2 | Create `/linguistics` skill |
| STORY-314-005 | 2 | Create `/philosophy` skill |
| STORY-314-006 | 2 | Create `/biology` skill |
| STORY-314-007 | 2 | Create `/chemistry` skill |
| STORY-314-008 | 0 | Evolve scholar into domain-oracle + Phase 0i + retire meta-10-fsp |
| **Total** | **16** | |

## Deferred to Sprint 315

- O2.2 `/oncology`, O2.7 `/cosmology`, O2.8 `/geology`, O2.9 `/geography`, O2.10 `/russian-language`
- Remaining 5 domain skills (10 pts) + any oracle refinements

## Key Architectural Decisions

1. **Evolve** `tower-omniversal-scholar` into domain-oracle (not build new agent)
2. **Retire** `meta-10-fsp` — fold FSP routing into oracle, domain content into `/physics` + `/mathematics`
3. **Add Phase 0i** to `tower-ascent-pontius-pilate` for domain verification routing
4. Each new skill follows the physics/mathematics pattern: invocation, domain classification, verification checklists, lexicon, pitfalls, related skills

## Implementation Order

### Phase 1: Extend Existing Skills (6 pts)

**STORY-314-001: Extend `/physics` (3 pts)**
- File: `.claude/skills/physics/SKILL.md`
- Add 6 domains: Continuum Mechanics, Optics & Electrodynamics, Materials Science, Condensed Matter, Information Geometry, Cosmology

**STORY-314-002: Extend `/mathematics` (3 pts)**
- File: `.claude/skills/mathematics/SKILL.md`
- Add 7 domains: Number Theory, Combinatorics, Complex Analysis, Functional Analysis, Representation Theory, Algebraic Geometry, Set Theory & Cardinals

### Phase 2: New Domain Skills (10 pts)

**STORY-314-003: `/computer-science` (2 pts)** — Canonical template for remaining skills
- Domains: CONSENSUS, COMPLEXITY, CRYPTO, TYPE-THEORY, LOGIC-PROG, TURING, QUANTUM-COMP

**STORY-314-004: `/linguistics` (2 pts)**
- Domains: COMP-LING, SEMANTIC-MANIFOLDS, HALLUCINATION-DETECTION, FORMAL-GRAMMAR

**STORY-314-005: `/philosophy` (2 pts)**
- Domains: EPISTEMIC-TOPOS, FORMAL-ETHICS, GOEDEL, WITTGENSTEIN, MODAL-LOGIC, INTUITIONISTIC, ALEMBIC

**STORY-314-006: `/biology` (2 pts)**
- Domains: COBORDISM-BIO, WADDINGTON, EVOLUTIONARY-TOPOLOGY, METABOLIC-NETWORKS, CELL-CYCLE

**STORY-314-007: `/chemistry` (2 pts)**
- Domains: QUANTUM-CHEM, TOPOLOGICAL-CHEM, MOLECULAR-TOPOLOGY, PERIODIC-TABLE, ELECTRONIC-STRUCTURE

### Phase 3: Oracle Evolution (0 pts — refactor)

**STORY-314-008: Domain Oracle + Phase 0i + meta-10-fsp Retirement**
- A) Evolve scholar into domain-oracle (replace shapeshifting with routing protocol)
- B) Add Phase 0i to tower-ascent-pontius-pilate
- C) Archive meta-10-fsp, update all references

## Files Modified

| File | Action |
|------|--------|
| `.claude/skills/physics/SKILL.md` | Extend (add 6 domains) |
| `.claude/skills/mathematics/SKILL.md` | Extend (add 7 domains) |
| `.claude/skills/tower-ascent-pontius-pilate/SKILL.md` | Add Phase 0i |
| `.agents/skills/tower-omniversal-scholar/SKILL.md` | Refactor into domain-oracle |

## Files Created

| File | Story |
|------|-------|
| `.claude/skills/computer-science/SKILL.md` | STORY-314-003 |
| `.claude/skills/linguistics/SKILL.md` | STORY-314-004 |
| `.claude/skills/philosophy/SKILL.md` | STORY-314-005 |
| `.claude/skills/biology/SKILL.md` | STORY-314-006 |
| `.claude/skills/chemistry/SKILL.md` | STORY-314-007 |

## Files Archived

| File | Reason |
|------|--------|
| `.claude/skills/meta-10-fsp/` -> `.claude/skills/.archive/meta-10-fsp/` | Retired; routing folded into oracle |

## Risk Mitigation

| Risk | Mitigation |
|------|------------|
| Pattern drift across 5 new skills | CS skill is canonical template; copy-adapt for others |
| Domain overlap ambiguity | Oracle handles multi-domain routing with confidence scores |
| meta-10-fsp migration gaps | Comprehensive grep + checklist for FSP/DGLA content absorption |
| Phase 0i breaks existing workflow | Add as optional first, mandatory after validation |
