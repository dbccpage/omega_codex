# Sprint 315 Plan — Domain Skills Completion + Oracle Hardening

## Sprint Goal

Complete the domain expert skills expansion by creating the `/medical` skill (Lambda-backed), extending `/linguistics` with Russian-language support, updating the domain oracle routing table, and hardening the Phase 0i integration with documented verification procedures. Formally descope 3 deferred items that lack Lambda evidence.

## Scope: 13 points

| Story | Points | Description |
|-------|--------|-------------|
| STORY-315-001 | 3 | Create `/medical` skill (oncological topology from L037) |
| STORY-315-002 | 2 | Extend `/linguistics` with Russian-language domain |
| STORY-315-003 | 2 | Update domain oracle routing table for new skills + descoped items |
| STORY-315-004 | 2 | Phase 0i verification procedure — dry-run integration walkthrough |
| STORY-315-005 | 2 | Add deprecation grace period to agent retirement policy |
| STORY-315-006 | 2 | Formal descoping of geology, geography, cosmology-standalone |

## Descoped Items (Evidence-Based)

| Deferred Item | Lambda Evidence | Decision | Rationale |
|---------------|-----------------|----------|-----------|
| `/oncology` | YES (L037) | CREATE as `/medical` | L037 has oncological_topology.rs, medical_optimization, Ricci flow |
| `/cosmology` | Already absorbed | DESCOPE | `/physics --domain cosmo` covers FLRW, Friedmann, CCC |
| `/geology` | NONE | DESCOPE | Zero Lambda references in codex |
| `/geography` | NONE | DESCOPE | Zero Lambda references in codex |
| `/russian-language` | Partial (L051) | EXTEND `/linguistics` | L051 PDA for Russian gender agreement; not standalone-worthy |

## Files Modified

| File | Story | Change |
|------|-------|--------|
| `.claude/skills/linguistics/SKILL.md` | 002 | Add Russian-language domain section |
| `.agents/skills/tower-omniversal-scholar/SKILL.md` | 003, 004 | Add routing entries + verification walkthrough |
| `CLAUDE.md` | 005 | Add grace periods to retirement policy |
| `.claude/agents/meta-10-fsp.md` | 005 | Add archive_eligible_after field |
| `.sprints/314/retrospective.md` | 006 | Update deferred work table |

## Files Created

| File | Story |
|------|-------|
| `.claude/skills/medical/SKILL.md` | STORY-315-001 |
| `.sprints/315/descoping_decisions.md` | STORY-315-006 |

## Quality Gates

| Gate | Threshold | Applies To |
|------|-----------|------------|
| Medical skill follows canonical pattern | YAML header, domains, checklists, lexicon, pitfalls | STORY-315-001 |
| Linguistics extension consistent with existing domains | Same format as COMP-LING, SEMANTIC-MANIFOLDS sections | STORY-315-002 |
| Oracle routing covers all 8+ skills | No unrouted Lambda domains | STORY-315-003 |
| Phase 0i walkthrough uses real Lambda IDs | L037, L097 verified in codex | STORY-315-004 |
| Grace periods are measurable | Specific sprint counts, not vague | STORY-315-005 |
| Descoping has evidence | Lambda search commands documented | STORY-315-006 |
| No broken references | All modified files internally consistent | All |

## Sprint Type

**Type:** Mixed (1 new skill creation + skill extensions + documentation + process improvement)
**Executable code:** None (documentation/skill only)
**Tests:** N/A (no executable code)
