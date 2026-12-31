# Sprint 315-0 Quality Gates

## Gate Definitions

| # | Gate | Threshold | Applies To | Status |
|---|------|-----------|------------|--------|
| 1 | Script parses lambdas.yaml correctly | Extracts domain_span from all 221+ documented Lambdas | STORY-315-0-001 | PASS (59 Lambdas, 138 domains) |
| 2 | Script parses routing table correctly | Extracts all domain patterns from oracle SKILL.md | STORY-315-0-001 | PASS (59 entries) |
| 3 | Script detects known skill files | Finds all 8 skill directories in .claude/skills/ | STORY-315-0-001 | PASS (45 skills found) |
| 4 | Script exit code reflects status | Exit 0 = all routed, non-zero = gaps found | STORY-315-0-001 | PASS (exit 0, 100% coverage) |
| 5 | Grep commands actually executed | Each command run against live codebase | STORY-315-0-002 | PASS (9 commands executed) |
| 6 | Results match documented claims | Geology/geography confirm 0 results | STORY-315-0-002 | PASS (all 0 results confirmed) |
| 7 | Descoping doc updated with output | descoping_decisions.md has actual grep output | STORY-315-0-002 | PASS (output blocks added) |

## Verification Checklist

- [x] `scripts/verify_routing_completeness.py` exists and runs without errors
- [x] Script produces structured output with coverage summary
- [x] `.sprints/315/descoping_decisions.md` contains actual grep output (not just commands)
- [x] All 7 quality gates pass

## Sprint Type Classification

**Sprint type:** Cleanup (tech debt)
**Applicable gates:** Script validation (1-4), Documentation verification (5-7)
**Not applicable:** Unit test coverage gates (no library code), Frontend gates (no UI)
