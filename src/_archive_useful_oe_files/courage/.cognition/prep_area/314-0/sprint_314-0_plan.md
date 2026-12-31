# Sprint 314-0: Cleanup Sprint Plan

**Source:** Sprint 314 Retrospective Action Items
**Type:** Cleanup sprint (process improvements from retrospective)
**Sprint Goal:** Address all 4 action items from Sprint 314 retrospective — enforce planning doc creation, define agent retirement policy, evaluate domain granularity, and add dry-run mode to domain oracle.
**Capacity:** 6 points (cleanup sprint)
**Branch:** `feat/tower-audit-repairs` (continuing from Sprint 314)

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-314-0-001 | 2 | P1 | scrum_master | Retro Action #1: Enforce planning doc creation in /sprint-planning |
| STORY-314-0-002 | 1 | P2 | blackrod | Retro Action #2: Define agent retirement policy |
| STORY-314-0-003 | 1 | P2 | domain_architect | Retro Action #3: Evaluate domain granularity |
| STORY-314-0-004 | 2 | P3 | integration_architect | Retro Action #4: Add dry-run mode to domain oracle |
| **Total** | **6** | | | |

---

## Story Details

### [STORY-314-0-001] Enforce Planning Doc Creation in /sprint-planning

**As a** sprint facilitator
**I want** /sprint-planning to create kickoff.md, quality_gates.md, and sprint_plan.md templates automatically
**So that** planning documents exist before /sprint-review instead of being created reactively

**Points:** 2 | **Complexity:** Medium | **Priority:** P1

#### Acceptance Criteria

- [ ] `/sprint-planning` SKILL.md updated with mandatory document creation step
- [ ] Step inserted after Step 7 (Produce Parsed Plan) that creates all 3 documents
- [ ] Gate check added before Step 13 (handoff) to verify documents exist
- [ ] Templates pre-populated with sprint number and standard structure

#### Technical Notes

- File: `.claude/skills/sprint-planning/SKILL.md`
- This is a skill-only change (no executable code)
- The planning skill already has Step 11 ("Create Artifacts") but it lacks enforcement and templates
- Enhancement: make Step 11 more prescriptive with file existence verification

#### Test Requirements

- N/A (skill documentation change, no executable code)
- Verification: manual inspection that the step is clear and enforceable

---

### [STORY-314-0-002] Define Agent Retirement Policy

**As a** system architect
**I want** a documented policy for retiring agents when their companion skills are retired
**So that** future retirements follow a consistent, predictable process

**Points:** 1 | **Complexity:** Low | **Priority:** P2

#### Acceptance Criteria

- [ ] Agent retirement policy section added to an appropriate governance document
- [ ] Policy covers: when to deprecate vs remove agents, how to handle agent references, grace period
- [ ] meta-10-fsp agent marked per the new policy (deprecated annotation in agent file header)

#### Technical Notes

- Target file: `.claude/agents/meta-10-fsp.md` (add deprecation header)
- Policy can be added to CLAUDE.md agent section or a dedicated governance doc
- The agent is still referenced by ~10 other agent files — policy should address whether those references need updating immediately or can be deferred

#### Test Requirements

- N/A (documentation/policy change, no executable code)

---

### [STORY-314-0-003] Evaluate Domain Granularity

**As a** domain architect
**I want** documented evaluation criteria for domain skill size and granularity
**So that** future skill creation decisions follow consistent sizing guidelines

**Points:** 1 | **Complexity:** Low | **Priority:** P2

#### Acceptance Criteria

- [ ] Evaluation criteria documented (minimum domain count, line count thresholds, usage frequency)
- [ ] Current 7 skills assessed against criteria with disposition recorded
- [ ] Decision for each skill: keep standalone / merge / defer decision pending runtime data

#### Technical Notes

- Current sizes: physics (596 lines, 17 domains), mathematics (737, 19), computer-science (294, 7), philosophy (274, 7), chemistry (234, 5), biology (227, 5), linguistics (206, 4)
- No runtime Phase 0i data exists yet — evaluation will be criteria-based, not usage-based
- Output: evaluation table in completion.md or a dedicated assessment document

#### Test Requirements

- N/A (evaluation/documentation, no executable code)

---

### [STORY-314-0-004] Add Dry-Run Mode to Domain Oracle

**As an** integration tester
**I want** a `--dry-run` flag on the domain oracle that shows routing decisions without invoking skills
**So that** routing correctness can be verified without running a full tower ascent

**Points:** 2 | **Complexity:** Medium | **Priority:** P3

#### Acceptance Criteria

- [ ] `--dry-run` flag documented in domain oracle SKILL.md invocation section
- [ ] Dry-run output format defined (shows: identified domains, confidence scores, target skills, verdict)
- [ ] At least 3 test case examples documented (single domain, multi-domain, FSP blocklist hit)
- [ ] Dry-run does NOT invoke target skills — routing decision only

#### Technical Notes

- File: `.agents/skills/tower-omniversal-scholar/SKILL.md`
- This adds documentation for a dry-run protocol — the oracle is a skill/procedure, not executable code
- Test cases should cover edge cases: unknown domain (no route), confidence below threshold, FSP blocklist match

#### Test Requirements

- N/A (skill documentation change, no executable code)
- Verification: dry-run examples are self-consistent with routing table

---

## Sprint Goal Alignment Check

- [ ] Sprint goal: "Address all 4 action items from Sprint 314 retrospective" — achievable via 4 stories
- [ ] Aggregate scope matches goal: 4 action items = 4 stories (1:1 mapping)
- [ ] No items outside story scope
- [ ] Quality gates achievable by planned stories

## Sprint Type Classification

**Sprint type:** Skill/documentation cleanup sprint (no Rust code, no Python code, no database changes, no security-critical changes)

## Out of Scope

- Remaining 5 domain skills from Sprint 315 backlog (oncology, cosmology, geology, geography, russian-language)
- Oracle refinements requiring runtime Phase 0i data
- Updating agent references across all 10+ agent files that mention meta-10-fsp (deferred pending policy from STORY-002)
