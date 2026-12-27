# Sprint {NNN} Quality Gates

**Sprint:** {NNN}
**Date:** {DATE}
**Enforcer:** Blackrod

---

## Pre-Merge Gates

All PRs must pass before merge:

| Gate | Command | Threshold |
|------|---------|-----------|
| Ruff lint | `ruff check backend/ mcp_servers/` | 0 errors |
| Ruff format | `ruff format --check backend/ mcp_servers/` | No diff |
| mypy | `mypy backend/ mcp_servers/ --ignore-missing-imports` | 0 errors |
| pytest | `pytest tests/` | All pass |
| Backend coverage | `pytest --cov=backend` | >= 30% |
| TypeScript | `cd frontend && npx tsc --noEmit` | 0 errors |
| React tests | `npm run test:react:run` | All pass |
| Bandit | `bandit -r backend/` | 0 HIGH/CRITICAL |
| pip-audit | `pip-audit` | 0 vulnerabilities |
| npm audit | `npm audit --audit-level=high` | 0 HIGH/CRITICAL |

---

## Test Coverage Gates

### Backend (pytest)

| Component | Target | Actual | Status |
|-----------|--------|--------|--------|
| New modules | >= 70% | | [ ] |
| Modified files | No regression | | [ ] |
| Overall project | >= 30% | | [ ] |

**Command:** `pytest tests/ --cov=backend --cov-report=term-missing`

### Frontend (Vitest + React Testing Library)

| Component | Target | Actual | Status |
|-----------|--------|--------|--------|
| New React components | 100% (at least 1 test) | | [ ] |
| Modified components | No regression | | [ ] |
| Overall React | All tests pass | | [ ] |

**Command:** `npm run test:react:run`

### No Components Without Tests Rule

**MANDATORY:** Every new React component MUST have at least one test file.

| Check | Pattern | Status |
|-------|---------|--------|
| New .tsx components | Must have .test.tsx or .spec.tsx | [ ] |
| Component functionality | At minimum: renders without crashing | [ ] |
| User interactions | Test user-facing behavior, not implementation | [ ] |

**Verification:**
```bash
# Find components without tests
for f in frontend/src/components/**/*.tsx; do
  test_file="${f%.tsx}.test.tsx"
  if [[ ! -f "$test_file" ]]; then
    echo "Missing test: $f"
  fi
done
```

---

## Story-Specific Gates

### STORY-{NNN}-001: {Title}

- [ ] Acceptance criteria 1
- [ ] Acceptance criteria 2
- [ ] Tests written and passing

### STORY-{NNN}-002: {Title}

- [ ] Acceptance criteria 1
- [ ] Acceptance criteria 2
- [ ] Tests written and passing

---

## Sprint Exit Criteria

| Criterion | Status |
|-----------|--------|
| All stories complete | [ ] |
| All tests pass | [ ] |
| No coverage regression | [ ] |
| No regressions | [ ] |
| Documentation updated | [ ] |
| Retrospective scheduled | [ ] |

---

## Test Count Tracking

| Category | Start | End | Delta |
|----------|-------|-----|-------|
| React tests | | | |
| pytest tests | | | |
| Backend coverage % | | | |

---

## Tech Debt Tracking

| Item | Source | Target Sprint |
|------|--------|---------------|
| | | |

---

*Quality gates defined. Blackrod will enforce.*
*— Blackrod*
