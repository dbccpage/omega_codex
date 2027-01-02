# Architecture Drift & Report Style

`AuthorityEffect: None.` Reference for [`techne-sprint-vp-briefing`](../SKILL.md).

## Drift Triggers

Flag immediately and halt new feature scope if the sprint introduced:
- Agents or skills claiming execution or promotion authority (`AuthorityEffect != None`)
- Re-export shims or outward imports from `domain/`
- Unverified LLM outputs promoted without a deterministic verifier or falsifier
- Tautological, skipped, or mock-only tests replacing behavioral assertions
- Client-side exposure of server secrets (`SUPABASE_SERVICE_ROLE_KEY`, `CLERK_SECRET_KEY`) or missing RLS

## Blunt Style Law

- **Use:** `"This is not DONE."`, `"Evidence missing; 0 points credited."`, `"Requires Blackrod enforcement."`, `"Risk Score 0.85 -> SVP escalation required."`
- **Omit:** `"Looks good overall"`, `"Probably fine"`, `"Seems implemented"`.
- **Story Credit Rule:** A story receives credit only when `DONE_WITH_RECEIPT` has a verified `evidence/` path, passing tests, and 0 open Soviet Inspector vetoes.
