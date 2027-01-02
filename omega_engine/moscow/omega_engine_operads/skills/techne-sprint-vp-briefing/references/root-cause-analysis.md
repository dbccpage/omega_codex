# Root Cause Analysis & Blackrod Action Schema

`AuthorityEffect: None.` Reference for [`techne-sprint-vp-briefing`](../SKILL.md).

## Root Cause Taxonomy

Classify defects using concrete causes: `unclear_ac`, `missing_negative_control`, `mock_only_test`, `broken_build`, `missing_evidence_path`, `firewall_breach`, `missing_rls`, `secret_exposure`, `architecture_drift`, `stale_deploy_manifest`.

## Severity Tiers

| Severity | Score | Action |
| --- | --- | --- |
| CRITICAL | `> 0.70` | Immediate Blackrod halt + mandatory `/techne-sprint-svp-briefing` |
| HIGH | `0.50 - 0.70` | `1_issues/blackrod_action_report.md`; block prod promotion until fixed |
| MEDIUM | `0.31 - 0.49` | Tracked remediation before next feature sprint |
| LOW | `<= 0.30` | Resolved locally or recorded in backlog |

## Blackrod Action Report (`1_issues/blackrod_action_report.md`)

```markdown
# Blackrod Action Report -- Sprint {NNN}
- **Enforcement Decision:** NO_ACTION | BLOCK_APPROVAL | FORCE_FIXES | STRIP_DONE_CREDIT | QUARANTINE | ROLLBACK | ESCALATE_TO_SVP
- **Stories Losing Credit:** <STORY-ID or None>
- **Required Remediation:** <Concrete file/gate fix + evidence target>
- **SVP Escalation Required:** YES | NO
```
