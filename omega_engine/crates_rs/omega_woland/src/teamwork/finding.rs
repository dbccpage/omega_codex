//! Typed, scoped teamwork findings (Woland review 2026-11-12, F11).
//!
//! A finding is a record `{claim, scope, evidence_ref}`. The seat is not part of
//! what a model writes: the host binds it from the action that asked, so a reply
//! cannot claim to speak for another seat. [`SeatFinding`] is that host pairing.
//!
//! Scopes form a finite partial order, `a ≤ b` read "a lies within b":
//!
//! ```text
//! task ≥ file(p) ≥ hunk(p, r) ≥ lines(p, r')     when r' ⊆ r, both inclusive
//! task ≥ test(t) ≥ assertion(t, i)
//! ```
//!
//! A hunk lies within a hunk, and lines within lines, when the range is contained.
//! A hunk never lies within a line range: the ranks differ. Two scopes *meet* when
//! some scope lies within both; for this order that is: either is `task`, or both
//! name the same file and their ranges (a whole file being the full range)
//! intersect, or both name the same test and are not two different assertions.
//! The file family and the test family meet only at `task`.
//!
//! [`reopened_seats`] uses the order to say which seats a repair reopens. The
//! poset declares no map from tests to the files they exercise, so a test-scoped
//! finding is reopened by every repair, as is a task-scoped one, and a repair
//! whose scope is unknown (empty) reopens every finder. Unknown coverage is never
//! read as "untouched". This mirrors `research_loop::invalidation`.
//!
//! Python mirrors this module in `omega_engine_woland/use_cases/teamwork/finding.py`
//! until the teamwork port (F12). Both replay the shared cases in
//! `omega_engine_woland/config/teamwork_finding_scope_cases_v1.json`.
//!
//! An `evidence_ref` is a model's pointer, not checked evidence. Adjudication
//! requires an executed named host test bound to both the artifact and the
//! invocation. An exit status alone does not settle a finding. Reproduction is
//! not acceptance or a `CHECK_PASSED` result. AuthorityEffect: None.
use omega_symbol_game_runtime::refusal::Refusal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

pub const SCOPE_INVALID: &str = "FINDING_SCOPE_INVALID";
pub const FINDING_INVALID: &str = "FINDING_INVALID";

fn refuse(code: &str, detail: impl std::fmt::Display) -> Refusal {
    let mut refusal = Refusal::new(code, format!("{code}: {detail}"));
    refusal.locus = "omega_woland.teamwork.finding".into();
    refusal
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum FindingScope {
    Task {},
    File { path: String },
    Hunk { path: String, start: u32, end: u32 },
    Lines { path: String, start: u32, end: u32 },
    Test { test: String },
    Assertion { test: String, index: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TeamworkFinding {
    pub claim: String,
    pub scope: FindingScope,
    #[serde(default)]
    pub evidence_ref: Option<String>,
}

/// A finding with the seat the host bound it to.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SeatFinding {
    pub seat: String,
    pub scope: FindingScope,
}

fn blank(text: &str) -> bool {
    text.trim().is_empty()
}

/// A repository-relative POSIX path with no empty, `.` or `..` segment, so equal
/// strings are equal paths.
fn valid_path(path: &str) -> bool {
    !path.is_empty()
        && !path.contains(['\\', ':', '\0'])
        && path.split('/').all(|seg| !seg.is_empty() && seg != "." && seg != "..")
        && path.trim() == path
}

pub fn validate_scope(scope: &FindingScope) -> Result<(), Refusal> {
    let ok = match scope {
        FindingScope::Task {} => true,
        FindingScope::File { path } => valid_path(path),
        FindingScope::Hunk { path, start, end } | FindingScope::Lines { path, start, end } => {
            valid_path(path) && 1 <= *start && start <= end
        }
        FindingScope::Test { test } | FindingScope::Assertion { test, .. } => !blank(test),
    };
    if ok {
        Ok(())
    } else {
        Err(refuse(SCOPE_INVALID, format!("{scope:?}")))
    }
}

pub fn validate_finding(finding: &TeamworkFinding) -> Result<(), Refusal> {
    if blank(&finding.claim) {
        return Err(refuse(FINDING_INVALID, "claim is blank"));
    }
    if finding.evidence_ref.as_deref().is_some_and(blank) {
        return Err(refuse(FINDING_INVALID, "evidence_ref is blank; omit it instead"));
    }
    validate_scope(&finding.scope)
}

/// Parse one finding from JSON, refusing any unsupported shape.
pub fn parse_finding(value: &serde_json::Value) -> Result<TeamworkFinding, Refusal> {
    let finding: TeamworkFinding =
        serde_json::from_value(value.clone()).map_err(|e| refuse(FINDING_INVALID, e))?;
    validate_finding(&finding)?;
    Ok(finding)
}

/// The declared reading of a v1-v4 string finding: the claim, over the whole task.
pub fn lift_legacy(text: &str) -> Result<TeamworkFinding, Refusal> {
    let finding = TeamworkFinding { claim: text.to_owned(), scope: FindingScope::Task {}, evidence_ref: None };
    validate_finding(&finding)?;
    Ok(finding)
}

/// `(path, rank, start, end)` for the file family; a whole file is the full range.
fn file_family(scope: &FindingScope) -> Option<(&str, u8, u32, u32)> {
    match scope {
        FindingScope::File { path } => Some((path, 2, 1, u32::MAX)),
        FindingScope::Hunk { path, start, end } => Some((path, 1, *start, *end)),
        FindingScope::Lines { path, start, end } => Some((path, 0, *start, *end)),
        _ => None,
    }
}

/// `(test, assertion)` for the test family.
fn test_family(scope: &FindingScope) -> Option<(&str, Option<u32>)> {
    match scope {
        FindingScope::Test { test } => Some((test, None)),
        FindingScope::Assertion { test, index } => Some((test, Some(*index))),
        _ => None,
    }
}

/// `a ≤ b`: scope `a` lies within scope `b`.
pub fn within(a: &FindingScope, b: &FindingScope) -> bool {
    if matches!(b, FindingScope::Task {}) {
        return true;
    }
    if let (Some((pa, ra, sa, ea)), Some((pb, rb, sb, eb))) = (file_family(a), file_family(b)) {
        return pa == pb && ra <= rb && sb <= sa && ea <= eb;
    }
    if let (Some((ta, ia)), Some((tb, ib))) = (test_family(a), test_family(b)) {
        return ta == tb && (ib.is_none() || ia == ib);
    }
    false
}

/// Some scope lies within both `a` and `b`.
pub fn meets(a: &FindingScope, b: &FindingScope) -> bool {
    if matches!(a, FindingScope::Task {}) || matches!(b, FindingScope::Task {}) {
        return true;
    }
    if let (Some((pa, _, sa, ea)), Some((pb, _, sb, eb))) = (file_family(a), file_family(b)) {
        return pa == pb && sa.max(sb) <= ea.min(eb);
    }
    if let (Some((ta, ia)), Some((tb, ib))) = (test_family(a), test_family(b)) {
        return ta == tb && (ia.is_none() || ib.is_none() || ia == ib);
    }
    false
}

/// The seats a repair over `repair` scopes reopens. See the module notes.
pub fn reopened_seats(findings: &[SeatFinding], repair: &[FindingScope]) -> BTreeSet<String> {
    findings
        .iter()
        .filter(|item| {
            repair.is_empty()
                || file_family(&item.scope).is_none()
                || repair.iter().any(|touched| meets(&item.scope, touched))
        })
        .map(|item| item.seat.clone())
        .collect()
}

/// File scopes of the artifact paths whose bytes differ, added or removed.
///
/// An empty result means the repair's scope is unknown: no artifact changed, or a
/// changed path is not a valid scope path. [`reopened_seats`] then reopens every finder.
pub fn changed_file_scopes(
    before: &std::collections::BTreeMap<String, String>,
    after: &std::collections::BTreeMap<String, String>,
) -> Vec<FindingScope> {
    let paths: BTreeSet<&String> = before.keys().chain(after.keys()).collect();
    let changed: Vec<&String> =
        paths.into_iter().filter(|path| before.get(*path) != after.get(*path)).collect();
    if changed.iter().any(|path| !valid_path(path)) {
        return Vec::new();
    }
    changed.into_iter().map(|path| FindingScope::File { path: path.clone() }).collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum ProbeOutcome {
    Passed,
    Failed,
    Skipped,
    ExpectedFailure,
    UnexpectedPass,
    CollectionError,
    NotFound,
    Interrupted,
    InternalError,
}

fn deserialize_nonblank<'de, D>(deserializer: D) -> Result<String, D::Error>
where
    D: serde::Deserializer<'de>,
{
    let value = String::deserialize(deserializer)?;
    if blank(&value) {
        return Err(serde::de::Error::custom("blank text"));
    }
    Ok(value)
}

/// Host observation of a named test, not a model-supplied judgment.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostTestProbe {
    #[serde(deserialize_with = "deserialize_nonblank")]
    pub action_id: String,
    #[serde(deserialize_with = "deserialize_nonblank")]
    pub test: String,
    pub outcome: ProbeOutcome,
    pub executed: u32,
    pub exit_status: i32,
    #[serde(deserialize_with = "deserialize_nonblank")]
    pub artifact_digest: String,
    #[serde(deserialize_with = "deserialize_nonblank")]
    pub invocation_digest: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProbeBinding {
    #[serde(deserialize_with = "deserialize_nonblank")]
    pub artifact_digest: String,
    #[serde(deserialize_with = "deserialize_nonblank")]
    pub invocation_digest: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum OpenReason {
    NoProbe,
    ScopeNotTestable,
    AssertionUnobserved,
    StaleArtifact,
    StaleInvocation,
    NotExecuted,
    InconsistentProbe,
}

/// An adjudication is host-derived and is never deserialized from a reply.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "SCREAMING_SNAKE_CASE")]
pub enum FindingAdjudication {
    Reproduced { probe_action_id: String },
    Refuted { probe_action_id: String },
    Open { reason: OpenReason },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AdjudicatedFinding {
    pub finding: SeatFinding,
    pub adjudication: FindingAdjudication,
}

/// Only the last probe matching the name and both expected digests can settle.
pub fn adjudicate(
    finding: &SeatFinding,
    probes: &[HostTestProbe],
    binding: &ProbeBinding,
) -> FindingAdjudication {
    let open = |reason| FindingAdjudication::Open { reason };
    if blank(&finding.seat) || blank(&binding.artifact_digest) || blank(&binding.invocation_digest) {
        return open(OpenReason::InconsistentProbe);
    }
    let test = match &finding.scope {
        FindingScope::Assertion { .. } => return open(OpenReason::AssertionUnobserved),
        FindingScope::Test { test } => test,
        _ => return open(OpenReason::ScopeNotTestable),
    };
    if blank(test) {
        return open(OpenReason::InconsistentProbe);
    }
    if !probes.iter().any(|probe| &probe.test == test) {
        return open(OpenReason::NoProbe);
    }
    if !probes.iter().any(|probe| {
        &probe.test == test && probe.artifact_digest == binding.artifact_digest
    }) {
        return open(OpenReason::StaleArtifact);
    }
    let Some(probe) = probes.iter().rev().find(|probe| {
        &probe.test == test
            && probe.artifact_digest == binding.artifact_digest
            && probe.invocation_digest == binding.invocation_digest
    }) else {
        return open(OpenReason::StaleInvocation);
    };
    if blank(&probe.action_id) || blank(&probe.test) || blank(&probe.artifact_digest) || blank(&probe.invocation_digest) {
        return open(OpenReason::InconsistentProbe);
    }
    if probe.executed != 1 || !matches!(probe.outcome, ProbeOutcome::Passed | ProbeOutcome::Failed) {
        return open(OpenReason::NotExecuted);
    }
    match (probe.outcome, probe.exit_status) {
        (ProbeOutcome::Passed, 0) => FindingAdjudication::Refuted {
            probe_action_id: probe.action_id.clone(),
        },
        (ProbeOutcome::Failed, 1) => FindingAdjudication::Reproduced {
            probe_action_id: probe.action_id.clone(),
        },
        _ => open(OpenReason::InconsistentProbe),
    }
}

/// Keep all but refuted findings in record order without altering the record.
pub fn frontier(record: &[AdjudicatedFinding]) -> Vec<&SeatFinding> {
    record
        .iter()
        .filter(|item| !matches!(item.adjudication, FindingAdjudication::Refuted { .. }))
        .map(|item| &item.finding)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    const CASES: &str = include_str!(
        "../../../../../omega_engine_woland/config/teamwork_finding_scope_cases_v1.json"
    );

    fn cases() -> Value {
        serde_json::from_str(CASES).unwrap()
    }

    fn scope(value: &Value) -> FindingScope {
        let parsed: FindingScope = serde_json::from_value(value.clone()).unwrap();
        validate_scope(&parsed).unwrap();
        parsed
    }

    #[test]
    fn order_and_meet_match_the_shared_cases() {
        let cases = cases();
        let rows = cases["order"].as_array().unwrap();
        assert!(rows.len() >= 15);
        for row in rows {
            let (a, b) = (scope(&row["a"]), scope(&row["b"]));
            assert_eq!(within(&a, &b), row["a_within_b"].as_bool().unwrap(), "{row}");
            assert_eq!(within(&b, &a), row["b_within_a"].as_bool().unwrap(), "{row}");
            assert_eq!(meets(&a, &b), row["meet"].as_bool().unwrap(), "{row}");
            assert_eq!(meets(&b, &a), row["meet"].as_bool().unwrap(), "symmetric: {row}");
        }
    }

    #[test]
    fn order_is_a_partial_order_on_the_case_scopes() {
        let cases = cases();
        let mut all: Vec<FindingScope> = Vec::new();
        for row in cases["order"].as_array().unwrap() {
            all.push(scope(&row["a"]));
            all.push(scope(&row["b"]));
        }
        for a in &all {
            assert!(within(a, a));
            for b in &all {
                if within(a, b) && within(b, a) {
                    assert_eq!(a, b);
                }
                if within(a, b) {
                    assert!(meets(a, b), "{a:?} within {b:?} must meet");
                }
                for c in &all {
                    if within(a, b) && within(b, c) {
                        assert!(within(a, c), "{a:?} {b:?} {c:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn unsupported_scopes_and_findings_are_refused() {
        let cases = cases();
        for value in cases["invalid_scopes"].as_array().unwrap() {
            let refused = serde_json::from_value::<FindingScope>(value.clone())
                .map_err(|e| refuse(SCOPE_INVALID, e))
                .and_then(|parsed| validate_scope(&parsed));
            assert_eq!(refused.unwrap_err().code, SCOPE_INVALID, "{value}");
            let wrapped = serde_json::json!({"claim": "c", "scope": value});
            assert!(parse_finding(&wrapped).is_err(), "{wrapped}");
        }
        for value in cases["invalid_findings"].as_array().unwrap() {
            assert!(parse_finding(value).is_err(), "{value}");
        }
    }

    #[test]
    fn a_string_finding_lifts_to_the_whole_task() {
        let cases = cases();
        for row in cases["legacy_lift"].as_array().unwrap() {
            let lifted = lift_legacy(row["text"].as_str().unwrap()).unwrap();
            assert_eq!(serde_json::to_value(&lifted).unwrap(), row["finding"]);
            assert_eq!(parse_finding(&row["finding"]).unwrap(), lifted);
        }
        assert_eq!(lift_legacy("  ").unwrap_err().code, FINDING_INVALID);
    }

    #[test]
    fn changed_files_are_the_repair_scope_and_a_bad_path_makes_it_unknown() {
        let map = |pairs: &[(&str, &str)]| -> std::collections::BTreeMap<String, String> {
            pairs.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect()
        };
        let before = map(&[("a.py", "1"), ("b.py", "1"), ("gone.py", "1")]);
        let after = map(&[("a.py", "2"), ("b.py", "1"), ("new.py", "1")]);
        let file = |p: &str| FindingScope::File { path: p.into() };
        assert_eq!(changed_file_scopes(&before, &after), vec![file("a.py"), file("gone.py"), file("new.py")]);
        assert!(changed_file_scopes(&before, &before).is_empty());
        assert!(changed_file_scopes(&before, &map(&[("../x.py", "1")])).is_empty());
    }

    #[test]
    fn a_repair_reopens_only_the_seats_whose_findings_it_meets() {
        let cases = cases();
        for row in cases["reopen"].as_array().unwrap() {
            let findings: Vec<SeatFinding> =
                serde_json::from_value(row["findings"].clone()).unwrap();
            let repair: Vec<FindingScope> = row["repair"].as_array().unwrap().iter().map(scope).collect();
            let expected: BTreeSet<String> =
                serde_json::from_value(row["reopened"].clone()).unwrap();
            assert_eq!(reopened_seats(&findings, &repair), expected, "{row}");
        }
    }

    #[test]
    fn finding_adjudication_replays_both_bound_digests() {
        let cases: Value = serde_json::from_str(include_str!(
            "../../../../../omega_engine_woland/config/teamwork_finding_adjudication_cases_v1.json"
        )).unwrap();
        let binding: ProbeBinding = serde_json::from_value(cases["binding"].clone()).unwrap();
        let rows = cases["adjudicate"].as_array().unwrap();
        assert_eq!(rows.len(), 20);
        for row in rows {
            let finding = SeatFinding { seat: "yeshua".into(), scope: serde_json::from_value(row["scope"].clone()).unwrap() };
            let probes: Vec<HostTestProbe> = serde_json::from_value(row["probes"].clone()).unwrap();
            assert_eq!(serde_json::to_value(adjudicate(&finding, &probes, &binding)).unwrap(), row["expected"], "{row}");
        }
    }

    #[test]
    fn finding_adjudication_rejects_invalid_probe_and_reply_fields() {
        let p = serde_json::json!({"action_id":"p", "test":"t", "outcome":"PASSED", "executed":1, "exit_status":0, "artifact_digest":"A", "invocation_digest":"I"});
        for bad in [serde_json::json!({"extra":1}), serde_json::json!({"outcome":"UNKNOWN"}), serde_json::json!({"executed":-1})] {
            let mut candidate = p.clone();
            candidate.as_object_mut().unwrap().extend(bad.as_object().unwrap().clone());
            assert!(serde_json::from_value::<HostTestProbe>(candidate).is_err());
        }
        assert!(parse_finding(&serde_json::json!({"claim":"x", "scope":{"kind":"task"}, "status":"REFUTED"})).is_err());
    }

    #[test]
    fn finding_adjudication_outcome_grid_is_exact() {
        let outcomes = [ProbeOutcome::Passed, ProbeOutcome::Failed, ProbeOutcome::Skipped, ProbeOutcome::ExpectedFailure, ProbeOutcome::UnexpectedPass, ProbeOutcome::CollectionError, ProbeOutcome::NotFound, ProbeOutcome::Interrupted, ProbeOutcome::InternalError];
        let finding = SeatFinding { seat: "yeshua".into(), scope: FindingScope::Test { test: "t".into() } };
        let binding = ProbeBinding { artifact_digest: "A".into(), invocation_digest: "I".into() };
        for outcome in outcomes {
            for exit_status in 0..=5 {
                for executed in 0..=2 {
                    let p = HostTestProbe { action_id:"p".into(), test:"t".into(), outcome, executed, exit_status, artifact_digest:"A".into(), invocation_digest:"I".into() };
                    let settled = !matches!(adjudicate(&finding, &[p], &binding), FindingAdjudication::Open { .. });
                    assert_eq!(settled, matches!((outcome, executed, exit_status), (ProbeOutcome::Passed, 1, 0) | (ProbeOutcome::Failed, 1, 1)));
                }
            }
        }
    }

    #[test]
    fn finding_adjudication_refuses_blank_host_constructed_bindings() {
        let finding = SeatFinding { seat: "yeshua".into(), scope: FindingScope::Test { test: "t".into() } };
        let probe = HostTestProbe { action_id: "p".into(), test: "t".into(), outcome: ProbeOutcome::Passed, executed: 1, exit_status: 0, artifact_digest: "".into(), invocation_digest: "".into() };
        let binding = ProbeBinding { artifact_digest: "".into(), invocation_digest: "".into() };
        assert_eq!(adjudicate(&finding, &[probe], &binding), FindingAdjudication::Open { reason: OpenReason::InconsistentProbe });
        let probe = HostTestProbe { action_id: " ".into(), test: "t".into(), outcome: ProbeOutcome::Failed, executed: 1, exit_status: 1, artifact_digest: "A".into(), invocation_digest: "I".into() };
        let binding = ProbeBinding { artifact_digest: "A".into(), invocation_digest: "I".into() };
        assert_eq!(adjudicate(&finding, &[probe], &binding), FindingAdjudication::Open { reason: OpenReason::InconsistentProbe });
    }

    #[test]
    fn finding_adjudication_frontier_preserves_open_and_reproduced_findings() {
        let finding = |seat: &str| SeatFinding { seat: seat.into(), scope: FindingScope::Task {} };
        let record = vec![
            AdjudicatedFinding { finding: finding("yeshua"), adjudication: FindingAdjudication::Reproduced { probe_action_id: "p".into() } },
            AdjudicatedFinding { finding: finding("master"), adjudication: FindingAdjudication::Refuted { probe_action_id: "p".into() } },
            AdjudicatedFinding { finding: finding("woland"), adjudication: FindingAdjudication::Open { reason: OpenReason::NoProbe } },
        ];
        let seats: Vec<&str> = frontier(&record).iter().map(|item| item.seat.as_str()).collect();
        assert_eq!(seats, ["yeshua", "woland"]);
        assert_eq!(record.len(), 3);
        assert_eq!(reopened_seats(&frontier(&record).into_iter().cloned().collect::<Vec<_>>(), &[]), BTreeSet::from(["yeshua".into(), "woland".into()]));
    }

}
