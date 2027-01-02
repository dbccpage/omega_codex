//! OEOS harness-event chain verifier: the one owner of `omega.oeos.harness-event.v1`.
//!
//! This is the Rust port of the live Python task lifecycle in
//! `omega_engine_operating_system/domain/task.py`: its eleven states, its
//! `ALLOWED_TRANSITIONS` table (same-state events are always permitted, as in
//! Python's `record`), the event digest
//! (`sha256(schema ‖ 0x00 ‖ canonical JSON)`), the per-event field checks of
//! `HarnessEventV1.from_canonical` and `__post_init__`, and `verify_event_chain`.
//! Refusal codes and messages are Python's, so the two sides can be compared
//! byte for byte.
//!
//! The verifier compares and recomputes digests; it decides nothing about the
//! task's work. AuthorityEffect: None.

use std::collections::BTreeMap;

use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};

pub const SCHEMA_HARNESS_EVENT: &str = "omega.oeos.harness-event.v1";
pub const SCHEMA_EVENT_CHAIN_VERDICT: &str = "omega.oeos.event-chain-verdict.v1";
pub const GENESIS_EVENT_DIGEST: &str =
    "sha256:0000000000000000000000000000000000000000000000000000000000000000";

/// The eleven task states of `TaskStateV1`, in Python's declaration order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TaskStateV1 {
    Submitted,
    Queued,
    Preflight,
    Running,
    NeedsInput,
    Verifying,
    Completed,
    Refused,
    Failed,
    Cancelled,
    StatusUnknown,
}

use TaskStateV1::*;

pub const ALL_STATES: [TaskStateV1; 11] = [
    Submitted,
    Queued,
    Preflight,
    Running,
    NeedsInput,
    Verifying,
    Completed,
    Refused,
    Failed,
    Cancelled,
    StatusUnknown,
];

impl TaskStateV1 {
    pub fn as_str(self) -> &'static str {
        match self {
            Submitted => "SUBMITTED",
            Queued => "QUEUED",
            Preflight => "PREFLIGHT",
            Running => "RUNNING",
            NeedsInput => "NEEDS_INPUT",
            Verifying => "VERIFYING",
            Completed => "COMPLETED",
            Refused => "REFUSED",
            Failed => "FAILED",
            Cancelled => "CANCELLED",
            StatusUnknown => "STATUS_UNKNOWN",
        }
    }

    pub fn parse(name: &str) -> Option<Self> {
        ALL_STATES.into_iter().find(|s| s.as_str() == name)
    }

    pub fn is_terminal(self) -> bool {
        matches!(self, Completed | Refused | Failed | Cancelled)
    }

    /// Python's `ALLOWED_TRANSITIONS[self]`.
    pub fn allowed_targets(self) -> &'static [TaskStateV1] {
        match self {
            Submitted => &[Queued, Refused, Cancelled],
            Queued => &[Preflight, Refused, Failed, Cancelled],
            Preflight => &[
                Running,
                NeedsInput,
                Refused,
                Failed,
                Cancelled,
                StatusUnknown,
            ],
            Running => &[
                NeedsInput,
                Verifying,
                Refused,
                Failed,
                Cancelled,
                StatusUnknown,
            ],
            NeedsInput => &[Queued, Refused, Failed, Cancelled],
            Verifying => &[Completed, Refused, Failed, Cancelled, StatusUnknown],
            StatusUnknown => &[Queued, Verifying, Failed, Cancelled],
            Completed | Refused | Failed | Cancelled => &[],
        }
    }
}

/// A typed refusal with Python's `TaskInvariantError` code and message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChainRefusal {
    pub code: &'static str,
    pub message: String,
    /// Zero-based index of the offending event, when one is named.
    pub index: Option<usize>,
}

fn refuse(code: &'static str, message: impl Into<String>) -> ChainRefusal {
    ChainRefusal {
        code,
        message: message.into(),
        index: None,
    }
}

/// One event after the field checks of `from_canonical` and `__post_init__`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HarnessEvent {
    pub task_id: String,
    pub sequence: u64,
    pub event_type: String,
    pub from_state: Option<TaskStateV1>,
    pub to_state: TaskStateV1,
    pub occurred_at_utc: String,
    pub payload_digest: String,
    pub previous_event_digest: String,
    pub event_digest: String,
}

const EVENT_FIELDS: [&str; 11] = [
    "authority_effect",
    "event_digest",
    "event_type",
    "from_state",
    "occurred_at_utc",
    "payload_digest",
    "previous_event_digest",
    "schema",
    "sequence",
    "task_id",
    "to_state",
];

/// `[A-Za-z0-9][A-Za-z0-9._:-]{0,127}`
fn is_identifier(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty()
        && b.len() <= 128
        && b[0].is_ascii_alphanumeric()
        && b[1..]
            .iter()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_' | b':' | b'-'))
}

/// `sha256:[0-9a-f]{64}`
fn is_digest(s: &str) -> bool {
    s.strip_prefix("sha256:")
        .is_some_and(|h| h.len() == 64 && h.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')))
}

fn digits(b: &[u8]) -> Option<u32> {
    b.iter().try_fold(0u32, |acc, c| {
        c.is_ascii_digit().then(|| acc * 10 + u32::from(c - b'0'))
    })
}

fn is_leap(year: u32) -> bool {
    (year % 4 == 0 && year % 100 != 0) || year % 400 == 0
}

/// Python's `_TIMESTAMP` pattern; `None` when the shape differs.
fn timestamp_shape(s: &str) -> Option<[u32; 6]> {
    let b = s.as_bytes();
    let shape = b.len() == 27
        && b[4] == b'-'
        && b[7] == b'-'
        && b[10] == b'T'
        && b[13] == b':'
        && b[16] == b':'
        && b[19] == b'.'
        && b[26] == b'Z';
    if !shape || digits(&b[20..26]).is_none() {
        return None;
    }
    Some([
        digits(&b[0..4])?,
        digits(&b[5..7])?,
        digits(&b[8..10])?,
        digits(&b[11..13])?,
        digits(&b[14..16])?,
        digits(&b[17..19])?,
    ])
}

/// Python's `_require_timestamp`: the pattern, then `datetime.fromisoformat`.
fn check_timestamp(value: &Value) -> Result<String, ChainRefusal> {
    let shape_err = || refuse("INVALID_TIMESTAMP", "occurred_at_utc must be canonical UTC");
    let s = value.as_str().ok_or_else(shape_err)?;
    let [year, month, day, hour, minute, second] = timestamp_shape(s).ok_or_else(shape_err)?;
    let month_days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if is_leap(year) => 29,
        2 => 28,
        _ => 0,
    };
    let valid =
        year >= 1 && (1..=month_days).contains(&day) && hour < 24 && minute < 60 && second < 60;
    if valid {
        Ok(s.to_owned())
    } else {
        Err(refuse("INVALID_TIMESTAMP", "occurred_at_utc is invalid"))
    }
}

fn check_str(value: &Value, field: &str, ok: fn(&str) -> bool) -> Result<String, ChainRefusal> {
    match value.as_str() {
        Some(s) if ok(s) => Ok(s.to_owned()),
        _ => Err(refuse(
            "INVALID_FIELD",
            format!("{field} has an invalid value"),
        )),
    }
}

fn parse_state(value: &Value) -> Result<TaskStateV1, ChainRefusal> {
    value
        .as_str()
        .and_then(TaskStateV1::parse)
        .ok_or_else(|| refuse("INVALID_EVENT_STATE", "event state differs"))
}

/// `digest_payload(schema, fields)`: SHA-256 over schema, a zero byte and the
/// sorted-key compact JSON of the ten digest fields.
pub fn event_digest(event: &HarnessEvent) -> String {
    let mut fields: BTreeMap<&str, Value> = BTreeMap::new();
    fields.insert("authority_effect", json!("None"));
    fields.insert("event_type", json!(event.event_type));
    fields.insert(
        "from_state",
        event.from_state.map_or(Value::Null, |s| json!(s.as_str())),
    );
    fields.insert("occurred_at_utc", json!(event.occurred_at_utc));
    fields.insert("payload_digest", json!(event.payload_digest));
    fields.insert("previous_event_digest", json!(event.previous_event_digest));
    fields.insert("schema", json!(SCHEMA_HARNESS_EVENT));
    fields.insert("sequence", json!(event.sequence));
    fields.insert("task_id", json!(event.task_id));
    fields.insert("to_state", json!(event.to_state.as_str()));
    // A BTreeMap serializes in key order whatever serde_json features are on.
    let canonical = serde_json::to_string(&fields).unwrap_or_default();
    let mut hasher = Sha256::new();
    hasher.update(SCHEMA_HARNESS_EVENT.as_bytes());
    hasher.update([0u8]);
    hasher.update(canonical.as_bytes());
    format!("sha256:{}", hex::encode(hasher.finalize()))
}

/// Parse one canonical event in Python's check order.
pub fn parse_event(value: &Value) -> Result<HarnessEvent, ChainRefusal> {
    let map = value
        .as_object()
        .filter(|m| {
            m.len() == EVENT_FIELDS.len() && EVENT_FIELDS.iter().all(|k| m.contains_key(*k))
        })
        .ok_or_else(|| refuse("INVALID_EVENT", "event fields differ"))?;
    let from_state = match &map["from_state"] {
        Value::Null => None,
        other => Some(parse_state(other)?),
    };
    let to_state = parse_state(&map["to_state"])?;
    if map["schema"] != json!(SCHEMA_HARNESS_EVENT) || map["authority_effect"] != json!("None") {
        return Err(refuse(
            "SCHEMA_MISMATCH",
            "event schema or authority differs",
        ));
    }
    let task_id = check_str(&map["task_id"], "task_id", is_identifier)?;
    let sequence = map["sequence"]
        .as_u64()
        .filter(|n| (1..=1_000_000_000).contains(n))
        .ok_or_else(|| {
            refuse(
                "INVALID_FIELD",
                "sequence must be an exact integer in [1, 1000000000]",
            )
        })?;
    let event_type = check_str(&map["event_type"], "event_type", is_identifier)?;
    let occurred_at_utc = check_timestamp(&map["occurred_at_utc"])?;
    let payload_digest = check_str(&map["payload_digest"], "payload_digest", is_digest)?;
    let previous_event_digest = check_str(
        &map["previous_event_digest"],
        "previous_event_digest",
        is_digest,
    )?;
    let event_digest_value = check_str(&map["event_digest"], "event_digest", is_digest)?;
    let event = HarnessEvent {
        task_id,
        sequence,
        event_type,
        from_state,
        to_state,
        occurred_at_utc,
        payload_digest,
        previous_event_digest,
        event_digest: event_digest_value,
    };
    if event.event_digest != event_digest(&event) {
        return Err(refuse(
            "EVENT_DIGEST_MISMATCH",
            "event digest does not replay",
        ));
    }
    Ok(event)
}

/// The verdict on a complete chain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChainVerdict {
    pub state: TaskStateV1,
    pub event_count: usize,
    pub chain_tip: String,
}

/// Python's `verify_event_chain` over already-parsed events.
pub fn verify_events(events: &[HarnessEvent]) -> Result<ChainVerdict, ChainRefusal> {
    let Some(first) = events.first() else {
        return Err(refuse(
            "EMPTY_EVENT_CHAIN",
            "at least one event is required",
        ));
    };
    let mut expected_previous = GENESIS_EVENT_DIGEST.to_owned();
    let mut state: Option<TaskStateV1> = None;
    for (index, event) in events.iter().enumerate() {
        let at = |r: ChainRefusal| ChainRefusal {
            index: Some(index),
            ..r
        };
        let expected_sequence = index as u64 + 1;
        if event.task_id != first.task_id || event.sequence != expected_sequence {
            return Err(at(refuse(
                "EVENT_SEQUENCE_MISMATCH",
                "event stream identity differs",
            )));
        }
        if event.previous_event_digest != expected_previous {
            return Err(at(refuse("EVENT_CHAIN_BROKEN", "previous digest differs")));
        }
        if event.event_digest != event_digest(event) {
            return Err(at(refuse("EVENT_DIGEST_MISMATCH", "event digest differs")));
        }
        if index == 0 {
            if event.event_type != "TASK_SUBMITTED"
                || event.from_state.is_some()
                || event.to_state != Submitted
            {
                return Err(at(refuse(
                    "INVALID_INITIAL_EVENT",
                    "first event must submit",
                )));
            }
        } else {
            if event.from_state != state {
                return Err(at(refuse(
                    "EVENT_STATE_CHAIN_BROKEN",
                    "event state link differs",
                )));
            }
            if let Some(from) = event.from_state {
                if from != event.to_state && !from.allowed_targets().contains(&event.to_state) {
                    return Err(at(refuse(
                        "ILLEGAL_TASK_TRANSITION",
                        "event transition is not allowed",
                    )));
                }
            }
        }
        state = Some(event.to_state);
        expected_previous = event.event_digest.clone();
    }
    let state = state.ok_or_else(|| {
        refuse(
            "INVALID_TASK_EVENT_LOG",
            "task event log yielded no valid terminal state",
        )
    })?;
    Ok(ChainVerdict {
        state,
        event_count: events.len(),
        chain_tip: expected_previous,
    })
}

/// Parse every event (in order, first refusal wins), then verify the chain.
pub fn verify_event_chain(values: &[Value]) -> Result<ChainVerdict, ChainRefusal> {
    let mut events = Vec::with_capacity(values.len());
    for (index, value) in values.iter().enumerate() {
        events.push(parse_event(value).map_err(|r| ChainRefusal {
            index: Some(index),
            ..r
        })?);
    }
    verify_events(&events)
}

/// Wire form for the host action `oeos_verify_event_chain`.
///
/// Payload `{"events": [...]}`. Answer `{"ok": {...verdict}}` or
/// `{"error": {"code", "message", "index"}}`; a refusal is a decided result.
pub fn verify_wire(payload: &Value) -> Value {
    let Some(events) = payload.get("events").and_then(Value::as_array) else {
        return json!({"error": {"code": "EMPTY_EVENT_CHAIN", "message": "events must be a list", "index": null}});
    };
    match verify_event_chain(events) {
        Ok(v) => json!({"ok": {
            "schema": SCHEMA_EVENT_CHAIN_VERDICT,
            "state": v.state.as_str(),
            "terminal": v.state.is_terminal(),
            "event_count": v.event_count,
            "chain_tip": v.chain_tip,
            "authority_effect": "None",
        }}),
        Err(r) => json!({"error": {"code": r.code, "message": r.message, "index": r.index}}),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make(
        seq: u64,
        from: Option<TaskStateV1>,
        to: TaskStateV1,
        prev: &str,
        kind: &str,
    ) -> HarnessEvent {
        let mut e = HarnessEvent {
            task_id: "task-1".into(),
            sequence: seq,
            event_type: kind.into(),
            from_state: from,
            to_state: to,
            occurred_at_utc: "2026-11-09T03:00:00.000000Z".into(),
            payload_digest: format!("sha256:{}", "1".repeat(64)),
            previous_event_digest: prev.into(),
            event_digest: String::new(),
        };
        e.event_digest = event_digest(&e);
        e
    }

    fn chain(states: &[TaskStateV1]) -> Vec<HarnessEvent> {
        let mut out = vec![make(
            1,
            None,
            Submitted,
            GENESIS_EVENT_DIGEST,
            "TASK_SUBMITTED",
        )];
        for (i, s) in states.iter().enumerate() {
            let prev = out[i].event_digest.clone();
            let from = out[i].to_state;
            out.push(make(
                i as u64 + 2,
                Some(from),
                *s,
                &prev,
                "TASK_STATE_CHANGED",
            ));
        }
        out
    }

    #[test]
    fn happy_path_and_reentry_verify() {
        let v = verify_events(&chain(&[Queued, Preflight, Running, Verifying, Completed])).unwrap();
        assert_eq!(v.state, Completed);
        assert_eq!(v.event_count, 6);
        let v = verify_events(&chain(&[
            Queued,
            Preflight,
            NeedsInput,
            Queued,
            Preflight,
            StatusUnknown,
            Verifying,
            Completed,
        ]))
        .unwrap();
        assert_eq!(v.state, Completed);
    }

    #[test]
    fn self_loop_is_allowed_even_after_terminal() {
        let v = verify_events(&chain(&[Refused, Refused])).unwrap();
        assert_eq!(v.state, Refused);
    }

    #[test]
    fn illegal_transition_and_terminal_exit_refused() {
        assert_eq!(
            verify_events(&chain(&[Running])).unwrap_err().code,
            "ILLEGAL_TASK_TRANSITION"
        );
        assert_eq!(
            verify_events(&chain(&[Completed])).unwrap_err().code,
            "ILLEGAL_TASK_TRANSITION"
        );
        assert_eq!(
            verify_events(&chain(&[Cancelled, Queued]))
                .unwrap_err()
                .code,
            "ILLEGAL_TASK_TRANSITION"
        );
    }

    #[test]
    fn table_matches_the_python_table_size() {
        let edges: usize = ALL_STATES.iter().map(|s| s.allowed_targets().len()).sum();
        assert_eq!(edges, 3 + 4 + 6 + 6 + 4 + 5 + 4);
    }

    #[test]
    fn timestamp_checks() {
        assert!(check_timestamp(&json!("2024-02-29T23:59:59.999999Z")).is_ok());
        for bad in [
            "2023-02-29T00:00:00.000000Z",
            "2026-13-01T00:00:00.000000Z",
            "0000-01-01T00:00:00.000000Z",
            "2026-01-01T24:00:00.000000Z",
            "2026-01-01T00:00:60.000000Z",
        ] {
            assert_eq!(
                check_timestamp(&json!(bad)).unwrap_err().code,
                "INVALID_TIMESTAMP",
                "{bad}"
            );
        }
        assert_eq!(
            check_timestamp(&json!("2026-01-01T00:00:00Z"))
                .unwrap_err()
                .message,
            "occurred_at_utc must be canonical UTC"
        );
    }
}
