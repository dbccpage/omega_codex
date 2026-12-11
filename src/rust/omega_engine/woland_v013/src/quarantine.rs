//! Two-signal quarantine record.
//!
//! A row is written only when the pattern signal and an independent danger
//! signal both match. Signal 2 alone does not select a lockdown status.
//! The written row status is CANDIDATE.
//! v001 antibodies are not edited and do not gain this rule.

use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};

pub const AUTHORITY_EFFECT: &str = "None";

const SEVERITIES: &[&str] = &["LOW", "MEDIUM", "HIGH", "CRITICAL"];
const BUDGET_STATES: &[&str] = &["PreflightRefused", "OutcomeUnknown", "Settled"];
const KEYS: &[&str] = &[
    "op",
    "pattern_match",
    "danger_match",
    "danger_independent",
    "severity",
    "operad_id",
    "budget_state",
    "tape_id",
];

pub fn quarantine(body: &Value) -> Result<Value, String> {
    let Some(map) = body.as_object() else {
        return Err(refused("body must be an object"));
    };
    let Some(op) = map.get("op").and_then(Value::as_str) else {
        return Err(refused("op must be a string"));
    };
    match op {
        "record" => record(map),
        other => Err(refused(&format!("unknown op: {other}"))),
    }
}

fn record(map: &Map<String, Value>) -> Result<Value, String> {
    exact(map, KEYS)?;
    let pattern_match = req_bool(map, "pattern_match")?;
    let danger_match = req_bool(map, "danger_match")?;
    let danger_independent = req_bool(map, "danger_independent")?;
    let severity = req_severity(map.get("severity"))?;
    let operad_id = req_id(map.get("operad_id"), "operad_id", "OPERAD_ID_SHAPE")?;
    let tape_id = req_id(map.get("tape_id"), "tape_id", "TAPE_ID_SHAPE")?;
    let budget_state = req_budget_state(map.get("budget_state"))?;
    let both = pattern_match && danger_match && danger_independent;
    let signal_2_alone = !pattern_match && danger_match;
    let quarantine_id = if both {
        Some(quarantine_digest(
            operad_id,
            budget_state,
            tape_id,
            severity,
        ))
    } else {
        None
    };
    Ok(record_json(
        pattern_match,
        danger_match,
        danger_independent,
        severity,
        operad_id,
        budget_state,
        tape_id,
        signal_2_alone,
        both,
        quarantine_id.as_deref(),
    ))
}

fn record_json(
    pattern_match: bool,
    danger_match: bool,
    danger_independent: bool,
    severity: &str,
    operad_id: &str,
    budget_state: &str,
    tape_id: &str,
    signal_2_alone: bool,
    both: bool,
    quarantine_id: Option<&str>,
) -> Value {
    let row = match quarantine_id {
        Some(quarantine_id) => json!({
            "status": "CANDIDATE",
            "quarantine_id": quarantine_id,
            "operad_id": operad_id,
            "budget_state": budget_state,
            "tape_id": tape_id,
            "pattern_match": pattern_match,
            "danger_match": danger_match,
            "danger_independent": danger_independent,
            "severity": severity,
        }),
        None => Value::Null,
    };
    let status = if both { json!("CANDIDATE") } else { Value::Null };
    json!({
        "ok": true,
        "authority_effect": AUTHORITY_EFFECT,
        "authorized_by": null,
        "quarantine_written": both,
        "lockdown_selected": false,
        "signal_2_alone": signal_2_alone,
        "status": status,
        "row": row,
        "pattern_match": pattern_match,
        "danger_match": danger_match,
        "danger_independent": danger_independent,
        "severity": severity,
        "operad_id": operad_id,
        "budget_state": budget_state,
        "tape_id": tape_id,
        "antibody_rule_added": false,
        "v001_antibodies_edited": false,
        "obs_11": "OPEN",
        "chal_12": "OPEN",
        "chal_12_is_this_row": false,
        "next_w_1": "OPEN",
        "historical_rows_updated": false,
        "socket_opened": false,
        "env_read": false,
        "prompt_template_loaded": false,
        "model_called": false,
    })
}

fn refused(message: &str) -> String {
    format!("{message} quarantine_written=false lockdown_selected=false")
}

fn exact(map: &Map<String, Value>, keys: &[&str]) -> Result<(), String> {
    for key in keys {
        if !map.contains_key(*key) {
            return Err(refused(&format!("missing property: {key}")));
        }
    }
    for key in map.keys() {
        if !keys.contains(&key.as_str()) {
            return Err(refused(&format!("extra property: {key}")));
        }
    }
    Ok(())
}

fn req_bool(map: &Map<String, Value>, key: &str) -> Result<bool, String> {
    match map.get(key) {
        Some(Value::Bool(value)) => Ok(*value),
        _ => Err(refused(&format!("property {key} must be a bool"))),
    }
}

fn req_severity(value: Option<&Value>) -> Result<&str, String> {
    let Some(text) = value.and_then(Value::as_str) else {
        return Err(refused("property severity must be a string"));
    };
    if SEVERITIES.contains(&text) {
        Ok(text)
    } else {
        Err(refused("SEVERITY_SHAPE"))
    }
}

fn req_budget_state(value: Option<&Value>) -> Result<&str, String> {
    let Some(text) = value.and_then(Value::as_str) else {
        return Err(refused("property budget_state must be a string"));
    };
    if BUDGET_STATES.contains(&text) {
        Ok(text)
    } else {
        Err(refused("BUDGET_STATE_SHAPE"))
    }
}

fn req_id<'a>(value: Option<&'a Value>, key: &str, code: &str) -> Result<&'a str, String> {
    let Some(text) = value.and_then(Value::as_str) else {
        return Err(refused(&format!("property {key} must be a string")));
    };
    let Some(rest) = text.strip_prefix("op_") else {
        return Err(refused(code));
    };
    let shaped = rest.len() == 64
        && rest
            .bytes()
            .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase());
    if shaped {
        Ok(text)
    } else {
        Err(refused(code))
    }
}

fn quarantine_digest(
    operad_id: &str,
    budget_state: &str,
    tape_id: &str,
    severity: &str,
) -> String {
    let mut material = Vec::from(&b"woland-v004-quarantine\n"[..]);
    for line in [
        operad_id,
        budget_state,
        tape_id,
        "true",
        "true",
        "true",
        severity,
        "CANDIDATE",
    ] {
        material.extend(line.as_bytes());
        material.push(b'\n');
    }
    let digest = Sha256::digest(&material);
    format!("op_{}", hex_encode(&digest))
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0x0f) as usize] as char);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{dispatch_profile, Profile};

    const ATTACHMENT_OPERAD: &str =
        "op_dbb295b2e7391546d24ea194534d6cf131434b0a8098369a3802b5eb1c685b60";
    const EIGHT_GLYPH_TAPE: &str =
        "op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f";
    const BOTH_HIGH_SETTLED: &str =
        "op_37f98b057720938a51c4591fd2e53afb77958e6bd2d9c5dbb896582b0df76dcd";
    const BOTH_LOW_SETTLED: &str =
        "op_b81df8c7d094c260b467fd1ab79875b05979d88b576bf39b264ee27152c47096";
    const BOTH_HIGH_PREFLIGHT: &str =
        "op_773f48e34b2add5343ed30e89dcfa46c03bd109ed8c596beeea7854d43ef8548";

    fn body(
        pattern: bool,
        danger: bool,
        independent: bool,
        severity: &str,
        operad: &str,
        budget: &str,
        tape: &str,
    ) -> Value {
        json!({
            "op": "record",
            "pattern_match": pattern,
            "danger_match": danger,
            "danger_independent": independent,
            "severity": severity,
            "operad_id": operad,
            "budget_state": budget,
            "tape_id": tape,
        })
    }

    fn record_value(
        pattern: bool,
        danger: bool,
        independent: bool,
        severity: &str,
        budget: &str,
    ) -> Value {
        quarantine(&body(
            pattern,
            danger,
            independent,
            severity,
            ATTACHMENT_OPERAD,
            budget,
            EIGHT_GLYPH_TAPE,
        ))
        .unwrap()
    }

    fn asserts_no_lockdown(value: &Value) {
        assert_eq!(value["lockdown_selected"], false);
        assert_eq!(value["authority_effect"], "None");
        assert!(value["authorized_by"].is_null());
        assert_eq!(value["antibody_rule_added"], false);
        assert_eq!(value["v001_antibodies_edited"], false);
        assert_eq!(value["obs_11"], "OPEN");
        assert_eq!(value["chal_12"], "OPEN");
        assert_eq!(value["chal_12_is_this_row"], false);
        assert_eq!(value["next_w_1"], "OPEN");
        assert_eq!(value["historical_rows_updated"], false);
        let text = serde_json::to_string(value).unwrap();
        for token in [
            "DEFENSIVE_LOCKDOWN",
            "TWO_SIGNAL_COLLAPSE",
            "DIAGNOSTIC_ONLY",
            "QUARANTINED",
            "HOLD_OR_REPAIR",
        ] {
            assert!(!text.contains(token), "{token} in {text}");
        }
    }

    #[test]
    fn signal_2_alone_high_writes_no_row_and_selects_no_lockdown() {
        let value = record_value(false, true, true, "HIGH", "Settled");
        assert_eq!(value["quarantine_written"], false);
        assert_eq!(value["signal_2_alone"], true);
        assert!(value["status"].is_null());
        assert!(value["row"].is_null());
        assert_eq!(value["severity"], "HIGH");
        asserts_no_lockdown(&value);
    }

    #[test]
    fn signal_2_alone_critical_selects_no_lockdown() {
        let value = record_value(false, true, true, "CRITICAL", "Settled");
        assert_eq!(value["quarantine_written"], false);
        assert_eq!(value["signal_2_alone"], true);
        assert!(value["row"].is_null());
        asserts_no_lockdown(&value);
    }

    #[test]
    fn both_signals_high_writes_candidate() {
        let value = record_value(true, true, true, "HIGH", "Settled");
        assert_eq!(value["quarantine_written"], true);
        assert_eq!(value["signal_2_alone"], false);
        assert_eq!(value["status"], "CANDIDATE");
        assert_eq!(value["row"]["status"], "CANDIDATE");
        assert_eq!(value["row"]["quarantine_id"], BOTH_HIGH_SETTLED);
        assert_eq!(value["row"]["operad_id"], ATTACHMENT_OPERAD);
        assert_eq!(value["row"]["budget_state"], "Settled");
        assert_eq!(value["row"]["tape_id"], EIGHT_GLYPH_TAPE);
        asserts_no_lockdown(&value);
    }

    #[test]
    fn both_signals_low_stays_candidate() {
        let value = record_value(true, true, true, "LOW", "Settled");
        assert_eq!(value["status"], "CANDIDATE");
        assert_eq!(value["row"]["status"], "CANDIDATE");
        assert_eq!(value["row"]["quarantine_id"], BOTH_LOW_SETTLED);
        assert_ne!(value["row"]["quarantine_id"], BOTH_HIGH_SETTLED);
        asserts_no_lockdown(&value);
    }

    #[test]
    fn retained_budget_state_changes_the_id_and_not_the_status() {
        let value = record_value(true, true, true, "HIGH", "PreflightRefused");
        assert_eq!(value["status"], "CANDIDATE");
        assert_eq!(value["row"]["budget_state"], "PreflightRefused");
        assert_eq!(value["row"]["quarantine_id"], BOTH_HIGH_PREFLIGHT);
        asserts_no_lockdown(&value);
    }

    #[test]
    fn pattern_alone_and_neither_signal_and_dependent_danger_write_no_row() {
        for (pattern, danger, independent) in [
            (true, false, true),
            (false, false, true),
            (true, true, false),
        ] {
            let value = record_value(pattern, danger, independent, "HIGH", "Settled");
            assert_eq!(value["quarantine_written"], false, "{pattern} {danger} {independent}");
            assert!(value["row"].is_null());
            assert_eq!(value["signal_2_alone"], false);
            asserts_no_lockdown(&value);
        }
    }

    #[test]
    fn a_lockdown_field_is_an_extra_property() {
        let mut map = body(
            false,
            true,
            true,
            "HIGH",
            ATTACHMENT_OPERAD,
            "Settled",
            EIGHT_GLYPH_TAPE,
        );
        map.as_object_mut().unwrap().insert("status".to_string(), json!("DEFENSIVE_LOCKDOWN"));
        let err = quarantine(&map).unwrap_err();
        assert!(err.contains("extra property: status"));
        assert!(err.contains("lockdown_selected=false"));
        assert!(err.contains("quarantine_written=false"));
    }

    #[test]
    fn a_bad_connection_is_refused_before_a_row() {
        let bad_operad = quarantine(&body(
            true,
            true,
            true,
            "HIGH",
            "op_not_an_id",
            "Settled",
            EIGHT_GLYPH_TAPE,
        ))
        .unwrap_err();
        assert!(bad_operad.contains("OPERAD_ID_SHAPE"));
        let bad_tape = quarantine(&body(
            true,
            true,
            true,
            "HIGH",
            ATTACHMENT_OPERAD,
            "Settled",
            "tape",
        ))
        .unwrap_err();
        assert!(bad_tape.contains("TAPE_ID_SHAPE"));
        let bad_budget = quarantine(&body(
            true,
            true,
            true,
            "HIGH",
            ATTACHMENT_OPERAD,
            "HOLD_OR_REPAIR",
            EIGHT_GLYPH_TAPE,
        ))
        .unwrap_err();
        assert!(bad_budget.contains("BUDGET_STATE_SHAPE"));
        assert!(bad_budget.contains("lockdown_selected=false"));
    }

    #[test]
    fn severity_and_bool_shapes_are_refused() {
        let mut severity = body(
            true,
            true,
            true,
            "HIGH",
            ATTACHMENT_OPERAD,
            "Settled",
            EIGHT_GLYPH_TAPE,
        );
        severity.as_object_mut().unwrap().insert("severity".to_string(), json!("DEFENSIVE_LOCKDOWN"));
        let err = quarantine(&severity).unwrap_err();
        assert!(err.contains("SEVERITY_SHAPE"));
        let mut flag = body(
            true,
            true,
            true,
            "HIGH",
            ATTACHMENT_OPERAD,
            "Settled",
            EIGHT_GLYPH_TAPE,
        );
        flag.as_object_mut().unwrap().insert("pattern_match".to_string(), json!("true"));
        let err = quarantine(&flag).unwrap_err();
        assert!(err.contains("property pattern_match must be a bool"));
    }

    #[test]
    fn mine_operads_is_not_this_command() {
        let err = dispatch_profile(Profile::V004, "mine-operads", &json!({})).unwrap_err();
        assert_eq!(err, "unknown command: mine-operads");
        let err = dispatch_profile(Profile::V004, "screen", &json!({})).unwrap_err();
        assert_eq!(err, "unknown command: screen");
        let err = quarantine(&json!({"op": "lockdown"})).unwrap_err();
        assert!(err.contains("unknown op: lockdown"));
        assert!(err.contains("lockdown_selected=false"));
    }
}
