//! Three budget states at integer spend 0.
//!
//! `PreflightRefused` spends 0 and releases the reservation.
//! `OutcomeUnknown` keeps the reservation and refuses a refund.
//! `Settled` records observed integer spend, which this version requires to be 0.
//! Paid dispatch stays off.

use serde_json::{json, Map, Number, Value};

pub const AUTHORITY_EFFECT: &str = "None";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BudgetRecord {
    pub state: &'static str,
    pub spend_microusd: i64,
    pub reserved_microusd: i64,
    pub reservation_released: bool,
}

pub fn preflight_refuse() -> BudgetRecord {
    BudgetRecord {
        state: "PreflightRefused",
        spend_microusd: 0,
        reserved_microusd: 0,
        reservation_released: true,
    }
}

pub fn outcome_unknown(reserved_microusd: i64) -> Result<BudgetRecord, String> {
    if reserved_microusd < 0 {
        return Err("reserved_microusd must be >= 0".to_string());
    }
    Ok(BudgetRecord {
        state: "OutcomeUnknown",
        spend_microusd: 0,
        reserved_microusd,
        reservation_released: false,
    })
}

pub fn settle(spend_microusd: i64) -> Result<BudgetRecord, String> {
    if spend_microusd != 0 {
        return Err("Settled spend must be integer 0".to_string());
    }
    Ok(BudgetRecord {
        state: "Settled",
        spend_microusd: 0,
        reserved_microusd: 0,
        reservation_released: true,
    })
}

pub fn refund(record: &BudgetRecord) -> &'static str {
    match record.state {
        "OutcomeUnknown" => "OUTCOME_UNKNOWN_NO_REFUND",
        _ => "REFUND_REFUSED",
    }
}

pub fn paid_dispatch() -> &'static str {
    "PAID_DISPATCH_OFF"
}

pub fn budget(body: &Value) -> Result<Value, String> {
    let map = object(body)?;
    let op = req_str(map, "op")?;
    match op {
        "preflight_refuse" => Ok(record_json(&preflight_refuse(), None)),
        "outcome_unknown" => {
            let reserved = require_i64(map, "reserved_microusd")?;
            Ok(record_json(&outcome_unknown(reserved)?, None))
        }
        "settle" => {
            let spend = require_i64(map, "spend_microusd")?;
            Ok(record_json(&settle(spend)?, None))
        }
        "refund" => {
            let record = record_from_body(map)?;
            Err(refund(&record).to_string())
        }
        "paid_dispatch" => Err(paid_dispatch().to_string()),
        "classify_panel" => classify_panel(map),
        _ => Err(format!("unknown budget op: {op}")),
    }
}

pub fn classify_panel(map: &Map<String, Value>) -> Result<Value, String> {
    let Some(Value::Array(rows)) = map.get("rows") else {
        return Err("rows must be an array".to_string());
    };
    let mut classified = Vec::with_capacity(rows.len());
    for row in rows {
        let row_map = object(row)?;
        classified.push(classify_row(row_map)?);
    }
    let mut preflight = 0_i64;
    let mut unknown = 0_i64;
    let mut settled = 0_i64;
    for row in &classified {
        match row.get("state").and_then(|value| value.as_str()) {
            Some("PreflightRefused") => preflight += 1,
            Some("OutcomeUnknown") => unknown += 1,
            Some("Settled") => settled += 1,
            _ => return Err("classified row is missing a budget state".to_string()),
        }
    }
    Ok(json!({
        "ok": true,
        "authority_effect": AUTHORITY_EFFECT,
        "authorized_by": Value::Null,
        "paid_dispatch": "off",
        "counts": {
            "PreflightRefused": preflight,
            "OutcomeUnknown": unknown,
            "Settled": settled,
        },
        "rows": classified,
    }))
}

fn classify_row(row: &Map<String, Value>) -> Result<Value, String> {
    let status = req_str(row, "status")?;
    let note = row.get("note").and_then(|value| value.as_str()).unwrap_or("");
    let http_missing = match row.get("http") {
        None | Some(Value::Null) => true,
        Some(Value::Number(number)) => {
            if number.is_f64() {
                return Err("http status must be an integer".to_string());
            }
            false
        }
        Some(_) => return Err("http status must be an integer or null".to_string()),
    };
    if status == "skip" || (http_missing && note.contains("no socket was opened")) {
        let mut record = record_json(&preflight_refuse(), Some(row));
        record["identity_assigned"] = json!(true);
        return Ok(record);
    }
    if status == "error" && http_missing && note.contains("timed out") {
        let record = outcome_unknown(0)?;
        let mut value = record_json(&record, Some(row));
        apply_timeout_identity(row, &mut value)?;
        value["refund_refused"] = json!(true);
        return Ok(value);
    }
    if matches!(status, "ok" | "http") {
        let code = match row.get("http") {
            Some(Value::Number(number)) => integer_number(number, "http")?,
            _ => return Err("observed call is missing an integer http status".to_string()),
        };
        let mut record = record_json(&settle(0)?, Some(row));
        record["observed_http"] = json!(code);
        record["identity_assigned"] = json!(true);
        return Ok(record);
    }
    Err(format!("unclassified status {status}"))
}

fn apply_timeout_identity(row: &Map<String, Value>, value: &mut Value) -> Result<(), String> {
    let source = row.get("identity_source").and_then(|item| item.as_str()).unwrap_or("");
    let provider = row.get("provider").and_then(|item| item.as_str()).unwrap_or("");
    let model = row.get("model").and_then(|item| item.as_str()).unwrap_or("");
    let ambiguous = source == "ambiguous" || (provider == "unknown" && model.is_empty());
    let Some(obj) = value.as_object_mut() else {
        return Err("budget record must be an object".to_string());
    };
    if ambiguous {
        obj.insert("provider".to_string(), json!("unknown"));
        obj.insert("model".to_string(), json!(""));
        obj.insert("identity_assigned".to_string(), json!(false));
        obj.insert("identity_source".to_string(), json!("ambiguous"));
        if let Some(candidates) = row.get("identity_candidates") {
            obj.insert("identity_candidates".to_string(), candidates.clone());
        }
        return Ok(());
    }
    if provider.is_empty() || model.is_empty() {
        return Err("timeout row has no stored identity and no ambiguity set".to_string());
    }
    obj.insert("provider".to_string(), json!(provider));
    obj.insert("model".to_string(), json!(model));
    obj.insert("identity_assigned".to_string(), json!(true));
    let kept = if source.is_empty() { "stored_row" } else { source };
    obj.insert("identity_source".to_string(), json!(kept));
    Ok(())
}

fn record_from_body(map: &Map<String, Value>) -> Result<BudgetRecord, String> {
    let state = req_str(map, "state")?;
    let reserved = require_i64(map, "reserved_microusd")?;
    match state {
        "OutcomeUnknown" => outcome_unknown(reserved),
        "PreflightRefused" => {
            if reserved != 0 {
                return Err("PreflightRefused holds no reservation".to_string());
            }
            Ok(preflight_refuse())
        }
        "Settled" => settle(0),
        _ => Err(format!("unknown budget state: {state}")),
    }
}

fn record_json(record: &BudgetRecord, row: Option<&Map<String, Value>>) -> Value {
    let mut value = json!({
        "ok": true,
        "state": record.state,
        "spend_microusd": record.spend_microusd,
        "reserved_microusd": record.reserved_microusd,
        "reservation_released": record.reservation_released,
        "authority_effect": AUTHORITY_EFFECT,
        "authorized_by": Value::Null,
    });
    if let Some(row) = row {
        let obj = value.as_object_mut().expect("record json is an object");
        if let Some(provider) = row.get("provider") {
            obj.insert("provider".to_string(), provider.clone());
        }
        if let Some(model) = row.get("model") {
            obj.insert("model".to_string(), model.clone());
        }
        if let Some(status) = row.get("status") {
            obj.insert("panel_status".to_string(), status.clone());
        }
    }
    value
}

fn object(value: &Value) -> Result<&Map<String, Value>, String> {
    value.as_object().ok_or_else(|| "body must be an object".to_string())
}

fn req_str<'a>(map: &'a Map<String, Value>, key: &str) -> Result<&'a str, String> {
    match map.get(key) {
        Some(Value::String(text)) if !text.is_empty() => Ok(text),
        Some(Value::String(_)) => Err(format!("property {key} must be a non-empty string")),
        _ => Err(format!("property {key} must be a string")),
    }
}

fn require_i64(map: &Map<String, Value>, key: &str) -> Result<i64, String> {
    match map.get(key) {
        Some(Value::Number(number)) => integer_number(number, key),
        Some(Value::Bool(_)) => Err(format!("property {key} must be an integer")),
        _ => Err(format!("property {key} must be an integer")),
    }
}

fn integer_number(number: &Number, key: &str) -> Result<i64, String> {
    if number.is_f64() {
        return Err("float in hashed field".to_string());
    }
    number.as_i64().ok_or_else(|| format!("property {key} must be an integer"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preflight_spends_zero_and_releases() {
        let row = preflight_refuse();
        assert_eq!(row.state, "PreflightRefused");
        assert_eq!(row.spend_microusd, 0);
        assert!(row.reservation_released);
        assert_eq!(refund(&row), "REFUND_REFUSED");
    }

    #[test]
    fn outcome_unknown_refuses_refund_and_keeps_the_hold() {
        let row = outcome_unknown(30).unwrap();
        assert!(!row.reservation_released);
        assert_eq!(row.reserved_microusd, 30);
        assert_eq!(refund(&row), "OUTCOME_UNKNOWN_NO_REFUND");
        assert_eq!(row.reserved_microusd, 30);
        assert!(!row.reservation_released);
    }

    #[test]
    fn settled_accepts_only_integer_zero() {
        let row = settle(0).unwrap();
        assert_eq!(row.state, "Settled");
        assert_eq!(row.spend_microusd, 0);
        assert!(row.reservation_released);
        assert_eq!(settle(1).unwrap_err(), "Settled spend must be integer 0");
        assert_eq!(paid_dispatch(), "PAID_DISPATCH_OFF");
    }

    #[test]
    fn json_float_spend_is_refused() {
        let body = json!({"op": "settle", "spend_microusd": 0.0});
        assert_eq!(budget(&body).unwrap_err(), "float in hashed field");
    }

    #[test]
    fn ambiguous_timeouts_stay_unpaired() {
        let body = json!({
            "op": "classify_panel",
            "rows": [
                {"status": "skip", "provider": "fugu", "model": "fugu-max", "http": null, "note": "FUGU_BASE_URL is unset, so no socket was opened"},
                {"status": "error", "provider": "unknown", "model": "", "http": null, "identity_source": "ambiguous", "identity_candidates": [{"provider": "nvidia", "model": "a"}, {"provider": "gemini", "model": "b"}], "note": "The read operation timed out."},
                {"status": "error", "provider": "unknown", "model": "", "http": null, "identity_source": "ambiguous", "identity_candidates": [{"provider": "nvidia", "model": "a"}, {"provider": "gemini", "model": "b"}], "note": "The read operation timed out."},
                {"status": "ok", "provider": "openrouter", "model": "meta/muse", "http": 200, "note": ""},
                {"status": "http", "provider": "nvidia", "model": "missing", "http": 404, "note": "404 page not found"}
            ]
        });
        let classified = budget(&body).unwrap();
        assert_eq!(classified["counts"]["PreflightRefused"], 1);
        assert_eq!(classified["counts"]["OutcomeUnknown"], 2);
        assert_eq!(classified["counts"]["Settled"], 2);
        let rows = classified["rows"].as_array().unwrap();
        assert_eq!(rows[0]["state"], "PreflightRefused");
        assert_eq!(rows[0]["spend_microusd"], 0);
        assert_eq!(rows[1]["provider"], "unknown");
        assert_eq!(rows[1]["model"], "");
        assert_eq!(rows[1]["identity_assigned"], false);
        assert_eq!(rows[2]["provider"], "unknown");
        assert_eq!(rows[1]["identity_candidates"], rows[2]["identity_candidates"]);
        assert_eq!(rows[3]["state"], "Settled");
        assert_eq!(rows[3]["spend_microusd"], 0);
        assert_eq!(rows[4]["observed_http"], 404);
        assert_eq!(rows[4]["spend_microusd"], 0);
    }

    #[test]
    fn a_kept_future_can_stay_on_outcome_unknown() {
        let body = json!({
            "op": "classify_panel",
            "rows": [{
                "status": "error",
                "provider": "nvidia",
                "model": "z-ai/glm-5.3-flash",
                "http": null,
                "note": "The read operation timed out."
            }]
        });
        let row = &budget(&body).unwrap()["rows"][0];
        assert_eq!(row["state"], "OutcomeUnknown");
        assert_eq!(row["identity_assigned"], true);
        assert_eq!(row["identity_source"], "stored_row");
        assert_eq!(row["provider"], "nvidia");
        assert_eq!(row["refund_refused"], true);
    }
}
