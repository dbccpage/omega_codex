//! WH-01 overlay for the frozen Python parity vectors.
//!
//! The Python Woland read ablation and admission flags by truthiness, so a
//! vector with `"no_gauge_change": "yes"` recorded the ablated result. The
//! Rust port refuses any such flag that is not a JSON boolean or null with
//! `WOLAND_ABLATION_FLAG_NOT_BOOL` (see `omega_woland::authorization`). The
//! frozen vectors are kept byte for byte as historical evidence.
//!
//! Which rows take the stricter outcome is pinned, not inferred: the pin file
//! `fixtures/wh01_strict_rows_v1.json` names, per suite, every such row by its
//! index, the flag the refusal must name, the JSON pointer into the row's input
//! where that flag lives, and its JSON type. The expected refusal is built from
//! the pin alone and never from the actual output, so a refusal of the wrong
//! flag, of a stray nested field, or of an unpinned row fails parity.
#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use serde_json::{json, Value};

/// The refusal locus `omega_woland` reports for a non-boolean flag.
pub const LOCUS: &str = "omega_engine_woland.use_cases.act_helpers";

const PIN: &str = include_str!("../fixtures/wh01_strict_rows_v1.json");

/// One pinned WH-01 row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PinnedRow {
    pub flag: String,
    pub pointer: String,
    pub kind: String,
}

fn json_type(value: &Value) -> &'static str {
    match value {
        Value::Null => "null",
        Value::Bool(_) => "boolean",
        Value::Number(_) => "number",
        Value::String(_) => "string",
        Value::Array(_) => "array",
        Value::Object(_) => "object",
    }
}

fn pin() -> &'static BTreeMap<String, BTreeMap<usize, PinnedRow>> {
    static PARSED: OnceLock<BTreeMap<String, BTreeMap<usize, PinnedRow>>> = OnceLock::new();
    PARSED.get_or_init(|| {
        let doc: Value = serde_json::from_str(PIN).expect("WH-01 pin is JSON");
        assert_eq!(doc["schema"], "omega.woland.wh01-strict-rows.v1", "WH-01 pin schema");
        let suites = doc["suites"].as_object().expect("WH-01 pin suites");
        suites
            .iter()
            .map(|(suite, rows)| {
                let mut by_index = BTreeMap::new();
                for row in rows.as_array().expect("WH-01 pin rows") {
                    let text = |key: &str| row[key].as_str().expect("WH-01 pin field").to_owned();
                    let index = usize::try_from(row["index"].as_u64().expect("WH-01 pin index"))
                        .expect("WH-01 pin index fits");
                    let pinned = PinnedRow {
                        flag: text("flag"),
                        pointer: text("pointer"),
                        kind: text("kind"),
                    };
                    assert!(
                        by_index.insert(index, pinned).is_none(),
                        "WH-01 pin {suite} row {index} is listed twice"
                    );
                }
                (suite.clone(), by_index)
            })
            .collect()
    })
}

/// The pinned row indices of one suite.
pub fn pinned_indices(suite: &str) -> BTreeSet<usize> {
    pin().get(suite).map(|rows| rows.keys().copied().collect()).unwrap_or_default()
}

/// The pinned row, if any.
pub fn pinned_row(suite: &str, index: usize) -> Option<&'static PinnedRow> {
    pin().get(suite).and_then(|rows| rows.get(&index))
}

/// The refusal a pinned row must produce, built from the pin alone.
pub fn refusal(row: &PinnedRow) -> Value {
    json!({"error": {
        "code": "WOLAND_ABLATION_FLAG_NOT_BOOL",
        "details": {},
        "locus": LOCUS,
        "message": format!("flag {} must be a JSON boolean, got {}", row.flag, row.kind),
    }})
}

/// `Ok(None)` for a row the pin does not name (the recorded vector stands).
/// `Ok(Some(expected))` for a pinned row whose input really carries a
/// non-boolean, non-null value of the pinned type at the pinned pointer.
/// `Err` when the pin and the input disagree, which is a broken pin.
pub fn expected_for(suite: &str, index: usize, input: &Value) -> Result<Option<Value>, String> {
    let Some(row) = pinned_row(suite, index) else {
        return Ok(None);
    };
    check_carrier(row, input).map_err(|why| format!("WH-01 pin {suite} row {index}: {why}"))?;
    Ok(Some(refusal(row)))
}

/// The pinned field must exist at the pinned pointer with the pinned type.
pub fn check_carrier(row: &PinnedRow, input: &Value) -> Result<(), String> {
    let value = input
        .pointer(&row.pointer)
        .ok_or_else(|| format!("input has no field at {}", row.pointer))?;
    let found = json_type(value);
    if matches!(value, Value::Bool(_) | Value::Null) || found != row.kind {
        return Err(format!("{} is {found}, pin says {}", row.pointer, row.kind));
    }
    Ok(())
}

/// After a suite has run: the rows that took the WH-01 outcome are exactly the
/// pinned ones, each at least once.
pub fn assert_pinned_rows_hit(suite: &str, hit: &BTreeSet<usize>) {
    assert_eq!(hit, &pinned_indices(suite), "WH-01 rows of {suite} differ from the pin");
}
