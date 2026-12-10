//! Woland v004 two-signal quarantine record.
//! v001 validate, canon, mine, screen, and receipt stay in `woland_v001`.
//! v002 budget states stay in `woland_v002`.
//! v003 tape commands stay in `woland_v003`.

#![forbid(unsafe_code)]

use serde_json::Value;

pub mod quarantine;

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    match cmd {
        "quarantine" => quarantine::quarantine(body),
        _ => Err(format!("unknown command: {cmd}")),
    }
}
