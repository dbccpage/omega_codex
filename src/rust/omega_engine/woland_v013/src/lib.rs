//! Woland v013: the single maintained implementation of the callable
//! Woland v001–v012 contracts.
//!
//! One shared implementation, explicit compatibility profiles.
//! `--compat v001` … `--compat v012` select the historical command set
//! and wire shape of that version. With no `--compat`, the default
//! v013 contract applies: every v001–v012 command is callable, the
//! mining route is the v011 template-aware route (`traces` plus
//! `prompt_template_id` required), and refusals use the v005–v012
//! shape `{"ok": false, "error": ..., "row": null}` with exit status 1.
//!
//! Wire differences preserved per profile:
//! - v001–v004 refusals emit `ok` and `error` only; v005–v012 (and the
//!   v013 default) also emit `row: null`. v009 also emits `authorized_by: null`.
//! - v001 `mine-operads` accepts `traces` alone and refuses the
//!   `prompt_template_id` field; v011 requires both fields. Each
//!   profile rejects the other's input.
//! - v001's seven response colours stay distinct from OP-18's `C_10`.
//!
//! Records carry `AuthorityEffect: None` and null `authorized_by`.
//! Transport, local checking, candidate evidence, and authority for
//! state changes stay separate. `RQ-WOL-04`, `DX1`, `OBS-04`,
//! `OBS-11`, `CHAL-12`, and `NEXT-W-1` remain OPEN.

#![forbid(unsafe_code)]

use serde_json::{json, Map, Value};

pub mod budget;
pub mod canon;
pub mod catalog;
pub mod catalog_cmd;
pub mod collapse;
pub mod demand;
pub mod genome;
pub mod lean;
pub mod mine;
mod pattern;
pub mod quarantine;
pub mod receipt;
pub mod roster;
pub mod roster_cmd;
pub mod screen;
pub mod symbol;
pub mod tape;
pub mod templates;
pub mod tower;
pub mod validate;

/// Compatibility profile selection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    /// Default v013 contract: all commands, v011 mining route,
    /// `row: null` refusal shape.
    V013,
    V001,
    V002,
    V003,
    V004,
    V005,
    V006,
    V007,
    V008,
    V009,
    V010,
    V011,
    V012,
}

impl Profile {
    pub fn parse(text: &str) -> Option<Profile> {
        Some(match text {
            "v013" => Profile::V013,
            "v001" => Profile::V001,
            "v002" => Profile::V002,
            "v003" => Profile::V003,
            "v004" => Profile::V004,
            "v005" => Profile::V005,
            "v006" => Profile::V006,
            "v007" => Profile::V007,
            "v008" => Profile::V008,
            "v009" => Profile::V009,
            "v010" => Profile::V010,
            "v011" => Profile::V011,
            "v012" => Profile::V012,
            _ => return None,
        })
    }

    /// Whether refusals under this profile carry `row: null`
    /// (v005–v012 and the v013 default do; v001–v004 do not).
    pub fn refusal_has_row(self) -> bool {
        !matches!(
            self,
            Profile::V001 | Profile::V002 | Profile::V003 | Profile::V004
        )
    }
}

/// Strict field-set check shared by the v005–v012 command bodies.
/// Byte-identical in behavior to `validate::exact` (v001); kept as one
/// definition here.
pub(crate) fn exact(map: &Map<String, Value>, keys: &[&str]) -> Result<(), String> {
    for key in keys {
        if !map.contains_key(*key) {
            return Err(format!("missing property: {key}"));
        }
    }
    for key in map.keys() {
        if !keys.contains(&key.as_str()) {
            return Err(format!("extra property: {key}"));
        }
    }
    Ok(())
}

/// Success envelope shared by v005–v011 (v012 adds three flags in its
/// own envelope; v001–v004 return their own shapes).
pub(crate) fn success(row: Value) -> Value {
    json!({
        "ok": true, "row": row, "authority_effect": "None", "authorized_by": null,
        "historical_rows_updated": false, "socket_opened": false, "env_read": false,
        "prompt_template_loaded": false, "model_called": false,
        "cross_version_mining_equivalence": false, "next_w_1": "OPEN"
    })
}

fn unknown(cmd: &str) -> Result<Value, String> {
    Err(format!("unknown command: {cmd}"))
}

/// Dispatch one command under an explicit compatibility profile.
pub fn dispatch_profile(profile: Profile, cmd: &str, body: &Value) -> Result<Value, String> {
    match profile {
        Profile::V001 => match cmd {
            "validate" => validate::validate(body),
            "canon" => {
                let (canonical, digest) = canon::canon_sha256(body)?;
                Ok(json!({"ok": true, "canonical": canonical, "sha256": digest}))
            }
            "mine-operads" => mine::mine_operads(body),
            "screen" => screen::screen(body),
            "receipt" => receipt::receipt(body),
            _ => unknown(cmd),
        },
        Profile::V002 => match cmd {
            "budget" => budget::budget(body),
            _ => unknown(cmd),
        },
        Profile::V003 => match cmd {
            "tape" => tape::tape(body),
            _ => unknown(cmd),
        },
        Profile::V004 => match cmd {
            "quarantine" => quarantine::quarantine(body),
            _ => unknown(cmd),
        },
        Profile::V005 => match cmd {
            "genome" => genome::run(body),
            _ => unknown(cmd),
        },
        Profile::V006 => match cmd {
            "lean" => lean::lean_check(body),
            _ => unknown(cmd),
        },
        Profile::V007 => match cmd {
            "symbol" => symbol::symbol(body),
            _ => unknown(cmd),
        },
        Profile::V008 => match cmd {
            "roster" => roster_cmd::roster_bind(body),
            _ => unknown(cmd),
        },
        Profile::V009 => match cmd {
            "tower" => tower::tower(body),
            _ => unknown(cmd),
        },
        Profile::V010 => match cmd {
            "collapse" => collapse::collapse(body),
            _ => unknown(cmd),
        },
        Profile::V011 => match cmd {
            "mine-operads" => templates::mine_operads_templated(body),
            _ => unknown(cmd),
        },
        Profile::V012 => match cmd {
            "catalog" => catalog_cmd::catalog_lookup(body),
            _ => unknown(cmd),
        },
        Profile::V013 => match cmd {
            "validate" => validate::validate(body),
            "canon" => {
                let (canonical, digest) = canon::canon_sha256(body)?;
                Ok(json!({"ok": true, "canonical": canonical, "sha256": digest}))
            }
            // Default mining route: the v011 template-aware contract.
            "mine-operads" => templates::mine_operads_templated(body),
            "screen" => screen::screen(body),
            "receipt" => receipt::receipt(body),
            "budget" => budget::budget(body),
            "tape" => tape::tape(body),
            "quarantine" => quarantine::quarantine(body),
            "genome" => genome::run(body),
            "lean" => lean::lean_check(body),
            "symbol" => symbol::symbol(body),
            "roster" => roster_cmd::roster_bind(body),
            "tower" => tower::tower(body),
            "collapse" => collapse::collapse(body),
            "catalog" => catalog_cmd::catalog_lookup(body),
            _ => unknown(cmd),
        },
    }
}

/// Default-profile dispatch (v013 contract).
pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V013, cmd, body)
}
