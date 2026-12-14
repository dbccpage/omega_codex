//! One JSON command on stdin, one JSON object on stdout.
//!
//! Usage: `woland_v013 [--compat v001|v002|...|v012|v013]`
//! The envelope is `{"cmd": ..., "body": ...}` in every profile.

#![forbid(unsafe_code)]

mod legacy_json;

use std::io::{self, Read, Write};
use std::process::ExitCode;
use woland_v013::Profile;

fn main() -> ExitCode {
    let profile = match parse_args() {
        Ok(profile) => profile,
        Err(message) => return fail(Profile::V013, &message),
    };
    let mut stdin = String::new();
    if let Err(err) = io::stdin().read_to_string(&mut stdin) {
        return fail(profile, &format!("stdin read failed: {err}"));
    }
    let envelope = match parse_envelope(profile, &stdin) {
        Ok(value) => value,
        Err(err) => return fail(profile, &format!("stdin is not JSON: {err}")),
    };
    let Some(map) = envelope.as_object() else {
        return fail(profile, "stdin must be an object");
    };
    if map.len() != 2 || !map.contains_key("cmd") || !map.contains_key("body") {
        return fail(profile, "stdin object must contain cmd and body");
    }
    let Some(cmd) = map.get("cmd").and_then(|value| value.as_str()) else {
        return fail(profile, "cmd must be a string");
    };
    match woland_v013::dispatch_profile(profile, cmd, &map["body"]) {
        Ok(value) => write_json(profile, &value),
        Err(err) => fail(profile, &err),
    }
}

fn parse_envelope(profile: Profile, input: &str) -> Result<serde_json::Value, String> {
    let envelope: serde_json::Value = serde_json::from_str(input).map_err(|err| err.to_string())?;
    let arbitrary_precision = match profile {
        Profile::V007 | Profile::V009 => true,
        Profile::V013 => matches!(
            envelope.get("cmd").and_then(serde_json::Value::as_str),
            Some("symbol" | "tower")
        ),
        _ => false,
    };
    if !arbitrary_precision {
        if let Some(normalized) = legacy_json::normalize(input)? {
            return serde_json::from_str(&normalized).map_err(|err| err.to_string());
        }
    }
    Ok(envelope)
}

fn parse_args() -> Result<Profile, String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [] => Ok(Profile::V013),
        [flag, value] if flag == "--compat" => Profile::parse(value)
            .ok_or_else(|| format!("unknown compat profile: {value}")),
        _ => Err("usage: woland_v013 [--compat v001|...|v012|v013]".to_string()),
    }
}

fn write_json(profile: Profile, value: &serde_json::Value) -> ExitCode {
    match serde_json::to_string(value) {
        Ok(text) => {
            println!("{text}");
            ExitCode::SUCCESS
        }
        Err(err) => fail(profile, &format!("stdout encode failed: {err}")),
    }
}

fn fail(profile: Profile, message: &str) -> ExitCode {
    // v009 refusals also carry authorized_by. Other row-null profiles do not.
    let payload = match profile {
        Profile::V001 | Profile::V002 | Profile::V003 | Profile::V004 => {
            serde_json::json!({"ok": false, "error": message})
        }
        Profile::V009 => {
            serde_json::json!({"ok": false, "error": message, "row": null, "authorized_by": null})
        }
        _ => serde_json::json!({"ok": false, "error": message, "row": null}),
    };
    if let Ok(text) = serde_json::to_string(&payload) {
        let _ = writeln!(io::stdout(), "{text}");
    }
    ExitCode::from(1)
}
