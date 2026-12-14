//! One JSON command on stdin. Live mode exits 2 and does not call a transport.

#![forbid(unsafe_code)]

use std::io::{self, Read};
use std::process::ExitCode;

use serde_json::Value;

fn main() -> ExitCode {
    let mut input = String::new();
    if io::stdin().read_to_string(&mut input).is_err() {
        eprintln!("could not read stdin");
        return ExitCode::from(1);
    }
    let value: Value = match serde_json::from_str(&input) {
        Ok(value) => value,
        Err(_) => {
            eprintln!("expected a JSON command");
            return ExitCode::from(1);
        }
    };
    let cmd = value
        .get("cmd")
        .and_then(|item| item.as_str())
        .unwrap_or("");
    let empty = Value::Object(serde_json::Map::new());
    let body = value.get("body").unwrap_or(&empty);
    match woland::dispatch(cmd, body) {
        Ok(out) => {
            println!("{out}");
            ExitCode::SUCCESS
        }
        Err((code, out)) => {
            if let Some(message) = out.get("error").and_then(|item| item.as_str()) {
                eprintln!("{message}");
            }
            println!("{out}");
            ExitCode::from(u8::try_from(code).unwrap_or(1))
        }
    }
}
