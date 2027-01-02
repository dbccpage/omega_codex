//! Offline verifier for a context record bundle (RPL-01).
//!
//!   omega_context_verify --mode HISTORICAL|EVIDENCE|CROSS_VERSION
//!       --bundle DIR --pin-dir DIR --log-run NAME
//!       --record-key KEYID=PUBLIC_KEY_HEX
//!       [--binary PATH] [--attestation PATH] [--manifest PATH] [--timeout-ms N]
//!
//! The report goes to stdout. Exit 0 when every axis holds, 3 when evidence
//! is missing but nothing is contradicted, 2 when an axis fails, 1 on a
//! setup error. AuthorityEffect: None.

use omega_context_verify::{verify, Bundle, Ed25519RecordKey, Mode, Request, VerifyRefusal};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

fn usage(detail: impl Into<String>) -> VerifyRefusal {
    VerifyRefusal {
        code: "USAGE",
        detail: detail.into(),
    }
}

fn run() -> Result<ExitCode, VerifyRefusal> {
    let mut args = std::env::args().skip(1);
    let (mut mode, mut root, mut pin_dir, mut log_run, mut key) = (None, None, None, None, None);
    let (mut binary, mut attestation, mut manifest, mut timeout_ms) = (None, None, None, 60_000u64);
    while let Some(flag) = args.next() {
        let mut value = || {
            args.next()
                .ok_or_else(|| usage(format!("{flag} needs a value")))
        };
        match flag.as_str() {
            "--mode" => mode = Some(Mode::parse(&value()?).ok_or_else(|| usage("unknown mode"))?),
            "--bundle" => root = Some(PathBuf::from(value()?)),
            "--pin-dir" => pin_dir = Some(PathBuf::from(value()?)),
            "--log-run" => log_run = Some(value()?),
            "--record-key" => key = Some(value()?),
            "--binary" => binary = Some(PathBuf::from(value()?)),
            "--attestation" => attestation = Some(PathBuf::from(value()?)),
            "--manifest" => manifest = Some(PathBuf::from(value()?)),
            "--timeout-ms" => {
                timeout_ms = value()?
                    .parse()
                    .map_err(|_| usage("--timeout-ms is an integer"))?
            }
            other => return Err(usage(format!("unknown flag {other}"))),
        }
    }
    let key = key.ok_or_else(|| usage("--record-key is required"))?;
    let (keyid, public) = key
        .split_once('=')
        .ok_or_else(|| usage("--record-key takes KEYID=HEX"))?;
    let verifier = Ed25519RecordKey::from_hex(keyid, public)?;
    let request = Request {
        bundle: Bundle {
            root: root.ok_or_else(|| usage("--bundle is required"))?,
            pin_dir: pin_dir.ok_or_else(|| usage("--pin-dir is required"))?,
            log_run: log_run.ok_or_else(|| usage("--log-run is required"))?,
        },
        record_verifier: &verifier,
        mode: mode.ok_or_else(|| usage("--mode is required"))?,
        binary,
        attestation,
        manifest,
        timeout: Duration::from_millis(timeout_ms),
    };
    let report = verify(&request)?;
    let text = serde_json::to_string_pretty(&report).map_err(|e| usage(e.to_string()))?;
    println!("{text}");
    Ok(match (report.failed, report.incomplete) {
        (0, 0) => ExitCode::SUCCESS,
        (0, _) => ExitCode::from(3),
        _ => ExitCode::from(2),
    })
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(refusal) => {
            eprintln!("{refusal}");
            ExitCode::from(1)
        }
    }
}
