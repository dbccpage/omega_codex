//! Run the hardened Lean replay verifier (`verify_replay`, TARGET 001) as a
//! subprocess for `aleph-ir audit --verify-top`.
//!
//! AuthorityEffect: None. The verifier decides; this adapter only writes the
//! candidate file, runs `python3 -m aleph_ir.entrypoints.verify_replay_cli`
//! with a wall-clock bound (the whole process group is killed at the
//! deadline), and reads the rows back. Any failure (spawn error, timeout,
//! non-zero exit, missing or malformed rows) is reported as
//! `ReplayRun::Unavailable`: the caller then promotes nothing.

use crate::infrastructure::export_runner::{own_process_group, read_tail, wait_capped};
use crate::infrastructure::jsonl::{parse_json_bounded, MAX_JSON_DEPTH};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct ReplayConfig {
    pub python: PathBuf,
    /// Directory holding the `aleph_ir` Python package (`omega_engine/alephir`).
    pub module_root: PathBuf,
    pub lean: Option<PathBuf>,
    pub imports: Vec<String>,
    pub lean_path: Vec<PathBuf>,
    pub workdir: PathBuf,
    pub timeout: Duration,
}

pub enum ReplayRun {
    Ran {
        rows: Vec<Value>,
        rows_sha256: String,
        summary: Value,
    },
    Unavailable(String),
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// 128 bits from the operating system, hex (review 1872 F10).
pub fn run_nonce() -> Result<String, String> {
    let mut b = [0u8; 16];
    getrandom::fill(&mut b).map_err(|e| format!("no operating-system randomness for the request nonce: {e}"))?;
    Ok(b.iter().map(|x| format!("{x:02x}")).collect())
}

/// SHA-256 of `verify_replay.py` under the verifier root, or `absent`.
pub fn verifier_sha256(module_root: &Path) -> String {
    fs::read(module_root.join("aleph_ir/infrastructure/verify_replay.py"))
        .map(|b| sha256_hex(&b))
        .unwrap_or_else(|_| "absent".into())
}

/// `candidates` is the JSON list given to the verifier.
pub fn run_replay(cfg: &ReplayConfig, candidates: &Value) -> ReplayRun {
    match run_inner(cfg, candidates) {
        Ok(r) => r,
        Err(e) => ReplayRun::Unavailable(e),
    }
}

fn run_inner(cfg: &ReplayConfig, candidates: &Value) -> Result<ReplayRun, String> {
    fs::create_dir_all(&cfg.workdir).map_err(|e| format!("{}: {e}", cfg.workdir.display()))?;
    let cand_path = cfg.workdir.join("candidates.json");
    let rows_path = cfg.workdir.join("rows.json");
    let _ = fs::remove_file(&rows_path);
    let text = serde_json::to_string_pretty(candidates).map_err(|e| e.to_string())?;
    fs::write(&cand_path, text).map_err(|e| format!("{}: {e}", cand_path.display()))?;
    let mut cmd = Command::new(&cfg.python);
    cmd.current_dir(&cfg.module_root)
        .arg("-m")
        .arg("aleph_ir.entrypoints.verify_replay_cli")
        .arg(abs(&cand_path)?)
        .arg("--workdir")
        .arg(abs(&cfg.workdir.join("lean"))?)
        .arg("--out")
        .arg(abs(&rows_path)?);
    if let Some(l) = &cfg.lean {
        cmd.arg("--lean").arg(l);
    }
    for m in &cfg.imports {
        cmd.arg("--import").arg(m);
    }
    for p in &cfg.lean_path {
        cmd.arg("--lean-path").arg(abs(p)?);
    }
    let log_path = cfg.workdir.join("verifier.log");
    let log = fs::File::create(&log_path).map_err(|e| e.to_string())?;
    let log2 = log.try_clone().map_err(|e| e.to_string())?;
    cmd.stdin(Stdio::null()).stdout(log).stderr(log2);
    own_process_group(&mut cmd);
    // The Python verifier enforces the same cap on itself (its watchdog
    // reads this variable); the watch below bounds it from outside too.
    if let Some(cap) = crate::infrastructure::memory_cap::cap_bytes() {
        cmd.env(crate::infrastructure::memory_cap::ENV_VAR, format!("{}K", cap >> 10));
    }
    crate::infrastructure::memory_cap::wait_for_child_headroom(cfg.timeout);
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("verifier spawn failed ({}): {e}", cfg.python.display()))?;
    let deadline = Instant::now() + cfg.timeout;
    let status = match wait_capped(&mut child, deadline, Duration::from_millis(50)).map_err(|e| e.to_string())? {
        Ok(Some(st)) => st,
        Ok(None) => return Err(format!("verifier timed out after {} s", cfg.timeout.as_secs())),
        Err(rss) => return Err(crate::infrastructure::memory_cap::child_kill_detail("replay verifier", rss)),
    };
    let log_text = read_tail(&log_path, 16 << 20);
    if !status.success() {
        let tail: String = log_text.chars().rev().take(800).collect::<Vec<_>>().into_iter().rev().collect();
        return Err(format!("verifier exited with {status}: {tail}"));
    }
    if let Ok(m) = fs::metadata(&rows_path) {
        crate::infrastructure::memory_cap::admit_bytes("replay rows", m.len(), 8).map_err(|e| e.detail)?;
    }
    let bytes = fs::read(&rows_path).map_err(|e| format!("verifier wrote no rows: {e}"))?;
    let text = std::str::from_utf8(&bytes).map_err(|_| "rows not UTF-8".to_owned())?;
    let rows = match parse_json_bounded(text, MAX_JSON_DEPTH).map_err(|e| e.detail)? {
        Value::Array(a) => a,
        _ => return Err("rows file is not a JSON list".into()),
    };
    // The verifier prints a JSON summary as the last object on stdout.
    let summary = log_text
        .rfind("\n{")
        .or_else(|| log_text.starts_with('{').then_some(0))
        .and_then(|i| parse_json_bounded(log_text[i..].trim(), MAX_JSON_DEPTH).ok())
        .unwrap_or(Value::Null);
    Ok(ReplayRun::Ran { rows_sha256: sha256_hex(&bytes), rows, summary })
}

fn abs(p: &Path) -> Result<PathBuf, String> {
    if p.is_absolute() {
        return Ok(p.to_path_buf());
    }
    std::env::current_dir().map(|d| d.join(p)).map_err(|e| e.to_string())
}
