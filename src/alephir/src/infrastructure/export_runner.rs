//! One native-exporter job: run `aleph-export-ir --pairs` for one module,
//! write its JSONL shard atomically, and summarise what came back.
//!
//! AuthorityEffect: None. The runner checks transport facts (exit status,
//! JSON lines, record identity, receipt lines) only. It does not validate
//! export receipts or provenance (the Python `export_provenance` validator
//! and the Rust ingest contract own that), and it never claims a module's
//! declarations are complete.
//!
//! Temporary files: stdout goes to `<shard>.tmp`; a guard removes it on
//! every exit path, so a failed or panicking job leaves nothing behind.
//! No transitive `.olean` is copied: the child gets `LEAN_PATH`.

use crate::infrastructure::jsonl::{parse_json_bounded, MAX_JSON_DEPTH};
use crate::outcome::EngineError;
use sha2::{Digest, Sha256};
use std::fs;
use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const EXPORT_RECEIPT_SCHEMA_V2: &str = "aleph_ir.export_receipt/v2";

#[derive(Clone, Debug)]
pub struct ExportJob {
    pub path: String,
    pub module: String,
    pub olean: PathBuf,
    pub shard: PathBuf,
}

#[derive(Clone, Debug)]
pub struct ExportSettings {
    pub exporter: PathBuf,
    pub lean_path: String,
    pub include_proofs: bool,
    pub max_decls: Option<usize>,
    pub timeout: Duration,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JobState {
    Done,
    Failed(String),
}

#[derive(Clone, Debug)]
pub struct JobResult {
    pub path: String,
    pub module: String,
    pub state: JobState,
    pub exit_code: Option<i32>,
    pub records: usize,
    pub malformed_lines: usize,
    pub receipts: usize,
    pub shard_sha256: String,
    pub shard_bytes: u64,
    pub stderr_tail: String,
    pub elapsed_ms: u64,
}

struct TmpGuard(PathBuf);

impl Drop for TmpGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn tmp_of(shard: &Path) -> PathBuf {
    let mut s = shard.as_os_str().to_owned();
    s.push(".tmp");
    PathBuf::from(s)
}

pub fn run_export_job(job: &ExportJob, cfg: &ExportSettings) -> JobResult {
    let started = Instant::now();
    let mut result = JobResult {
        path: job.path.clone(),
        module: job.module.clone(),
        state: JobState::Failed("not-run".into()),
        exit_code: None,
        records: 0,
        malformed_lines: 0,
        receipts: 0,
        shard_sha256: String::new(),
        shard_bytes: 0,
        stderr_tail: String::new(),
        elapsed_ms: 0,
    };
    let outcome = run_inner(job, cfg, &mut result);
    if let Err(e) = outcome {
        result.state = JobState::Failed(e.code);
        if result.stderr_tail.is_empty() {
            result.stderr_tail = e.detail;
        }
    }
    result.elapsed_ms = started.elapsed().as_millis() as u64;
    result
}

fn run_inner(
    job: &ExportJob,
    cfg: &ExportSettings,
    result: &mut JobResult,
) -> Result<(), EngineError> {
    let io = |e: std::io::Error| EngineError::new("io-error", e.to_string());
    if let Some(parent) = job.shard.parent() {
        fs::create_dir_all(parent).map_err(io)?;
    }
    let tmp = tmp_of(&job.shard);
    let guard = TmpGuard(tmp.clone());
    let out = fs::File::create(&tmp).map_err(io)?;
    let mut cmd = Command::new(&cfg.exporter);
    cmd.arg("--pairs");
    if cfg.include_proofs {
        cmd.arg("--include-proofs");
    }
    if let Some(m) = cfg.max_decls {
        cmd.args(["--max", &m.to_string()]);
    }
    cmd.arg(&job.module).arg(&job.olean);
    cmd.env("LEAN_PATH", &cfg.lean_path);
    cmd.stdin(Stdio::null()).stdout(out).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| {
        EngineError::new(
            "exporter-spawn-failed",
            format!("{}: {e}", cfg.exporter.display()),
        )
    })?;
    // Drain stderr on a thread so a chatty child cannot block.
    let mut stderr = child.stderr.take();
    let reader = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(s) = stderr.as_mut() {
            let _ = s.read_to_end(&mut buf);
        }
        buf
    });
    let deadline = Instant::now() + cfg.timeout;
    let status = loop {
        match child.try_wait().map_err(io)? {
            Some(st) => break Some(st),
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            None => std::thread::sleep(Duration::from_millis(5)),
        }
    };
    let err_bytes = reader.join().unwrap_or_default();
    let err_text = String::from_utf8_lossy(&err_bytes);
    for line in err_text.lines() {
        let t = line.trim();
        if t.starts_with('{') && t.contains(EXPORT_RECEIPT_SCHEMA_V2) {
            match parse_json_bounded(t, MAX_JSON_DEPTH) {
                Ok(v)
                    if v.get("schema").and_then(|s| s.as_str())
                        == Some(EXPORT_RECEIPT_SCHEMA_V2) =>
                {
                    result.receipts += 1
                }
                _ => result.malformed_lines += 1,
            }
        }
    }
    let tail_start = err_text.len().saturating_sub(400);
    let mut cut = tail_start;
    while !err_text.is_char_boundary(cut) {
        cut += 1;
    }
    result.stderr_tail = err_text[cut..].to_owned();
    let Some(status) = status else {
        return Err(EngineError::new(
            "exporter-timeout",
            format!("killed after {:?}", cfg.timeout),
        ));
    };
    result.exit_code = status.code();

    // Validate the shard line by line: JSON, `module` equal to the job's
    // module, `name` a string. Hash the bytes as read.
    let file = fs::File::open(&tmp).map_err(io)?;
    let mut hasher = Sha256::new();
    let mut reader = BufReader::new(file);
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader.read_line(&mut line).map_err(io)?;
        if n == 0 {
            break;
        }
        hasher.update(line.as_bytes());
        result.shard_bytes += n as u64;
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        match parse_json_bounded(t, MAX_JSON_DEPTH) {
            Ok(v)
                if v.get("module").and_then(|m| m.as_str()) == Some(job.module.as_str())
                    && v.get("name").is_some_and(|n| n.is_string()) =>
            {
                result.records += 1
            }
            _ => result.malformed_lines += 1,
        }
    }
    result.shard_sha256 = format!("{:x}", hasher.finalize());
    if !status.success() {
        return Err(EngineError::new(
            "exporter-nonzero-exit",
            format!("exit {:?}", status.code()),
        ));
    }
    if result.malformed_lines > 0 {
        return Err(EngineError::new(
            "exporter-malformed-output",
            format!("{} malformed lines", result.malformed_lines),
        ));
    }
    if result.receipts != 1 {
        return Err(EngineError::new(
            "exporter-receipt-count",
            format!(
                "expected 1 export receipt for one module, saw {}",
                result.receipts
            ),
        ));
    }
    fs::rename(&tmp, &job.shard).map_err(io)?;
    drop(guard); // tmp no longer exists; removal is a no-op
    result.state = JobState::Done;
    Ok(())
}
