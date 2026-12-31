//! One native-exporter job: run `aleph-export-ir --pairs` for one module,
//! write its JSONL shard atomically, and summarise what came back.
//!
//! AuthorityEffect: None. The runner checks transport facts (exit status,
//! JSON lines, record identity, receipt lines) only. It does not validate
//! export receipts or provenance (the Python `export_provenance` validator
//! and the Rust ingest contract own that), and it never claims a module's
//! declarations are complete.
//!
//! Receipt (F04): the exporter's receipt line is kept verbatim, written
//! next to the shard as `<shard-stem>.receipt.json`, and returned for the
//! job row. Transport checks only: schema, `module_identity` equal to the
//! job's module, `requested_artifact` naming the job's `.olean`,
//! `artifact_digest` equal to the digest taken before the run (else the
//! artifact changed under the exporter), and a `loaded_modules` list (the
//! compiled environment the export depended on). Keeping the receipt is
//! not authenticating it: `export_provenance.validate_receipt` still owns
//! that.
//!
//! Temporary files: `<final>.<pid>.tmp`, unique per process; a guard
//! removes them on every exit path. The receipt is renamed into place
//! before the shard, so a crash between the renames leaves a receipt that
//! no longer matches its job row, which the pool detects.
//!
//! Deadline (F07): the child runs in its own process group (Unix); on
//! timeout the whole group is killed, and the stderr reader is waited for
//! a bounded grace period only, so a descendant that keeps stderr open
//! cannot hold the job past its deadline. No transitive `.olean` is
//! copied: the child gets `LEAN_PATH`.

use crate::infrastructure::jsonl::{parse_json_bounded, MAX_JSON_DEPTH};
use crate::outcome::EngineError;
use sha2::{Digest, Sha256};
use std::fs;
use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const EXPORT_RECEIPT_SCHEMA_V2: &str = "aleph_ir.export_receipt/v2";

/// Longest stderr line kept, and how much ordinary stderr tail is kept.
/// A chatty or runaway child can no longer grow the parent's heap without
/// bound; receipt lines are always kept (up to the line bound).
const STDERR_LINE_MAX: usize = 16 << 20;
const STDERR_TAIL_MAX: usize = 64 << 10;

/// Read a child's stderr to EOF keeping only receipt lines and a bounded
/// tail, in their original order.
pub(crate) fn read_stderr_bounded<R: Read>(mut r: R) -> Vec<u8> {
    let mut kept: Vec<(usize, Vec<u8>)> = Vec::new();
    let mut tail: std::collections::VecDeque<(usize, Vec<u8>)> = std::collections::VecDeque::new();
    let mut tail_bytes = 0usize;
    let mut line: Vec<u8> = Vec::new();
    let mut overflow = false;
    let mut seq = 0usize;
    let mut chunk = vec![0u8; 64 << 10];
    let mut finish = |line: &mut Vec<u8>, overflow: &mut bool, seq: &mut usize| {
        line.push(b'\n');
        let l = std::mem::take(line);
        if !*overflow && l.windows(EXPORT_RECEIPT_SCHEMA_V2.len()).any(|w| w == EXPORT_RECEIPT_SCHEMA_V2.as_bytes()) {
            kept.push((*seq, l));
        } else {
            tail_bytes += l.len();
            tail.push_back((*seq, l));
            while tail_bytes > STDERR_TAIL_MAX && tail.len() > 1 {
                if let Some((_, d)) = tail.pop_front() {
                    tail_bytes -= d.len();
                }
            }
        }
        *overflow = false;
        *seq += 1;
    };
    loop {
        let n = match r.read(&mut chunk) {
            Ok(0) | Err(_) => break,
            Ok(n) => n,
        };
        for &b in &chunk[..n] {
            if b == b'\n' {
                finish(&mut line, &mut overflow, &mut seq);
            } else if line.len() < STDERR_LINE_MAX {
                line.push(b);
            } else {
                overflow = true;
            }
        }
    }
    if !line.is_empty() {
        finish(&mut line, &mut overflow, &mut seq);
    }
    let mut all: Vec<(usize, Vec<u8>)> = kept;
    all.extend(tail);
    all.sort_by_key(|(s, _)| *s);
    all.into_iter().flat_map(|(_, l)| l).collect()
}

/// The last `max` bytes of a log file, read without loading the whole file.
pub(crate) fn read_tail(path: &Path, max: u64) -> String {
    use std::io::{Seek, SeekFrom};
    let Ok(mut f) = fs::File::open(path) else { return String::new() };
    let len = f.metadata().map(|m| m.len()).unwrap_or(0);
    let _ = f.seek(SeekFrom::Start(len.saturating_sub(max)));
    let mut buf = Vec::new();
    let _ = f.take(max).read_to_end(&mut buf);
    String::from_utf8_lossy(&buf).into_owned()
}

/// Poll a running child until it exits, its deadline passes, or the memory
/// cap's watch says it must be killed. `Ok(Some(status))` = exited,
/// `Ok(None)` = timed out (group killed), `Err(rss)` = killed by the cap.
pub fn wait_capped(
    child: &mut std::process::Child,
    deadline: Instant,
    poll: Duration,
) -> std::io::Result<Result<Option<std::process::ExitStatus>, u64>> {
    let mut watch = crate::infrastructure::memory_cap::ChildWatch::new(child);
    loop {
        if let Some(st) = child.try_wait()? {
            return Ok(Ok(Some(st)));
        }
        if Instant::now() >= deadline {
            kill_tree(child);
            return Ok(Ok(None));
        }
        if let Some(rss) = watch.check(child) {
            kill_tree(child);
            return Ok(Err(rss));
        }
        std::thread::sleep(poll);
    }
}

#[derive(Clone, Debug)]
pub struct ExportJob {
    pub path: String,
    pub module: String,
    pub olean: PathBuf,
    /// SHA-256 of `olean` taken before the run.
    pub olean_sha256: String,
    pub shard: PathBuf,
}

/// Grace period for the stderr reader after the child exits or is killed.
pub const STDERR_GRACE: Duration = Duration::from_secs(2);

#[derive(Clone, Debug)]
pub struct ExportSettings {
    pub exporter: PathBuf,
    pub lean_path: String,
    pub include_proofs: bool,
    pub shared_exprs: bool,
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
    pub shard_mtime_ns: i64,
    /// The receipt line exactly as the exporter wrote it.
    pub receipt_json: Option<String>,
    pub receipt_sha256: String,
    pub receipt_bytes: u64,
    pub receipt_mtime_ns: i64,
    /// `provenance.loaded_modules` of the receipt.
    pub loaded_modules: Vec<String>,
    pub stderr_tail: String,
    pub elapsed_ms: u64,
}

struct TmpGuard(PathBuf);

impl Drop for TmpGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn tmp_of(path: &Path) -> PathBuf {
    let mut s = path.as_os_str().to_owned();
    s.push(format!(".{}.tmp", std::process::id()));
    PathBuf::from(s)
}

/// `shards/ab/<h>.jsonl` -> `shards/ab/<h>.receipt.json`.
pub fn receipt_path_of(shard: &Path) -> PathBuf {
    shard.with_extension("receipt.json")
}

fn same_file(a: &Path, b: &Path) -> bool {
    a == b || matches!((fs::canonicalize(a), fs::canonicalize(b)), (Ok(x), Ok(y)) if x == y)
}

#[cfg(unix)]
pub(crate) fn own_process_group(cmd: &mut Command) {
    use std::os::unix::process::CommandExt;
    cmd.process_group(0);
}

#[cfg(not(unix))]
pub(crate) fn own_process_group(_cmd: &mut Command) {}

/// The `--` is required: without it procps-ng 4.0.4 reads `-1501` as an option
/// and signals pid -1, which is every process this user may signal.
#[cfg(unix)]
fn kill_group_args(pid: u32) -> [String; 3] {
    ["-KILL".into(), "--".into(), format!("-{pid}")]
}

/// Kill the child and, on Unix, every process in its group.
pub(crate) fn kill_tree(child: &mut std::process::Child) {
    #[cfg(unix)]
    {
        let _ = Command::new("kill")
            .args(kill_group_args(child.id()))
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
    let _ = child.kill();
    let _ = child.wait();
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
        shard_mtime_ns: 0,
        receipt_json: None,
        receipt_sha256: String::new(),
        receipt_bytes: 0,
        receipt_mtime_ns: 0,
        loaded_modules: Vec::new(),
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
    if cfg.shared_exprs {
        cmd.arg("--shared-exprs");
    }
    if let Some(m) = cfg.max_decls {
        cmd.args(["--max", &m.to_string()]);
    }
    cmd.arg(&job.module).arg(&job.olean);
    cmd.env("LEAN_PATH", &cfg.lean_path);
    cmd.stdin(Stdio::null()).stdout(out).stderr(Stdio::piped());
    own_process_group(&mut cmd);
    crate::infrastructure::memory_cap::wait_for_child_headroom(cfg.timeout);
    let mut child = cmd.spawn().map_err(|e| {
        EngineError::new(
            "exporter-spawn-failed",
            format!("{}: {e}", cfg.exporter.display()),
        )
    })?;
    // Drain stderr on a thread so a chatty child cannot block; the result
    // comes back over a channel so waiting for it is bounded.
    let mut stderr = child.stderr.take();
    let (err_tx, err_rx) = std::sync::mpsc::channel::<Vec<u8>>();
    std::thread::spawn(move || {
        let buf = match stderr.as_mut() {
            Some(s) => read_stderr_bounded(s),
            None => Vec::new(),
        };
        let _ = err_tx.send(buf);
    });
    let deadline = Instant::now() + cfg.timeout;
    let status = match wait_capped(&mut child, deadline, Duration::from_millis(5)).map_err(io)? {
        Ok(st) => st,
        Err(rss) => {
            let _ = err_rx.recv_timeout(STDERR_GRACE);
            return Err(EngineError::new(
                "exporter-memory-cap",
                crate::infrastructure::memory_cap::child_kill_detail("exporter", rss),
            ));
        }
    };
    let wait_for = deadline
        .saturating_duration_since(Instant::now())
        .min(STDERR_GRACE)
        .max(Duration::from_millis(200));
    let err_bytes = match err_rx.recv_timeout(wait_for) {
        Ok(b) => Some(b),
        Err(_) => {
            // A descendant still holds stderr open: kill the group and give
            // the reader one more grace period, then abandon it.
            kill_tree(&mut child);
            err_rx.recv_timeout(STDERR_GRACE).ok()
        }
    };
    let err_text = String::from_utf8_lossy(err_bytes.as_deref().unwrap_or_default()).into_owned();
    let mut receipt_line: Option<String> = None;
    for line in err_text.lines() {
        let t = line.trim();
        if t.starts_with('{') && t.contains(EXPORT_RECEIPT_SCHEMA_V2) {
            match parse_json_bounded(t, MAX_JSON_DEPTH) {
                Ok(v)
                    if v.get("schema").and_then(|s| s.as_str())
                        == Some(EXPORT_RECEIPT_SCHEMA_V2) =>
                {
                    result.receipts += 1;
                    receipt_line = Some(t.to_owned());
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
    if status.is_some() && err_bytes.is_none() {
        return Err(EngineError::new(
            "exporter-stderr-not-closed",
            "a descendant kept stderr open past the exporter's exit; process group killed",
        ));
    }
    let Some(status) = status else {
        return Err(EngineError::new(
            "exporter-timeout",
            format!("process group killed after {:?}", cfg.timeout),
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
    let line = receipt_line.unwrap_or_default();
    result.loaded_modules = check_receipt_transport(&line, job)?;
    // Publish: receipt first, then shard (see module doc).
    let receipt_path = receipt_path_of(&job.shard);
    let receipt_tmp = tmp_of(&receipt_path);
    let receipt_guard = TmpGuard(receipt_tmp.clone());
    let mut receipt_bytes = line.clone().into_bytes();
    receipt_bytes.push(b'\n');
    fs::write(&receipt_tmp, &receipt_bytes).map_err(io)?;
    fs::rename(&receipt_tmp, &receipt_path).map_err(io)?;
    drop(receipt_guard);
    fs::rename(&tmp, &job.shard).map_err(io)?;
    drop(guard); // tmp no longer exists; removal is a no-op
    let shard_meta = fs::metadata(&job.shard).map_err(io)?;
    let receipt_meta = fs::metadata(&receipt_path).map_err(io)?;
    result.shard_mtime_ns = crate::infrastructure::source_scan::mtime_ns(&shard_meta);
    result.receipt_mtime_ns = crate::infrastructure::source_scan::mtime_ns(&receipt_meta);
    result.receipt_bytes = receipt_bytes.len() as u64;
    result.receipt_sha256 = format!("{:x}", Sha256::digest(&receipt_bytes));
    result.receipt_json = Some(line);
    result.state = JobState::Done;
    Ok(())
}

/// Transport checks on the receipt line; returns `loaded_modules`.
fn check_receipt_transport(line: &str, job: &ExportJob) -> Result<Vec<String>, EngineError> {
    let bad = |what: String| EngineError::new("exporter-receipt-mismatch", what);
    let v = parse_json_bounded(line, MAX_JSON_DEPTH)
        .map_err(|e| bad(format!("receipt is not JSON: {}", e.detail)))?;
    let module = v.get("module_identity").and_then(|m| m.as_str());
    if module != Some(job.module.as_str()) {
        return Err(bad(format!(
            "receipt module_identity {module:?} != job module {:?}",
            job.module
        )));
    }
    let requested = v.get("requested_artifact").and_then(|m| m.as_str());
    if !requested.is_some_and(|r| same_file(Path::new(r), &job.olean)) {
        return Err(bad(format!(
            "receipt requested_artifact {requested:?} is not {}",
            job.olean.display()
        )));
    }
    let digest = v.get("artifact_digest").and_then(|m| m.as_str());
    if digest != Some(job.olean_sha256.as_str()) {
        return Err(EngineError::new(
            "artifact-changed-during-export",
            format!(
                "receipt artifact_digest {digest:?}, pre-run sha256 {}",
                job.olean_sha256
            ),
        ));
    }
    let loaded = v
        .get("provenance")
        .and_then(|p| p.get("loaded_modules"))
        .and_then(|l| l.as_array())
        .ok_or_else(|| bad("receipt has no provenance.loaded_modules list".into()))?;
    loaded
        .iter()
        .map(|m| {
            m.as_str()
                .map(str::to_owned)
                .ok_or_else(|| bad("loaded_modules entry is not a string".into()))
        })
        .collect()
}

/// What the final-environment pass found for one requested name.
#[derive(Clone, Debug, Default)]
pub struct FinalEnvFacts {
    /// `attributes` of the name's record (`Value::Null` when absent).
    pub attributes: serde_json::Value,
    /// Records (private and auxiliary ones included) whose complete direct
    /// dependency list names it, other than itself.
    pub referenced_by: Vec<String>,
    /// `decl_range` of the name's record (review 1872 F5), `Value::Null`
    /// when the exporter gave none.
    pub range: serde_json::Value,
    /// `module` of the name's record.
    pub module: String,
}

/// One export of every module in ONE environment (`aleph-export-ir --pairs
/// M1 F1 M2 F2 ... --include-internal --include-proofs`). Two things are
/// only visible here: an attribute added in a later module (`attribute
/// [simp] foo` in a file importing `foo`'s module), and a reference from a
/// private or auxiliary declaration (left out of the default export). Every
/// record must carry a complete dependency list, else the pass fails. A
/// requested name missing from the map was not exported. Any failure is an
/// `Err`: the caller then certifies no removal.
pub fn query_final_env(
    exporter: &Path,
    lean_path: &str,
    pairs: &[(String, PathBuf)],
    names: &std::collections::BTreeSet<String>,
    scratch: &Path,
    timeout: Duration,
) -> Result<(std::collections::BTreeMap<String, FinalEnvFacts>, usize, bool), String> {
    // Phase 10.1F: reuse the last pass when nothing it reads has changed.
    // The key covers the exporter binary, LEAN_PATH, the flags and every
    // (module, olean SHA-256) pair; a hit also re-hashes every shard the
    // exporter loaded (or found absent) last time, so a changed
    // `.olean.private`, a new companion shard or a changed transitive import
    // or toolchain shard misses too. Not minimal: one changed module reruns the whole pass, because an
    // attribute set in any module can change any record of this environment.
    let key = final_env_key(exporter, lean_path, pairs)?;
    let cache_dir = scratch.join("final_env_cache");
    let cached = cache_dir.join(format!("{key}.jsonl"));
    let cached_sum = cache_dir.join(format!("{key}.sha256"));
    let cached_inputs = cache_dir.join(format!("{key}.inputs.json"));
    if let (Ok(sum), true) = (fs::read_to_string(&cached_sum), cached.exists()) {
        if file_sha256_hex(&cached).ok().as_deref() == Some(sum.trim()) && loaded_inputs_unchanged(&cached_inputs) {
            let (found, records) = parse_final_env(&cached, names)?;
            return Ok((found, records, true));
        }
    }
    let out_path = scratch.join("final_env.jsonl");
    let err_path = scratch.join("final_env.stderr");
    let out = fs::File::create(&out_path).map_err(|e| format!("{}: {e}", out_path.display()))?;
    let err = fs::File::create(&err_path).map_err(|e| format!("{}: {e}", err_path.display()))?;
    let mut cmd = Command::new(exporter);
    // deps_direct carries a proof's dependencies without its body (phase
    // 10.1F): no `--include-proofs`; shared tables keep definition bodies small.
    // `--hash-all-loaded`: every receipt lists every shard the environment
    // loaded or could have loaded (`.olean`, `.olean.server`,
    // `.olean.private`, present or absent, transitive imports and the
    // toolchain included) with its SHA-256; a later cache hit re-checks them.
    cmd.arg("--pairs").arg("--include-internal").arg("--shared-exprs").arg("--hash-all-loaded");
    for (m, f) in pairs {
        cmd.arg(m).arg(f);
    }
    cmd.env("LEAN_PATH", lean_path);
    cmd.stdin(Stdio::null()).stdout(out).stderr(err);
    own_process_group(&mut cmd);
    crate::infrastructure::memory_cap::wait_for_child_headroom(timeout);
    let mut child = cmd.spawn().map_err(|e| format!("exporter spawn failed: {e}"))?;
    let deadline = Instant::now() + timeout;
    let status = match wait_capped(&mut child, deadline, Duration::from_millis(50)).map_err(|e| e.to_string())? {
        Ok(Some(st)) => st,
        Ok(None) => {
            return Err(format!("final-environment export timed out after {} s", timeout.as_secs()));
        }
        Err(rss) => {
            return Err(crate::infrastructure::memory_cap::child_kill_detail("final-environment exporter", rss));
        }
    };
    if !status.success() {
        let tail = read_tail(&err_path, 4096);
        let tail: String = tail.chars().rev().take(600).collect::<Vec<_>>().into_iter().rev().collect();
        return Err(format!("final-environment export exited with {status}: {tail}"));
    }
    let (found, records) = parse_final_env(&out_path, names)?;
    // keep the output for the next run under its key (best effort), but only
    // with a complete list of the artifacts the exporter loaded
    let inputs = loaded_inputs_of(&err_path);
    if let (Some(inputs), true) = (inputs, fs::create_dir_all(&cache_dir).is_ok()) {
        if let Ok(sum) = file_sha256_hex(&out_path) {
            if let Ok(entries) = fs::read_dir(&cache_dir) {
                for e in entries.flatten() {
                    let _ = fs::remove_file(e.path());
                }
            }
            if fs::write(&cached_inputs, inputs).is_ok() && fs::rename(&out_path, &cached).is_ok() {
                let _ = fs::write(&cached_sum, sum);
            }
        }
    }
    let _ = fs::remove_file(&out_path);
    Ok((found, records, false))
}

/// One loaded (or loadable) shard as the exporter's provenance lists it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct LoadedInput {
    pub path: String,
    /// `None`: the shard did not exist when the exporter ran.
    pub sha256: Option<String>,
}

/// Every shard the final-environment exporter's receipts list (stderr),
/// as canonical JSON. `None` when a receipt is malformed, a listed shard was
/// not hashed, or nothing is listed: the output is then not cached.
pub fn loaded_inputs_of(stderr_path: &Path) -> Option<String> {
    use std::io::BufRead;
    let f = fs::File::open(stderr_path).ok()?;
    let mut all: std::collections::BTreeMap<String, Option<String>> = std::collections::BTreeMap::new();
    let mut receipts = 0usize;
    for line in std::io::BufReader::new(f).lines() {
        let line = line.ok()?;
        let t = line.trim();
        if !t.starts_with('{') || !t.contains("\"export_receipt\"") {
            continue;
        }
        let v = parse_json_bounded(t, MAX_JSON_DEPTH).ok()?;
        if v.get("kind").and_then(serde_json::Value::as_str) != Some("export_receipt") {
            continue;
        }
        receipts += 1;
        let arts = v.pointer("/provenance/artifacts")?.as_array()?;
        for a in arts {
            let path = a.get("path")?.as_str()?.to_owned();
            let exists = a.get("exists")?.as_bool()?;
            let sha = match (exists, a.get("hash_status").and_then(serde_json::Value::as_str)) {
                (false, _) => None,
                (true, Some("hashed")) => Some(a.get("sha256")?.as_str()?.to_owned()),
                _ => return None,
            };
            if let Some(prev) = all.insert(path, sha.clone()) {
                if prev != sha {
                    return None;
                }
            }
        }
    }
    if receipts == 0 || all.is_empty() {
        return None;
    }
    let list: Vec<LoadedInput> = all.into_iter().map(|(path, sha256)| LoadedInput { path, sha256 }).collect();
    serde_json::to_string(&list).ok()
}

/// Whether every shard recorded for a cached pass is as it was: same
/// SHA-256, or still absent. Anything unreadable is a change.
pub fn loaded_inputs_unchanged(inputs_path: &Path) -> bool {
    let Ok(text) = fs::read_to_string(inputs_path) else { return false };
    let Ok(list) = serde_json::from_str::<Vec<LoadedInput>>(&text) else { return false };
    !list.is_empty()
        && list.iter().all(|i| match &i.sha256 {
            None => !Path::new(&i.path).exists(),
            Some(want) => file_sha256_hex(Path::new(&i.path)).ok().as_deref() == Some(want.as_str()),
        })
}

/// SHA-256 of a file, streamed.
fn file_sha256_hex(p: &Path) -> Result<String, String> {
    use sha2::{Digest, Sha256};
    let mut f = fs::File::open(p).map_err(|e| format!("{}: {e}", p.display()))?;
    let mut h = Sha256::new();
    std::io::copy(&mut f, &mut h).map_err(|e| format!("{}: {e}", p.display()))?;
    Ok(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

/// Cache key of one final-environment pass (see `query_final_env`).
pub fn final_env_key(exporter: &Path, lean_path: &str, pairs: &[(String, PathBuf)]) -> Result<String, String> {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(b"final-env-key/v2\0--pairs --include-internal --shared-exprs --hash-all-loaded\0");
    h.update(file_sha256_hex(exporter)?.as_bytes());
    h.update(b"\0");
    h.update(lean_path.as_bytes());
    for (m, f) in pairs {
        h.update(b"\0");
        h.update(m.as_bytes());
        h.update(b"\0");
        h.update(file_sha256_hex(f)?.as_bytes());
    }
    Ok(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

/// Read the facts of a final-environment export file.
fn parse_final_env(
    out_path: &Path,
    names: &std::collections::BTreeSet<String>,
) -> Result<(std::collections::BTreeMap<String, FinalEnvFacts>, usize), String> {
    use std::io::BufRead;
    let mut found: std::collections::BTreeMap<String, FinalEnvFacts> = std::collections::BTreeMap::new();
    let mut seen_ident: std::collections::BTreeMap<String, Option<String>> = std::collections::BTreeMap::new();
    let mut records = 0usize;
    let f = fs::File::open(out_path).map_err(|e| e.to_string())?;
    for (i, line) in std::io::BufReader::new(f).lines().enumerate() {
        let line = line.map_err(|e| e.to_string())?;
        if line.trim().is_empty() {
            continue;
        }
        records += 1;
        let rec = parse_json_bounded(&line, MAX_JSON_DEPTH)
            .map_err(|e| format!("final-environment export line {}: {}", i + 1, e.detail))?;
        let Some(name) = rec.get("name").and_then(serde_json::Value::as_str) else {
            return Err(format!("final-environment export line {}: no name", i + 1));
        };
        let status = rec.get("deps_value_status").and_then(serde_json::Value::as_str);
        if !matches!(status, Some("complete" | "not-applicable")) {
            return Err(format!(
                "final-environment export: {name} has deps_value_status {}",
                status.unwrap_or("absent")
            ));
        }
        let deps = rec
            .get("deps_direct")
            .and_then(serde_json::Value::as_array)
            .ok_or_else(|| format!("final-environment export: {name} has no deps_direct"))?;
        for d in deps {
            let Some(d) = d.as_str() else {
                return Err(format!("final-environment export: {name} has a malformed dependency"));
            };
            if d != name && names.contains(d) {
                found.entry(d.to_owned()).or_default().referenced_by.push(name.to_owned());
            }
        }
        if names.contains(name) {
            let ident = crate::domain::audit::decl_identity(&rec);
            let e = found.entry(name.to_owned()).or_default();
            if !e.attributes.is_null() {
                // Lean realizes equation and congruence lemmas (`eq_1`,
                // `congr_simp`) on demand in every module that needs them, so
                // two oleans can both carry one generated constant (phase
                // 10.1F). The same declaration with the same attributes is
                // one fact; anything else is refused.
                let same = ident.is_some()
                    && seen_ident.get(name) == Some(&ident)
                    && rec.get("attributes") == Some(&e.attributes);
                if !same {
                    return Err(format!("final-environment export: {name} exported twice with different content"));
                }
                continue;
            }
            seen_ident.insert(name.to_owned(), ident);
            e.attributes = rec.get("attributes").cloned().unwrap_or(serde_json::Value::Null);
            if e.attributes.is_null() {
                return Err(format!("final-environment export: {name} has no attributes object"));
            }
            e.range = rec.get("decl_range").cloned().unwrap_or(serde_json::Value::Null);
            e.module = rec.get("module").and_then(serde_json::Value::as_str).unwrap_or("").to_owned();
        }
    }
    for e in found.values_mut() {
        e.referenced_by.sort();
        e.referenced_by.dedup();
    }
    Ok((found, records))
}

/// Records and receipts of one environment-mode exporter run (review 1872
/// F1: the replay build binding re-exports the modules the verifier imports).
#[derive(Clone, Debug, Default)]
pub struct ExportedSet {
    pub records: Vec<serde_json::Value>,
    pub receipts: Vec<serde_json::Value>,
}

/// Run `aleph-export-ir --pairs <flags> M1 F1 M2 F2 ...` with `LEAN_PATH` and
/// read every record (stdout) and every receipt (stderr JSON lines). Any
/// failure (spawn, timeout, non-zero exit, malformed line, a receipt whose
/// `process_outcome` is not `emitted`) is an `Err`.
pub fn export_records(
    exporter: &Path,
    lean_path: &str,
    flags: &[&str],
    pairs: &[(String, PathBuf)],
    scratch: &Path,
    tag: &str,
    timeout: Duration,
) -> Result<ExportedSet, String> {
    use std::io::BufRead;
    fs::create_dir_all(scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    let out_path = scratch.join(format!("{tag}.jsonl"));
    let err_path = scratch.join(format!("{tag}.stderr"));
    let out = fs::File::create(&out_path).map_err(|e| format!("{}: {e}", out_path.display()))?;
    let err = fs::File::create(&err_path).map_err(|e| format!("{}: {e}", err_path.display()))?;
    let mut cmd = Command::new(exporter);
    cmd.arg("--pairs");
    for f in flags {
        cmd.arg(f);
    }
    for (m, f) in pairs {
        cmd.arg(m).arg(f);
    }
    cmd.env("LEAN_PATH", lean_path);
    cmd.stdin(Stdio::null()).stdout(out).stderr(err);
    own_process_group(&mut cmd);
    crate::infrastructure::memory_cap::wait_for_child_headroom(timeout);
    let mut child = cmd.spawn().map_err(|e| format!("exporter spawn failed: {e}"))?;
    let deadline = Instant::now() + timeout;
    let status = match wait_capped(&mut child, deadline, Duration::from_millis(50)).map_err(|e| e.to_string())? {
        Ok(Some(st)) => st,
        Ok(None) => return Err(format!("{tag} export timed out after {} s", timeout.as_secs())),
        Err(rss) => return Err(crate::infrastructure::memory_cap::child_kill_detail(&format!("{tag} exporter"), rss)),
    };
    let err_text = fs::File::open(&err_path)
        .map(|f| String::from_utf8_lossy(&read_stderr_bounded(f)).into_owned())
        .unwrap_or_default();
    if !status.success() {
        let tail: String = err_text.chars().rev().take(600).collect::<Vec<_>>().into_iter().rev().collect();
        return Err(format!("{tag} export exited with {status}: {tail}"));
    }
    let mut set = ExportedSet::default();
    let f = fs::File::open(&out_path).map_err(|e| e.to_string())?;
    for (i, line) in std::io::BufReader::new(f).lines().enumerate() {
        let line = line.map_err(|e| e.to_string())?;
        if line.trim().is_empty() {
            continue;
        }
        let rec = parse_json_bounded(&line, MAX_JSON_DEPTH)
            .map_err(|e| format!("{tag} export line {}: {}", i + 1, e.detail))?;
        set.records.push(rec);
        crate::infrastructure::memory_cap::guard("replay binding").map_err(|e| e.detail)?;
    }
    for line in err_text.lines() {
        let t = line.trim();
        if !t.starts_with('{') {
            continue;
        }
        let Ok(r) = parse_json_bounded(t, MAX_JSON_DEPTH) else { continue };
        if r.get("schema").and_then(serde_json::Value::as_str) == Some(EXPORT_RECEIPT_SCHEMA_V2) {
            let outcome = r.get("process_outcome").and_then(serde_json::Value::as_str).unwrap_or("absent");
            if outcome != "emitted" {
                let req = r.get("requested_artifact").and_then(serde_json::Value::as_str).unwrap_or("?");
                return Err(format!("{tag} export of {req}: process_outcome {outcome}"));
            }
            set.receipts.push(r);
        }
    }
    if set.receipts.len() != pairs.len() {
        return Err(format!("{tag} export: {} receipts for {} modules", set.receipts.len(), pairs.len()));
    }
    let _ = fs::remove_file(&out_path);
    Ok(set)
}

#[cfg(all(test, unix))]
mod kill_tests {
    /// Checked on the arguments: running the wrong form would kill the tests'
    /// own session.
    #[test]
    fn group_kill_ends_option_parsing_before_the_negative_pid() {
        assert_eq!(super::kill_group_args(1501), ["-KILL", "--", "-1501"]);
    }
}
