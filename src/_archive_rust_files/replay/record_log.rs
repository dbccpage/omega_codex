//! Record log with an independently retained head (ticket EXE-02, plan
//! `https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/event_log.md`; C1, C3, C4).
//!
//! Records go on [`AppendLogV1`] segments opened with a genesis root that
//! names the run and the segment, so a log from another run fails at line 1.
//! After each append the host writes a [`HeadCheckpoint`] outside the record
//! bundle (synced temp file, then platform-specific publication) and returns the same
//! `(len, head)` to the caller, so two holders keep it. Order: append and
//! fsync, then checkpoint, then acknowledge. Recovery compares the log with
//! the retained pin; with no pin the answer is `UNVERIFIABLE`, never
//! `COMPLETE`.
//!
//! Payloads over [`LogConfig::blob_threshold`] bytes go to one
//! content-addressed blob store and the chain carries the digest (C3). A long
//! run rolls over to a new segment whose first record names the previous
//! segment's `(len, head)`. The head is queued for an outside witness as an
//! RFC 3161 `TimeStampReq` (C4, DX2); nothing here sends it.
//!
//! Detects truncation and substitution only relative to a pin someone outside
//! the bundle kept. If every holder loses the pin, freshness is unknown and is
//! reported so. AuthorityEffect: None.

use crate::append_log::{run_genesis_sha256, AppendLogError, AppendLogRecordV1, AppendLogV1};
use engine_types::execution_record::{EffectIntent, EffectOutcome, UnixSeconds};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};

/// Domain of every record-log genesis root.
pub const LOG_DOMAIN: &[u8] = b"omega.record_log.v1";
pub const CHECKPOINT_SCHEMA: &str = "omega.head_checkpoint.v1";

/// A typed refusal from the record log.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogRefusal {
    pub code: &'static str,
    pub detail: String,
}

fn refuse(code: &'static str, detail: impl Into<String>) -> LogRefusal {
    LogRefusal {
        code,
        detail: detail.into(),
    }
}

impl std::fmt::Display for LogRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for LogRefusal {}

fn from_log(e: AppendLogError) -> LogRefusal {
    let code = match &e {
        AppendLogError::ChainViolation { .. } => "LOG_CHAIN_VIOLATION",
        AppendLogError::CorruptRecord { .. } => "LOG_CORRUPT_RECORD",
        AppendLogError::HeadMismatch { .. } => "LOG_HEAD_MISMATCH",
        AppendLogError::NonIntegerNumber { .. } => "LOG_NON_INTEGER",
        _ => "LOG_IO",
    };
    refuse(code, e.to_string())
}

fn io(path: &Path, e: std::io::Error) -> LogRefusal {
    refuse("LOG_IO", format!("{}: {e}", path.display()))
}

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// Fixed integer limits of one log.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LogConfig {
    /// Payloads whose JSON is longer than this many bytes go to the blob store.
    pub blob_threshold: usize,
    /// A segment holds at most this many records, its link record included.
    pub segment_max_records: u64,
    /// Queue an RFC 3161 request for every n-th acknowledged record; 0 is off.
    pub witness_every: u64,
}

impl Default for LogConfig {
    fn default() -> Self {
        Self {
            blob_threshold: 16 * 1024,
            segment_max_records: 100_000,
            witness_every: 1_000,
        }
    }
}

/// The head pin kept outside the record bundle.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HeadCheckpoint {
    pub schema: String,
    pub run_id: String,
    pub segment: u64,
    pub len: u64,
    pub head: String,
}

/// What an acknowledged append returns to the caller: the second holder of
/// the head.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ack {
    pub segment: u64,
    pub len: u64,
    pub head: String,
    pub record: AppendLogRecordV1,
}

/// Recovery's verdict against the retained pin.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Completeness {
    /// The log has exactly the pinned length and head.
    Complete,
    /// One record past the pin: appended and fsynced, never checkpointed, so
    /// never acknowledged.
    RecoverablePartial { unacknowledged: Vec<AppendLogRecordV1> },
    /// No pin was found; freshness is unknown.
    Unverifiable,
}

impl Completeness {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Complete => "COMPLETE",
            Self::RecoverablePartial { .. } => "RECOVERABLE_PARTIAL",
            Self::Unverifiable => "UNVERIFIABLE",
        }
    }
}

fn is_identifier(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
}

/// One run's record log.
pub struct RecordLog {
    dir: PathBuf,
    pin_dir: PathBuf,
    run_id: String,
    config: LogConfig,
    segment: u64,
    log: AppendLogV1,
    records: Vec<Vec<AppendLogRecordV1>>,
    checkpoint_pending: bool,
}

pub(crate) fn genesis(run_id: &str, segment: u64) -> Result<String, LogRefusal> {
    run_genesis_sha256(LOG_DOMAIN, run_id.as_bytes(), format!("segment:{segment}").as_bytes()).map_err(from_log)
}

#[cfg(not(windows))]
fn publish_checkpoint(tmp: &Path, path: &Path) -> Result<(), LogRefusal> {
    let dir = path
        .parent()
        .ok_or_else(|| refuse("LOG_IO", "path has no parent"))?;
    fs::rename(tmp, path).map_err(|e| io(path, e))?;
    File::open(dir)
        .and_then(|d| d.sync_all())
        .map_err(|e| io(dir, e))
}

#[cfg(windows)]
fn publish_checkpoint(tmp: &Path, path: &Path) -> Result<(), LogRefusal> {
    use std::os::windows::ffi::OsStrExt;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn MoveFileExW(existing: *const u16, destination: *const u16, flags: u32) -> i32;
    }
    const REPLACE_EXISTING: u32 = 1;
    const WRITE_THROUGH: u32 = 8;
    let dir = path
        .parent()
        .ok_or_else(|| refuse("LOG_IO", "path has no parent"))?;
    let name = path
        .file_name()
        .ok_or_else(|| refuse("LOG_IO", "path has no filename"))?;
    // Canonical parents also provide Windows' extended-length path prefix.
    let source = fs::canonicalize(tmp).map_err(|e| io(tmp, e))?;
    let destination = fs::canonicalize(dir).map_err(|e| io(dir, e))?.join(name);
    let wide = |p: &Path| -> Result<Vec<u16>, LogRefusal> {
        let mut text: Vec<u16> = p.as_os_str().encode_wide().collect();
        if text.contains(&0) {
            return Err(refuse("LOG_IO", "path contains NUL"));
        }
        text.push(0);
        Ok(text)
    };
    let source = wide(&source)?;
    let destination = wide(&destination)?;
    // Windows does not support POSIX directory fsync. The temporary file
    // was already synced; request write-through replacement and propagate
    // every OS failure. This is not a power-loss test of the storage stack.
    // https://learn.microsoft.com/windows/win32/api/winbase/nf-winbase-movefileexw
    // SAFETY: both pointers name live, NUL-terminated UTF-16 buffers for
    // this synchronous call; no handle or pointer escapes it.
    if unsafe {
        MoveFileExW(
            source.as_ptr(),
            destination.as_ptr(),
            REPLACE_EXISTING | WRITE_THROUGH,
        )
    } == 0
    {
        return Err(io(path, std::io::Error::last_os_error()));
    }
    Ok(())
}

/// Sync the temporary file, then publish it with directory fsync on Unix
/// or a write-through replacement on Windows. Publication errors refuse
/// acknowledgment; process-crash checks do not certify power-loss behavior.
fn durable_write(path: &Path, bytes: &[u8]) -> Result<(), LogRefusal> {
    let tmp = path.with_extension("tmp");
    {
        let mut file = File::create(&tmp).map_err(|e| io(&tmp, e))?;
        file.write_all(bytes).map_err(|e| io(&tmp, e))?;
        file.sync_all().map_err(|e| io(&tmp, e))?;
    }
    publish_checkpoint(&tmp, path)
}

impl RecordLog {
    fn segment_path(dir: &Path, run_id: &str, segment: u64) -> PathBuf {
        dir.join("segments").join(format!("{run_id}.{segment:06}.jsonl"))
    }

    fn pin_path(pin_dir: &Path, run_id: &str) -> PathBuf {
        pin_dir.join(format!("{run_id}.head.json"))
    }

    /// Start a new run. `dir` holds the bundle (segments and blobs);
    /// `pin_dir` holds the head checkpoint and must lie outside it.
    pub fn create(dir: &Path, pin_dir: &Path, run_id: &str, config: LogConfig) -> Result<Self, LogRefusal> {
        if !is_identifier(run_id) {
            return Err(refuse("LOG_RUN_ID", run_id.to_owned()));
        }
        if pin_dir.starts_with(dir) {
            return Err(refuse("LOG_PIN_INSIDE_BUNDLE", "the head pin must be kept outside the record bundle"));
        }
        if config.segment_max_records < 2 {
            return Err(refuse("LOG_CONFIG", "a segment holds its link record and at least one more"));
        }
        for d in [dir.join("segments"), dir.join("blobs"), pin_dir.to_path_buf()] {
            fs::create_dir_all(&d).map_err(|e| io(&d, e))?;
        }
        let path = Self::segment_path(dir, run_id, 0);
        if path.exists() {
            return Err(refuse("LOG_RUN_EXISTS", run_id.to_owned()));
        }
        let (log, _) = AppendLogV1::open_with_genesis(path, genesis(run_id, 0)?).map_err(from_log)?;
        Ok(Self {
            dir: dir.to_path_buf(),
            pin_dir: pin_dir.to_path_buf(),
            run_id: run_id.to_owned(),
            config,
            segment: 0,
            log,
            records: vec![Vec::new()],
            checkpoint_pending: false,
        })
    }

    pub fn run_id(&self) -> &str {
        &self.run_id
    }

    /// Records grouped by segment, in order.
    pub(crate) fn segments(&self) -> &[Vec<AppendLogRecordV1>] {
        &self.records
    }

    /// Records across all segments, in order.
    pub fn records(&self) -> impl Iterator<Item = &AppendLogRecordV1> {
        self.records.iter().flatten()
    }

    /// Record payloads in order, with externalised payloads read back from
    /// the blob store (and checked against their digests).
    pub fn payloads(&self) -> Result<Vec<Value>, LogRefusal> {
        self.records()
            .map(|r| match (r.payload.get("kind").and_then(Value::as_str), r.payload.get("digest").and_then(Value::as_str)) {
                (Some("blob"), Some(digest)) => serde_json::from_slice(&self.blob(digest)?)
                    .map_err(|e| refuse("LOG_BLOB_SHAPE", e.to_string())),
                _ => Ok(r.payload.clone()),
            })
            .collect()
    }

    /// Store `bytes` in the content-addressed blob store; returns `sha256:<hex>`.
    pub fn put_blob(&self, bytes: &[u8]) -> Result<String, LogRefusal> {
        let hex = sha256_hex(bytes);
        let path = self.dir.join("blobs").join(&hex);
        if !path.exists() {
            durable_write(&path, bytes)?;
        }
        Ok(format!("sha256:{hex}"))
    }

    /// A blob by digest. Its bytes are re-hashed; a mismatch is refused.
    pub fn blob(&self, digest: &str) -> Result<Vec<u8>, LogRefusal> {
        let hex = digest
            .strip_prefix("sha256:")
            .filter(|h| h.len() == 64 && h.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
            .ok_or_else(|| refuse("LOG_BLOB_DIGEST", digest.to_owned()))?;
        let path = self.dir.join("blobs").join(hex);
        let bytes = fs::read(&path).map_err(|e| io(&path, e))?;
        if sha256_hex(&bytes) != hex {
            return Err(refuse("LOG_BLOB_DIGEST_MISMATCH", digest.to_owned()));
        }
        Ok(bytes)
    }

    fn roll_over(&mut self) -> Result<(), LogRefusal> {
        let previous = json!({
            "kind": "segment_start",
            "previous_segment": self.segment,
            "previous_len": self.log.len(),
            "previous_head": self.log.head_sha256(),
        });
        let next = self.segment + 1;
        let path = Self::segment_path(&self.dir, &self.run_id, next);
        let (mut log, _) = AppendLogV1::open_with_genesis(path, genesis(&self.run_id, next)?).map_err(from_log)?;
        let link = log.append(previous).map_err(from_log)?;
        self.log = log;
        self.segment = next;
        self.records.push(vec![link]);
        Ok(())
    }

    /// Step one of an append: seal and fsync the record (rolling over and
    /// externalising a large payload first). Not yet acknowledged.
    pub fn append_unacknowledged(&mut self, payload: Value) -> Result<AppendLogRecordV1, LogRefusal> {
        if self.checkpoint_pending {
            return Err(refuse("LOG_CHECKPOINT_REQUIRED", "acknowledge the verified journal tail before appending"));
        }
        self.checkpoint_pending = true;
        if self.log.len() >= self.config.segment_max_records {
            self.roll_over()?;
        }
        let bytes = serde_json::to_vec(&payload).map_err(|e| refuse("LOG_ENCODING", e.to_string()))?;
        let payload = if bytes.len() > self.config.blob_threshold {
            json!({"kind": "blob", "digest": self.put_blob(&bytes)?, "bytes": bytes.len()})
        } else {
            payload
        };
        let record = self.log.append(payload).map_err(from_log)?;
        if let Some(segment) = self.records.last_mut() {
            segment.push(record.clone());
        }
        Ok(record)
    }

    /// Step two: write the head pin outside the bundle, then acknowledge.
    pub fn checkpoint(&mut self, record: AppendLogRecordV1) -> Result<Ack, LogRefusal> {
        let head = self
            .log
            .head_sha256()
            .ok_or_else(|| refuse("LOG_HEAD", "no head after an append"))?
            .to_owned();
        if !self.checkpoint_pending
            || self.records.last().and_then(|segment| segment.last()) != Some(&record)
            || record.record_sha256 != head
        {
            return Err(refuse("LOG_CHECKPOINT_RECORD", "checkpoint must acknowledge the current appended record"));
        }
        let pin = HeadCheckpoint {
            schema: CHECKPOINT_SCHEMA.into(),
            run_id: self.run_id.clone(),
            segment: self.segment,
            len: self.log.len(),
            head: head.clone(),
        };
        let bytes = serde_json::to_vec(&pin).map_err(|e| refuse("LOG_ENCODING", e.to_string()))?;
        durable_write(&Self::pin_path(&self.pin_dir, &self.run_id), &bytes)?;
        self.checkpoint_pending = false;
        let total: u64 = self.records.iter().map(|s| s.len() as u64).sum();
        if self.config.witness_every > 0 && total % self.config.witness_every == 0 {
            self.queue_witness(&pin, total)?;
        }
        Ok(Ack {
            segment: self.segment,
            len: self.log.len(),
            head,
            record,
        })
    }

    /// Append, fsync, checkpoint, acknowledge.
    pub fn append(&mut self, payload: Value) -> Result<Ack, LogRefusal> {
        let record = self.append_unacknowledged(payload)?;
        self.checkpoint(record)
    }

    /// Queue the head for an outside witness (DX2: RFC 3161 only). The nonce
    /// is the acknowledged record count; nothing is sent from here.
    fn queue_witness(&self, pin: &HeadCheckpoint, nonce: u64) -> Result<(), LogRefusal> {
        let dir = self.pin_dir.join("witness");
        fs::create_dir_all(&dir).map_err(|e| io(&dir, e))?;
        let request = timestamp_request(&pin.head, nonce)?;
        durable_write(&dir.join(format!("{}.{:06}.{:012}.tsq", pin.run_id, pin.segment, pin.len)), &request)
    }

    /// Reopen a run: every segment from genesis, each rolled-over segment's
    /// link checked against the previous segment, then the log compared with
    /// the retained pin.
    pub fn recover(dir: &Path, pin_dir: &Path, run_id: &str, config: LogConfig) -> Result<(Self, Completeness), LogRefusal> {
        let mut segments: Vec<Vec<AppendLogRecordV1>> = Vec::new();
        let mut segment = 0u64;
        let mut current: Option<AppendLogV1> = None;
        loop {
            let path = Self::segment_path(dir, run_id, segment);
            if !path.exists() {
                break;
            }
            let (log, records) = AppendLogV1::open_with_genesis(path, genesis(run_id, segment)?).map_err(from_log)?;
            if let Some(previous_log) = &current {
                let link = records.first().map(|r| &r.payload);
                let want = json!({
                    "kind": "segment_start",
                    "previous_segment": segment - 1,
                    "previous_len": previous_log.len(),
                    "previous_head": previous_log.head_sha256(),
                });
                if link != Some(&want) {
                    return Err(refuse("LOG_SEGMENT_LINK", format!("segment {segment} does not name segment {}'s head", segment - 1)));
                }
            }
            segments.push(records);
            current = Some(log);
            segment += 1;
        }
        let log = current.ok_or_else(|| refuse("LOG_MISSING", run_id.to_owned()))?;
        let segment = segment - 1;
        let pin_path = Self::pin_path(pin_dir, run_id);
        let completeness = match fs::read(&pin_path) {
            Err(_) => Completeness::Unverifiable,
            Ok(bytes) => {
                let pin: HeadCheckpoint =
                    serde_json::from_slice(&bytes).map_err(|e| refuse("LOG_PIN_MALFORMED", e.to_string()))?;
                if pin.schema != CHECKPOINT_SCHEMA || pin.run_id != run_id {
                    return Err(refuse("LOG_PIN_MALFORMED", "schema or run id"));
                }
                Self::judge(&log, &segments, segment, &pin)?
            }
        };
        Ok((
            Self {
                dir: dir.to_path_buf(),
                pin_dir: pin_dir.to_path_buf(),
                run_id: run_id.to_owned(),
                config,
                segment,
                log,
                records: segments,
                checkpoint_pending: !matches!(completeness, Completeness::Complete),
            },
            completeness,
        ))
    }

    fn judge(log: &AppendLogV1, segments: &[Vec<AppendLogRecordV1>], segment: u64, pin: &HeadCheckpoint) -> Result<Completeness, LogRefusal> {
        if pin.segment == segment && log.verify_head(pin.len, Some(&pin.head)).is_ok() {
            return Ok(Completeness::Complete);
        }
        // An interrupted append may leave one record past the pin. Rollover
        // writes a segment link first, which recovery already validated.
        let last = segments.last().map(Vec::as_slice).unwrap_or_default();
        let same_segment_tail = pin.segment == segment
            && pin.len.checked_add(1) == Some(log.len())
            && pin.len >= 1
            && last.get(pin.len as usize - 1).map(|r| r.record_sha256.as_str()) == Some(pin.head.as_str());
        let rollover_tail = pin.segment.checked_add(1) == Some(segment)
            && matches!(last.len(), 1 | 2)
            && segments.iter().rev().nth(1).is_some_and(|previous| {
                previous.len() as u64 == pin.len
                    && previous.last().map(|r| r.record_sha256.as_str()) == Some(pin.head.as_str())
            });
        if same_segment_tail || rollover_tail {
            return Ok(Completeness::RecoverablePartial {
                unacknowledged: vec![last.last().expect("verified nonempty journal tail").clone()],
            });
        }
        log.verify_head(pin.len, Some(&pin.head)).map_err(from_log)?;
        Err(refuse("LOG_HEAD_MISMATCH", format!("pin names segment {}, log ends at segment {segment}", pin.segment)))
    }

    /// The idempotent request path: a request whose key was already
    /// acknowledged returns its stored payload without running `execute`.
    pub fn execute_once(&mut self, request_key: &str, execute: impl FnOnce() -> Value) -> Result<(Value, bool), LogRefusal> {
        match self.serve_once(request_key, || Ok::<Value, LogRefusal>(execute())) {
            Ok(Served::Stored(row)) => Ok((row.outcome, false)),
            Ok(Served::Executed(row)) => Ok((row.outcome, true)),
            Err(ServeError::Log(r) | ServeError::Execute(r)) => Err(r),
        }
    }

    /// Replay an acknowledged key or durably mark a new attempt before dispatch.
    pub fn serve_once<E>(
        &mut self,
        request_key: &str,
        execute: impl FnOnce() -> Result<Value, E>,
    ) -> Result<Served, ServeError<E>> {
        self.serve_bound_once(request_key, &Value::Null, execute)
    }

    /// The binding ties a pending attempt to the operation and its input.
    pub fn serve_bound_once<E>(
        &mut self,
        request_key: &str,
        binding: &Value,
        execute: impl FnOnce() -> Result<Value, E>,
    ) -> Result<Served, ServeError<E>> {
        match self.request_state(request_key, binding).map_err(ServeError::Log)? {
            RequestState::Stored(row) => return Ok(Served::Stored(row)),
            RequestState::Pending(_) => {
                return Err(ServeError::Log(refuse(
                    "LOG_REQUEST_PENDING",
                    "the previous attempt requires trustworthy readback",
                )));
            }
            RequestState::Ready => {}
        }
        self.append(json!({"kind": "request_pending", "request_key": request_key, "binding": binding}))
            .map_err(ServeError::Log)?;
        let outcome = execute().map_err(ServeError::Execute)?;
        self.record_request_outcome(request_key, outcome)
            .map(Served::Executed)
            .map_err(ServeError::Log)
    }

    /// Identify a pending attempt for trusted host readback. The head names the
    /// specific attempt, including when a later attempt reuses the same key.
    pub fn pending_request(&self, request_key: &str, binding: &Value) -> Result<Option<String>, LogRefusal> {
        match self.request_state(request_key, binding)? {
            RequestState::Pending(head) => Ok(Some(head)),
            RequestState::Ready | RequestState::Stored(_) => Ok(None),
        }
    }

    /// Record a trusted observation about the named attempt. The host must
    /// verify this evidence against the effect or an authoritative receipt
    /// before calling this method. An ordinary retry never supplies it.
    pub fn resolve_pending(
        &mut self,
        request_key: &str,
        binding: &Value,
        attempt_head: &str,
        readback: RequestReadback,
    ) -> Result<(), LogRefusal> {
        if self.pending_request(request_key, binding)?.as_deref() != Some(attempt_head) {
            return Err(refuse("LOG_REQUEST_ATTEMPT_MISMATCH", "readback must name the current pending attempt"));
        }
        match readback {
            RequestReadback::Completed(outcome) => {
                self.record_request_outcome(request_key, outcome)?;
            }
            RequestReadback::DidNotExecute => {
                self.append(json!({
                    "kind": "request_not_executed",
                    "request_key": request_key,
                    "attempt_head": attempt_head,
                }))?;
            }
        }
        Ok(())
    }

    fn record_request_outcome(&mut self, request_key: &str, outcome: Value) -> Result<RequestRow, LogRefusal> {
        let ack = self.append(json!({"kind": "request", "request_key": request_key, "outcome": outcome}))?;
        Ok(RequestRow {
            outcome,
            segment: ack.segment,
            len: ack.len,
            head: ack.head,
        })
    }

    fn request_state(&self, request_key: &str, binding: &Value) -> Result<RequestState, LogRefusal> {
        if self.checkpoint_pending {
            return Err(refuse("LOG_CHECKPOINT_REQUIRED", "acknowledge the verified journal tail before serving requests"));
        }
        let mut pending = None;
        for (segment, records) in self.records.iter().enumerate() {
            for record in records {
                let payload = match (
                    record.payload.get("kind").and_then(Value::as_str),
                    record.payload.get("digest").and_then(Value::as_str),
                ) {
                    (Some("blob"), Some(digest)) => serde_json::from_slice(&self.blob(digest)?)
                        .map_err(|e| refuse("LOG_BLOB_SHAPE", e.to_string()))?,
                    _ => record.payload.clone(),
                };
                if payload.get("request_key").and_then(Value::as_str) != Some(request_key) {
                    continue;
                }
                match payload.get("kind").and_then(Value::as_str) {
                    Some("request") => {
                        let outcome = payload.get("outcome").cloned()
                            .ok_or_else(|| refuse("LOG_REQUEST_SHAPE", "a request row has no outcome"))?;
                        let len = record.sequence.checked_add(1)
                            .ok_or_else(|| refuse("LOG_REQUEST_SHAPE", "sequence overflow"))?;
                        return Ok(RequestState::Stored(RequestRow {
                            outcome,
                            segment: segment as u64,
                            len,
                            head: record.record_sha256.clone(),
                        }));
                    }
                    Some("request_pending") => {
                        let recorded_binding = payload.get("binding")
                            .ok_or_else(|| refuse("LOG_REQUEST_SHAPE", "a pending request row has no binding"))?;
                        if recorded_binding != binding {
                            return Err(refuse("LOG_REQUEST_KEY_REUSED", "the key binds another operation or input"));
                        }
                        if pending.is_some() {
                            return Err(refuse("LOG_REQUEST_SHAPE", "two pending attempts for one request"));
                        }
                        pending = Some(record.record_sha256.as_str());
                    }
                    Some("request_not_executed") => {
                        if pending.is_none() || payload.get("attempt_head").and_then(Value::as_str) != pending {
                            return Err(refuse("LOG_REQUEST_SHAPE", "readback names a different pending attempt"));
                        }
                        pending = None;
                    }
                    _ => {}
                }
            }
        }
        Ok(pending.map_or(RequestState::Ready, |head| RequestState::Pending(head.to_owned())))
    }
}

enum RequestState {
    Ready,
    Pending(String),
    Stored(RequestRow),
}

/// A host-confirmed observation of what happened to a pending request.
pub enum RequestReadback {
    /// A verified existing outcome can be served without running the operation.
    Completed(Value),
    /// Verified absence of an execution permits one fresh attempt.
    DidNotExecute,
}

/// An acknowledged request row and where it sits in the log.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequestRow {
    pub outcome: Value,
    pub segment: u64,
    pub len: u64,
    pub head: String,
}

/// What [`RecordLog::serve_once`] did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Served {
    /// The key was already acknowledged; `execute` did not run.
    Stored(RequestRow),
    /// `execute` ran and its outcome was appended and acknowledged.
    Executed(RequestRow),
}

/// Why [`RecordLog::serve_once`] returned no answer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ServeError<E> {
    Log(LogRefusal),
    Execute(E),
}

/// DER `TimeStampReq` (RFC 3161 section 2.4.1) for a SHA-256 head digest:
/// version 1, messageImprint {sha256, head}, nonce, certReq TRUE.
pub fn timestamp_request(head_hex: &str, nonce: u64) -> Result<Vec<u8>, LogRefusal> {
    if head_hex.len() != 64 || !head_hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(refuse("LOG_HEAD", "head is 64 lowercase hex digits"));
    }
    let digest: Vec<u8> = (0..32)
        .map(|i| u8::from_str_radix(&head_hex[2 * i..2 * i + 2], 16).unwrap_or(0))
        .collect();
    fn tlv(tag: u8, body: &[u8]) -> Vec<u8> {
        let mut out = vec![tag];
        let n = body.len();
        if n < 0x80 {
            out.push(n as u8);
        } else {
            out.push(0x81);
            out.push(n as u8);
        }
        out.extend_from_slice(body);
        out
    }
    // AlgorithmIdentifier { id-sha256 2.16.840.1.101.3.4.2.1, NULL }
    let oid = [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01];
    let algorithm = tlv(0x30, &[tlv(0x06, &oid), vec![0x05, 0x00]].concat());
    let imprint = tlv(0x30, &[algorithm, tlv(0x04, &digest)].concat());
    let mut nonce_bytes: Vec<u8> = nonce.to_be_bytes().iter().copied().skip_while(|b| *b == 0).collect();
    if nonce_bytes.first().is_none_or(|b| b & 0x80 != 0) {
        nonce_bytes.insert(0, 0);
    }
    let body = [tlv(0x02, &[1]), imprint, tlv(0x02, &nonce_bytes), vec![0x01, 0x01, 0xff]].concat();
    Ok(tlv(0x30, &body))
}

/// How an effect stands after recovery (C1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EffectRecovery {
    /// Intent and outcome both present.
    Completed { effect_id: String },
    /// The effect's output reached the content store before the crash; the
    /// outcome is taken from there and the effect is not run again.
    RecoveredFromStore { effect_id: String, output_digest: String },
    /// An intent with no outcome and no stored output: never a success.
    Orphan { effect_id: String },
}

/// Effects journaled on a record log: intent before the effect, its output
/// in the content store keyed by idempotency key, then the outcome.
pub struct EffectJournal<'a> {
    log: &'a mut RecordLog,
}

impl<'a> EffectJournal<'a> {
    pub fn new(log: &'a mut RecordLog) -> Self {
        Self { log }
    }

    fn pointer(&self, idempotency_key: &str) -> PathBuf {
        self.log.dir.join("effects").join(sha256_hex(idempotency_key.as_bytes()))
    }

    /// Append and fsync the intent row before the effect runs.
    pub fn intend(&mut self, intent: &EffectIntent) -> Result<Ack, LogRefusal> {
        self.log.append(json!({"kind": "intent", "intent": intent}))
    }

    /// The compare-and-set step: keep the effect's output bytes and point the
    /// idempotency key at them. A second store under one key is refused.
    pub fn store_output(&mut self, idempotency_key: &str, output: &[u8]) -> Result<String, LogRefusal> {
        let pointer = self.pointer(idempotency_key);
        if pointer.exists() {
            return Err(refuse("LOG_EFFECT_STORED", "this effect's output is already stored"));
        }
        let digest = self.log.put_blob(output)?;
        let dir = self.log.dir.join("effects");
        fs::create_dir_all(&dir).map_err(|e| io(&dir, e))?;
        durable_write(&pointer, digest.as_bytes())?;
        Ok(digest)
    }

    /// Append the outcome row after the effect.
    pub fn observe(&mut self, outcome: &EffectOutcome) -> Result<Ack, LogRefusal> {
        self.log.append(json!({"kind": "outcome", "outcome": outcome}))
    }

    /// Scan for intents and say how each stands. A stored output is read
    /// back and checked against its digest; a recovered outcome row is
    /// appended so the next scan sees it completed.
    pub fn recover(&mut self, wall_end: UnixSeconds) -> Result<Vec<EffectRecovery>, LogRefusal> {
        let mut intents: Vec<EffectIntent> = Vec::new();
        let mut done = std::collections::BTreeSet::new();
        for payload in self.log.payloads()? {
            match payload.get("kind").and_then(Value::as_str) {
                Some("intent") => intents.push(
                    serde_json::from_value(payload["intent"].clone())
                        .map_err(|e| refuse("LOG_EFFECT_ROW", e.to_string()))?,
                ),
                Some("outcome") => {
                    if let Some(id) = payload["outcome"]["effect_id"].as_str() {
                        done.insert(id.to_owned());
                    }
                }
                _ => {}
            }
        }
        let mut out = Vec::new();
        for intent in intents {
            if done.contains(&intent.effect_id) {
                out.push(EffectRecovery::Completed { effect_id: intent.effect_id });
                continue;
            }
            let pointer = self.pointer(&intent.idempotency_key);
            match fs::read_to_string(&pointer) {
                Ok(digest) => {
                    self.log.blob(&digest)?;
                    self.observe(&EffectOutcome {
                        effect_id: intent.effect_id.clone(),
                        status: "RECOVERED_FROM_STORE".into(),
                        output_digest: digest.clone(),
                        wall_end,
                    })?;
                    out.push(EffectRecovery::RecoveredFromStore {
                        effect_id: intent.effect_id,
                        output_digest: digest,
                    });
                }
                Err(_) => out.push(EffectRecovery::Orphan { effect_id: intent.effect_id }),
            }
        }
        Ok(out)
    }
}
