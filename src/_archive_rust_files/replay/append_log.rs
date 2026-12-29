//! Append-only hash-chained JSONL decision log (`AppendLogV1`).
//!
//! One record per line; each record seals `{sequence, parent_sha256, payload}`
//! under SHA-256 (the same digest discipline as
//! [`crate::dual_trace_memory::TraceEventV1`]). [`AppendLogV1::open`] replays
//! and verifies the FULL chain before returning, so a tampered, truncated,
//! reordered, or blank-padded file is a typed refusal â€” never silently
//! accepted state. Unlike [`crate::trace_writer`] (whole-file-immutable
//! artifacts), an `AppendLogV1` file GROWS: records are appended, existing
//! bytes are never rewritten, and every append is fsynced before it is
//! acknowledged.
//!
//! Diagnostic machinery only â€” appending a record mints no authority.

use std::fs::{self, File, OpenOptions};
use std::io::{self, BufRead, BufReader, Write as _};
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

/// Failure opening or appending to an append-only log.
#[derive(Debug, thiserror::Error)]
pub enum AppendLogError {
    /// Filesystem failure reading, creating, or syncing the log.
    #[error("append log io at {path}: {source}")]
    Io {
        path: String,
        #[source]
        source: io::Error,
    },
    /// A payload or record could not be serialized to canonical JSON.
    #[error("append log serialize: {0}")]
    Serialize(String),
    /// A line failed to parse as a sealed record (includes torn tails).
    #[error("append log corrupt record at line {line_number}: {reason}")]
    CorruptRecord { line_number: usize, reason: String },
    /// A parsed record does not extend the chain (sequence, parent, or digest).
    #[error("append log chain violation at line {line_number}: {reason}")]
    ChainViolation { line_number: usize, reason: String },
    /// A payload carries a JSON number that is not an integer. The log is
    /// exact: a decimal or exponent number is refused, never stored.
    /// `line_number` is `None` for a refused append, `Some` for a read.
    #[error("append log non-integer number at JSON pointer {pointer} (line {line_number:?})")]
    NonIntegerNumber {
        line_number: Option<usize>,
        pointer: String,
    },
    /// A run-genesis input is empty or contains a NUL byte, which would make
    /// the NUL-separated genesis material ambiguous.
    #[error("append log genesis input refused: {0}")]
    GenesisInput(&'static str),
    /// The log does not have the length and head an independent holder pinned.
    #[error("append log head mismatch: expected {expected_len} records with head {expected_head:?}, found {actual_len} with head {actual_head:?}")]
    HeadMismatch {
        expected_len: u64,
        expected_head: Option<String>,
        actual_len: u64,
        actual_head: Option<String>,
    },
}

/// Return the JSON pointer of the first number in `value` that is not an
/// integer (`is_i64` or `is_u64`), or `None` when every number is an integer.
fn first_non_integer_number(value: &serde_json::Value, at: &mut String) -> Option<String> {
    match value {
        serde_json::Value::Number(number) => {
            if number.is_i64() || number.is_u64() {
                None
            } else {
                Some(if at.is_empty() {
                    "/".to_string()
                } else {
                    at.clone()
                })
            }
        }
        serde_json::Value::Array(items) => items.iter().enumerate().find_map(|(index, item)| {
            let mark = at.len();
            at.push_str(&format!("/{index}"));
            let found = first_non_integer_number(item, at);
            at.truncate(mark);
            found
        }),
        serde_json::Value::Object(fields) => fields.iter().find_map(|(key, item)| {
            let mark = at.len();
            at.push('/');
            at.push_str(&key.replace('~', "~0").replace('/', "~1"));
            let found = first_non_integer_number(item, at);
            at.truncate(mark);
            found
        }),
        _ => None,
    }
}

fn require_integer_numbers(
    payload: &serde_json::Value,
    line_number: Option<usize>,
) -> Result<(), AppendLogError> {
    match first_non_integer_number(payload, &mut String::new()) {
        None => Ok(()),
        Some(pointer) => Err(AppendLogError::NonIntegerNumber {
            line_number,
            pointer,
        }),
    }
}

/// Domain-separated chain root for one run:
/// `sha256(domain || 0x00 || run_nonce || 0x00 || custody_digest)`, hex.
///
/// Two runs with different nonces or custody digests get different roots, so
/// a record spliced from another run's log fails at line 1 when the log is
/// opened with [`AppendLogV1::open_with_genesis`]. Empty inputs and inputs
/// containing a NUL byte are refused.
pub fn run_genesis_sha256(
    domain: &[u8],
    run_nonce: &[u8],
    custody_digest: &[u8],
) -> Result<String, AppendLogError> {
    for (name, part) in [
        ("domain", domain),
        ("run_nonce", run_nonce),
        ("custody_digest", custody_digest),
    ] {
        if part.is_empty() {
            return Err(AppendLogError::GenesisInput(match name {
                "domain" => "domain is empty",
                "run_nonce" => "run_nonce is empty",
                _ => "custody_digest is empty",
            }));
        }
        if part.contains(&0) {
            return Err(AppendLogError::GenesisInput(match name {
                "domain" => "domain contains NUL",
                "run_nonce" => "run_nonce contains NUL",
                _ => "custody_digest contains NUL",
            }));
        }
    }
    let mut hasher = Sha256::new();
    hasher.update(domain);
    hasher.update([0u8]);
    hasher.update(run_nonce);
    hasher.update([0u8]);
    hasher.update(custody_digest);
    Ok(hex_lower(&hasher.finalize()))
}

fn hex_lower(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        let _ = write!(out, "{byte:02x}");
    }
    out
}

/// One sealed record: position, parent digest, opaque JSON payload, and the
/// SHA-256 over the first three (hex, lowercase).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AppendLogRecordV1 {
    pub sequence: u64,
    pub parent_sha256: Option<String>,
    pub payload: serde_json::Value,
    pub record_sha256: String,
}

/// Digest material â€” the record minus its own digest.
#[derive(Serialize)]
struct RecordMaterialV1<'a> {
    sequence: u64,
    parent_sha256: &'a Option<String>,
    payload: &'a serde_json::Value,
}

impl AppendLogRecordV1 {
    fn seal(
        sequence: u64,
        parent_sha256: Option<String>,
        payload: serde_json::Value,
    ) -> Result<Self, AppendLogError> {
        require_integer_numbers(&payload, None)?;
        let record_sha256 = hash_material(&RecordMaterialV1 {
            sequence,
            parent_sha256: &parent_sha256,
            payload: &payload,
        })?;
        Ok(Self {
            sequence,
            parent_sha256,
            payload,
            record_sha256,
        })
    }

    fn expected_sha256(&self) -> Result<String, AppendLogError> {
        hash_material(&RecordMaterialV1 {
            sequence: self.sequence,
            parent_sha256: &self.parent_sha256,
            payload: &self.payload,
        })
    }
}

fn hash_material(material: &RecordMaterialV1<'_>) -> Result<String, AppendLogError> {
    let bytes = serde_json::to_vec(material)
        .map_err(|error| AppendLogError::Serialize(error.to_string()))?;
    let mut hasher = Sha256::new();
    hasher.update(&bytes);
    Ok(hex_lower(&hasher.finalize()))
}

/// An open, chain-verified, append-only JSONL log.
#[derive(Debug)]
pub struct AppendLogV1 {
    path: PathBuf,
    file: File,
    head_sha256: Option<String>,
    next_sequence: u64,
}

impl AppendLogV1 {
    /// Open (creating parents and the file if absent), verify the ENTIRE
    /// chain, and return the log plus every previously persisted record in
    /// order. Any corruption is a typed refusal and nothing is returned.
    fn parse_and_verify_line(
        line_number: usize,
        line: &str,
        next_sequence: u64,
        head_sha256: &Option<String>,
    ) -> Result<AppendLogRecordV1, AppendLogError> {
        if line.trim().is_empty() {
            // Appends never write blank lines; one here means the file
            // was edited or torn. Refuse rather than resynchronize.
            return Err(AppendLogError::CorruptRecord {
                line_number,
                reason: "blank line in append-only log".to_string(),
            });
        }
        let record: AppendLogRecordV1 =
            serde_json::from_str(line).map_err(|error| AppendLogError::CorruptRecord {
                line_number,
                reason: format!("unparseable record (torn tail?): {error}"),
            })?;
        require_integer_numbers(&record.payload, Some(line_number))?;
        if record.sequence != next_sequence {
            return Err(AppendLogError::ChainViolation {
                line_number,
                reason: format!(
                    "sequence {} where {} was required",
                    record.sequence, next_sequence
                ),
            });
        }
        if &record.parent_sha256 != head_sha256 {
            return Err(AppendLogError::ChainViolation {
                line_number,
                reason: "parent digest does not match prior record".to_string(),
            });
        }
        let expected = record.expected_sha256()?;
        if expected != record.record_sha256 {
            return Err(AppendLogError::ChainViolation {
                line_number,
                reason: "record digest does not match sealed material".to_string(),
            });
        }
        Ok(record)
    }

    pub fn open(path: PathBuf) -> Result<(Self, Vec<AppendLogRecordV1>), AppendLogError> {
        Self::open_with_root(path, None)
    }

    /// Like [`AppendLogV1::open`], but record 0 must name `genesis_sha256`
    /// (see [`run_genesis_sha256`]) as its parent, and a first append on an
    /// empty log seals that parent. A log started under another root is a
    /// typed [`AppendLogError::ChainViolation`] at line 1.
    pub fn open_with_genesis(
        path: PathBuf,
        genesis_sha256: String,
    ) -> Result<(Self, Vec<AppendLogRecordV1>), AppendLogError> {
        Self::open_with_root(path, Some(genesis_sha256))
    }

    fn open_with_root(
        path: PathBuf,
        root: Option<String>,
    ) -> Result<(Self, Vec<AppendLogRecordV1>), AppendLogError> {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|source| io_error(parent, source))?;
            }
        }

        let mut records: Vec<AppendLogRecordV1> = Vec::new();
        let mut head_sha256: Option<String> = root;
        let mut next_sequence: u64 = 0;

        if path.exists() {
            let reader =
                BufReader::new(File::open(&path).map_err(|source| io_error(&path, source))?);
            for (index, line) in reader.lines().enumerate() {
                let line_number = index + 1;
                let line = line.map_err(|source| io_error(&path, source))?;
                let record =
                    Self::parse_and_verify_line(line_number, &line, next_sequence, &head_sha256)?;
                head_sha256 = Some(record.record_sha256.clone());
                next_sequence += 1;
                records.push(record);
            }
        }

        let file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path)
            .map_err(|source| io_error(&path, source))?;

        let log = Self {
            path,
            file,
            head_sha256,
            next_sequence,
        };
        Ok((log, records))
    }

    /// Seal `payload` onto the chain, append one line, and fsync BEFORE
    /// acknowledging. On error the in-memory cursor is unchanged.
    pub fn append(
        &mut self,
        payload: serde_json::Value,
    ) -> Result<AppendLogRecordV1, AppendLogError> {
        let record =
            AppendLogRecordV1::seal(self.next_sequence, self.head_sha256.clone(), payload)?;
        let mut line = serde_json::to_string(&record)
            .map_err(|error| AppendLogError::Serialize(error.to_string()))?;
        line.push('\n');
        self.file
            .write_all(line.as_bytes())
            .map_err(|source| io_error(&self.path, source))?;
        self.file
            .sync_all()
            .map_err(|source| io_error(&self.path, source))?;
        self.head_sha256 = Some(record.record_sha256.clone());
        self.next_sequence += 1;
        Ok(record)
    }

    /// Digest of the most recent record (`None` on an empty log opened
    /// without a genesis; the genesis itself on an empty log opened with one).
    pub fn head_sha256(&self) -> Option<&str> {
        self.head_sha256.as_deref()
    }

    /// Refuse unless the log has exactly `expected_len` records and head
    /// `expected_head`, as pinned by a holder outside the file. A chain that
    /// verifies on its own can still be a truncated copy; this catches it.
    pub fn verify_head(
        &self,
        expected_len: u64,
        expected_head: Option<&str>,
    ) -> Result<(), AppendLogError> {
        if self.next_sequence == expected_len && self.head_sha256.as_deref() == expected_head {
            return Ok(());
        }
        Err(AppendLogError::HeadMismatch {
            expected_len,
            expected_head: expected_head.map(str::to_string),
            actual_len: self.next_sequence,
            actual_head: self.head_sha256.clone(),
        })
    }

    /// Count of persisted records.
    pub fn len(&self) -> u64 {
        self.next_sequence
    }

    /// True when no record has ever been appended.
    pub fn is_empty(&self) -> bool {
        self.next_sequence == 0
    }

    /// The backing file path.
    pub fn path(&self) -> &Path {
        &self.path
    }
}

fn io_error(path: &Path, source: io::Error) -> AppendLogError {
    AppendLogError::Io {
        path: path.display().to_string(),
        source,
    }
}

// Origin: omega_engine/crates_rs/engine_replay/src/append_log.rs
// Claim: urn:omega:crates_rs:omega-replay:append-log:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn temp_log_path(dir: &Path) -> PathBuf {
        dir.join(".intelligence").join("test_log_v1.jsonl")
    }

    #[test]
    fn open_empty_then_append_then_reopen_round_trips_payloads() {
        let dir = std::env::temp_dir().join(format!("append_log_rt_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let path = temp_log_path(&dir);

        let (mut log, existing) = AppendLogV1::open(path.clone()).expect("open fresh log");
        assert!(existing.is_empty());
        assert!(log.is_empty());
        assert_eq!(log.head_sha256(), None);

        let first = log.append(json!({"kind": "a", "n": 1})).expect("append 1");
        let second = log.append(json!({"kind": "b", "n": 2})).expect("append 2");
        assert_eq!(first.sequence, 0);
        assert_eq!(first.parent_sha256, None);
        assert_eq!(second.sequence, 1);
        assert_eq!(
            second.parent_sha256.as_deref(),
            Some(first.record_sha256.as_str())
        );
        assert_eq!(log.len(), 2);
        assert_eq!(log.head_sha256(), Some(second.record_sha256.as_str()));

        drop(log);
        let (reopened, records) = AppendLogV1::open(path.clone()).expect("reopen verified log");
        assert_eq!(records.len(), 2);
        assert_eq!(records[0].payload, json!({"kind": "a", "n": 1}));
        assert_eq!(records[1].payload, json!({"kind": "b", "n": 2}));
        assert_eq!(
            reopened.head_sha256(),
            Some(second.record_sha256.as_str()),
            "reopen must restore the chain head"
        );
        assert_eq!(reopened.len(), 2);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn append_after_reopen_extends_the_same_chain() {
        let dir = std::env::temp_dir().join(format!("append_log_ext_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let path = temp_log_path(&dir);

        let (mut log, _) = AppendLogV1::open(path.clone()).expect("open");
        let first = log.append(json!({"n": 1})).expect("append");
        drop(log);

        let (mut log, _) = AppendLogV1::open(path.clone()).expect("reopen");
        let second = log.append(json!({"n": 2})).expect("append after reopen");
        assert_eq!(second.sequence, 1);
        assert_eq!(
            second.parent_sha256.as_deref(),
            Some(first.record_sha256.as_str())
        );

        let (_, records) = AppendLogV1::open(path).expect("final verify");
        assert_eq!(records.len(), 2);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn tampered_payload_byte_is_a_typed_chain_violation() {
        let dir = std::env::temp_dir().join(format!("append_log_tamper_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let path = temp_log_path(&dir);

        let (mut log, _) = AppendLogV1::open(path.clone()).expect("open");
        log.append(json!({"amount": 1})).expect("append");
        drop(log);

        let contents = fs::read_to_string(&path).expect("read log");
        let tampered = contents.replace("\"amount\":1", "\"amount\":9");
        assert_ne!(contents, tampered, "tamper fixture must change bytes");
        fs::write(&path, tampered).expect("write tampered log");

        let error = AppendLogV1::open(path).expect_err("tampered log must refuse to open");
        assert!(
            matches!(error, AppendLogError::ChainViolation { line_number: 1, .. }),
            "expected ChainViolation at line 1, got {error:?}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn torn_tail_is_a_typed_corrupt_record() {
        let dir = std::env::temp_dir().join(format!("append_log_torn_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let path = temp_log_path(&dir);

        let (mut log, _) = AppendLogV1::open(path.clone()).expect("open");
        log.append(json!({"n": 1})).expect("append 1");
        log.append(json!({"n": 2})).expect("append 2");
        drop(log);

        let contents = fs::read_to_string(&path).expect("read log");
        let torn = &contents[..contents.len() - 10];
        fs::write(&path, torn).expect("write torn log");

        let error = AppendLogV1::open(path).expect_err("torn tail must refuse to open");
        assert!(
            matches!(error, AppendLogError::CorruptRecord { line_number: 2, .. }),
            "expected CorruptRecord at line 2, got {error:?}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn reordered_records_are_a_typed_chain_violation() {
        let dir = std::env::temp_dir().join(format!("append_log_reorder_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let path = temp_log_path(&dir);

        let (mut log, _) = AppendLogV1::open(path.clone()).expect("open");
        log.append(json!({"n": 1})).expect("append 1");
        log.append(json!({"n": 2})).expect("append 2");
        drop(log);

        let contents = fs::read_to_string(&path).expect("read log");
        let mut lines: Vec<&str> = contents.lines().collect();
        lines.swap(0, 1);
        fs::write(&path, format!("{}\n{}\n", lines[0], lines[1])).expect("write reordered");

        let error = AppendLogV1::open(path).expect_err("reordered log must refuse to open");
        assert!(
            matches!(error, AppendLogError::ChainViolation { line_number: 1, .. }),
            "expected ChainViolation at line 1, got {error:?}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn blank_interior_line_is_a_typed_corrupt_record() {
        let dir = std::env::temp_dir().join(format!("append_log_blank_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let path = temp_log_path(&dir);

        let (mut log, _) = AppendLogV1::open(path.clone()).expect("open");
        log.append(json!({"n": 1})).expect("append 1");
        drop(log);

        let mut contents = fs::read_to_string(&path).expect("read log");
        contents.push('\n');
        contents.push('\n');
        fs::write(&path, contents).expect("write blank-padded log");

        let error = AppendLogV1::open(path).expect_err("blank-padded log must refuse to open");
        assert!(
            matches!(error, AppendLogError::CorruptRecord { line_number: 2, .. }),
            "expected CorruptRecord at line 2, got {error:?}"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod exactness_and_root_tests {
    //! Negative controls carried over from the 099 governed-agents tape
    //! (tickets ANOM-INT-020, 021, 023). AuthorityEffect: None.
    use super::*;
    use serde_json::json;

    fn fresh(name: &str) -> (tempfile::TempDir, PathBuf) {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join(format!("{name}.jsonl"));
        (dir, path)
    }

    #[test]
    fn append_refuses_non_integer_number_payload() {
        let (_dir, path) = fresh("float_append");
        let (mut log, _) = AppendLogV1::open(path.clone()).expect("open");
        let error = log
            .append(serde_json::from_str(r#"{"ok": 1, "nested": [{"x": 0.5}]}"#).expect("fixture"))
            .unwrap_err();
        match error {
            AppendLogError::NonIntegerNumber {
                line_number,
                pointer,
            } => {
                assert_eq!(line_number, None);
                assert_eq!(pointer, "/nested/0/x");
            }
            other => panic!("expected NonIntegerNumber, got {other:?}"),
        }
        assert_eq!(log.len(), 0);
        assert_eq!(fs::metadata(&path).expect("metadata").len(), 0);
        assert!(log.append(json!({"big": u64::MAX, "neg": -7})).is_ok());
    }

    #[test]
    fn open_refuses_line_with_non_integer_number() {
        let (_dir, path) = fresh("float_read");
        let (mut log, _) = AppendLogV1::open(path.clone()).expect("open");
        log.append(json!({"n": 1})).expect("integer append");
        drop(log);
        // Hand-seal a record with a decimal, digest consistent, as a foreign writer would.
        let head = AppendLogV1::open(path.clone())
            .expect("reopen")
            .0
            .head_sha256()
            .map(str::to_string);
        let payload: serde_json::Value =
            serde_json::from_str(r#"{"cost": 0.25}"#).expect("fixture");
        let digest = hash_material(&RecordMaterialV1 {
            sequence: 1,
            parent_sha256: &head,
            payload: &payload,
        })
        .expect("digest");
        let line = serde_json::to_string(&json!({
            "sequence": 1, "parent_sha256": head, "payload": payload, "record_sha256": digest
        }))
        .expect("line");
        let mut file = OpenOptions::new()
            .append(true)
            .open(&path)
            .expect("append handle");
        writeln!(file, "{line}").expect("write");
        match AppendLogV1::open(path).unwrap_err() {
            AppendLogError::NonIntegerNumber {
                line_number,
                pointer,
            } => {
                assert_eq!(line_number, Some(2));
                assert_eq!(pointer, "/cost");
            }
            other => panic!("expected NonIntegerNumber, got {other:?}"),
        }
    }

    #[test]
    fn exponent_number_is_refused() {
        let (_dir, path) = fresh("exponent");
        let (mut log, _) = AppendLogV1::open(path).expect("open");
        let value: serde_json::Value = serde_json::from_str(r#"{"x": 1e3}"#).expect("parse");
        assert!(matches!(
            log.append(value),
            Err(AppendLogError::NonIntegerNumber { .. })
        ));
    }

    #[test]
    fn run_genesis_sha256_matches_vector() {
        // Vector from the 099 tape rule: sha256(b"GAP007-ALPHA-TAPE\0" + nonce + b"\0" + custody),
        // computed once with Python hashlib.
        let custody = "ab".repeat(32);
        let root = run_genesis_sha256(b"GAP007-ALPHA-TAPE", b"run-0001", custody.as_bytes())
            .expect("genesis");
        assert_eq!(
            root,
            "4dc48dcd111c6f22d9dab904af1f1fa633c7df9ae867c32d2a196bc72457c135"
        );
        assert!(matches!(
            run_genesis_sha256(b"d", b"", b"c"),
            Err(AppendLogError::GenesisInput(_))
        ));
        assert!(matches!(
            run_genesis_sha256(b"d", b"a\0b", b"c"),
            Err(AppendLogError::GenesisInput(_))
        ));
    }

    #[test]
    fn spliced_log_from_other_run_is_refused() {
        let (_dir_a, path_a) = fresh("run_a");
        let (_dir_b, path_b) = fresh("run_b");
        let custody = "cd".repeat(32);
        let root_a = run_genesis_sha256(b"omega-replay", b"run-a", custody.as_bytes()).expect("a");
        let root_b = run_genesis_sha256(b"omega-replay", b"run-b", custody.as_bytes()).expect("b");
        assert_ne!(root_a, root_b);
        let (mut log_b, _) =
            AppendLogV1::open_with_genesis(path_b.clone(), root_b.clone()).expect("open b");
        let first = log_b.append(json!({"step": 0})).expect("append b");
        assert_eq!(first.parent_sha256.as_deref(), Some(root_b.as_str()));
        drop(log_b);
        // B's records under A's root: refused at line 1.
        fs::copy(&path_b, &path_a).expect("splice");
        match AppendLogV1::open_with_genesis(path_a.clone(), root_a).unwrap_err() {
            AppendLogError::ChainViolation { line_number, .. } => assert_eq!(line_number, 1),
            other => panic!("expected ChainViolation, got {other:?}"),
        }
        // And a rooted log is not mistaken for an unrooted one.
        assert!(matches!(
            AppendLogV1::open(path_a),
            Err(AppendLogError::ChainViolation { line_number: 1, .. })
        ));
        assert!(AppendLogV1::open_with_genesis(path_b, root_b).is_ok());
    }

    #[test]
    fn truncated_log_fails_external_head() {
        let (_dir, path) = fresh("truncate");
        let (mut log, _) = AppendLogV1::open(path.clone()).expect("open");
        for step in 0..3 {
            log.append(json!({"step": step})).expect("append");
        }
        let pinned_len = log.len();
        let pinned_head = log.head_sha256().map(str::to_string);
        drop(log);
        let text = fs::read_to_string(&path).expect("read");
        let kept: Vec<&str> = text.lines().take(2).collect();
        fs::write(&path, format!("{}\n", kept.join("\n"))).expect("truncate");
        // The shorter chain verifies on its own ...
        let (shorter, _) = AppendLogV1::open(path).expect("shorter chain opens");
        assert_eq!(shorter.len(), 2);
        // ... but not against the independently held pin, by length or by head.
        assert!(matches!(
            shorter.verify_head(pinned_len, pinned_head.as_deref()),
            Err(AppendLogError::HeadMismatch { .. })
        ));
        assert!(matches!(
            shorter.verify_head(2, pinned_head.as_deref()),
            Err(AppendLogError::HeadMismatch { .. })
        ));
        assert!(matches!(
            shorter.verify_head(pinned_len, shorter.head_sha256()),
            Err(AppendLogError::HeadMismatch { .. })
        ));
        assert!(shorter.verify_head(2, shorter.head_sha256()).is_ok());
    }

    #[test]
    fn middle_record_removed_is_a_chain_violation() {
        let (_dir, path) = fresh("middle");
        let (mut log, _) = AppendLogV1::open(path.clone()).expect("open");
        for step in 0..3 {
            log.append(json!({"step": step})).expect("append");
        }
        drop(log);
        let text = fs::read_to_string(&path).expect("read");
        let lines: Vec<&str> = text.lines().collect();
        fs::write(&path, format!("{}\n{}\n", lines[0], lines[2])).expect("drop middle");
        assert!(matches!(
            AppendLogV1::open(path),
            Err(AppendLogError::ChainViolation { line_number: 2, .. })
        ));
    }
}
