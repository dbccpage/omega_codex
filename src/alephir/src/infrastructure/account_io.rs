//! File measurement for `aleph-ir account` (ALEPHIR_REFACTOR_004).
//!
//! AuthorityEffect: None.
//!
//! Reads the account manifest, measures every listed file (bytes, SHA-256),
//! collects every `*.lean` file under the source root (sorted by relative
//! path with `/` separators, so Windows and Linux order the same), and
//! compresses with zlib level 9 and zstd level 19. Paths in the manifest are
//! relative to the manifest's directory unless absolute. The optional
//! `lean` binary is run with `--version` to measure the toolchain.

use crate::domain::accounting::{
    sha256_hex, AccountInput, MeasuredFile, SourceBaseline, SourceInput, ACCOUNT_MANIFEST_SCHEMA,
    ZLIB_LEVEL, ZSTD_LEVEL,
};
use crate::infrastructure::jsonl::{parse_json_bounded, MAX_JSON_DEPTH};
use crate::outcome::{EngineError, RefusalReason};
use serde_json::{Map, Value};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A manifest problem the caller must fix: refused (exit 11), not an
/// infrastructure error.
pub enum ManifestProblem {
    Refused(RefusalReason),
    Error(EngineError),
}

fn refused(code: &str, detail: impl Into<String>) -> ManifestProblem {
    ManifestProblem::Refused(RefusalReason::new(code, detail))
}

pub fn zlib9_len(bytes: &[u8]) -> Result<u64, EngineError> {
    let mut enc = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::new(ZLIB_LEVEL));
    enc.write_all(bytes)
        .map_err(|e| EngineError::new("compress-failed", e.to_string()))?;
    let out = enc
        .finish()
        .map_err(|e| EngineError::new("compress-failed", e.to_string()))?;
    Ok(out.len() as u64)
}

pub fn zstd19_len(bytes: &[u8]) -> Result<u64, EngineError> {
    zstd::stream::encode_all(bytes, ZSTD_LEVEL)
        .map(|v| v.len() as u64)
        .map_err(|e| EngineError::new("compress-failed", e.to_string()))
}

fn resolve(base: &Path, raw: &str) -> PathBuf {
    let p = Path::new(raw);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        base.join(p)
    }
}

fn measure(
    base: &Path,
    entry: &Value,
    default_role: &str,
) -> Result<(MeasuredFile, Vec<u8>), ManifestProblem> {
    let (path, role, declared) = match entry {
        Value::String(s) => (s.clone(), default_role.to_string(), None),
        Value::Object(o) => {
            let Some(path) = o.get("path").and_then(Value::as_str) else {
                return Err(refused("manifest-schema", "cost entry without path"));
            };
            let role = o
                .get("role")
                .and_then(Value::as_str)
                .unwrap_or(default_role)
                .to_string();
            let declared = match o.get("sha256") {
                None | Some(Value::Null) => None,
                Some(Value::String(s)) => Some(s.clone()),
                Some(_) => return Err(refused("manifest-schema", "sha256 must be a string")),
            };
            (path.to_string(), role, declared)
        }
        _ => {
            return Err(refused(
                "manifest-schema",
                "cost entry must be a path or object",
            ))
        }
    };
    let bytes = crate::infrastructure::memory_cap::read_capped("account: cost entry", resolve(base, &path))
        .map_err(|e| refused("cost-entry-unreadable", format!("{path}: {e}")))?;
    Ok((
        MeasuredFile {
            path: path.replace('\\', "/"),
            role,
            bytes: bytes.len() as u64,
            sha256: sha256_hex(&bytes),
            declared_sha256: declared,
        },
        bytes,
    ))
}

fn collect_lean(
    root: &Path,
    dir: &Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), EngineError> {
    let entries = fs::read_dir(dir).map_err(|e| {
        EngineError::new("source-root-unreadable", format!("{}: {e}", dir.display()))
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| EngineError::new("source-root-unreadable", e.to_string()))?;
        let path = entry.path();
        let kind = entry
            .file_type()
            .map_err(|e| EngineError::new("source-root-unreadable", e.to_string()))?;
        if kind.is_dir() {
            collect_lean(root, &path, out)?;
        } else if kind.is_file() && path.extension().and_then(|e| e.to_str()) == Some("lean") {
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            out.push((rel, path));
        }
    }
    Ok(())
}

/// Counts bytes written and keeps none: compressed lengths of a stream far
/// larger than memory.
struct CountingSink(u64);

impl Write for CountingSink {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.0 += buf.len() as u64;
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Streamed (memory cap): the concatenation is fed to the zlib and zstd
/// encoders file by file and only compressed lengths are kept, so the
/// source tree can be larger than memory. Same bytes in, same lengths out
/// as compressing the concatenation in one buffer.
pub fn source_baseline(root: &Path) -> Result<SourceInput, EngineError> {
    let mut files = Vec::new();
    collect_lean(root, root, &mut files)?;
    if files.is_empty() {
        return Ok(SourceInput::Empty);
    }
    files.sort();
    let cf = |e: std::io::Error| EngineError::new("compress-failed", e.to_string());
    let mut zlib_cat =
        flate2::write::ZlibEncoder::new(CountingSink(0), flate2::Compression::new(ZLIB_LEVEL));
    let mut zstd_cat = zstd::stream::write::Encoder::new(CountingSink(0), ZSTD_LEVEL).map_err(cf)?;
    let mut raw_bytes = 0u64;
    let mut listing = String::new();
    let (mut zlib_each, mut zstd_each) = (0u64, 0u64);
    for (rel, path) in &files {
        if let Ok(m) = fs::metadata(path) {
            crate::infrastructure::memory_cap::admit_bytes(&format!("account: {rel}"), m.len(), 3)?;
        }
        let bytes = fs::read(path)
            .map_err(|e| EngineError::new("source-unreadable", format!("{rel}: {e}")))?;
        zlib_each = zlib_each.saturating_add(zlib9_len(&bytes)?);
        zstd_each = zstd_each.saturating_add(zstd19_len(&bytes)?);
        listing.push_str(&format!("{rel}\t{}\n", sha256_hex(&bytes)));
        zlib_cat.write_all(&bytes).map_err(cf)?;
        zstd_cat.write_all(&bytes).map_err(cf)?;
        raw_bytes += bytes.len() as u64;
    }
    let zlib9_concat_bytes = zlib_cat.finish().map_err(cf)?.0;
    let zstd19_concat_bytes = zstd_cat.finish().map_err(cf)?.0;
    Ok(SourceInput::Measured(SourceBaseline {
        status: "measured",
        file_count: files.len() as u64,
        raw_bytes,
        zlib9_concat_bytes,
        zstd19_concat_bytes,
        zlib9_per_file_bytes: zlib_each,
        zstd19_per_file_bytes: zstd_each,
        files_sha256: sha256_hex(listing.as_bytes()),
    }))
}

/// `lean --version`, trimmed; this is the measured accounting toolchain.
pub fn measure_toolchain(lean: &Path) -> Result<String, EngineError> {
    let out = Command::new(lean)
        .arg("--version")
        .output()
        .map_err(|e| EngineError::new("lean-unavailable", e.to_string()))?;
    if !out.status.success() {
        return Err(EngineError::new(
            "lean-unavailable",
            "lean --version failed",
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn opt_str(m: &Map<String, Value>, key: &str) -> Result<Option<String>, ManifestProblem> {
    match m.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => Ok(Some(s.clone())),
        Some(_) => Err(refused(
            "manifest-schema",
            format!("{key} must be a string"),
        )),
    }
}

/// Read the manifest and measure everything it names.
pub fn load_account_input(
    manifest_path: &Path,
    lean: Option<&Path>,
) -> Result<AccountInput, ManifestProblem> {
    let text = fs::read_to_string(manifest_path).map_err(|e| {
        ManifestProblem::Error(EngineError::new("manifest-unreadable", e.to_string()))
    })?;
    let value = parse_json_bounded(&text, MAX_JSON_DEPTH)
        .map_err(|e| refused("manifest-schema", e.to_string()))?;
    let Some(m) = value.as_object() else {
        return Err(refused("manifest-schema", "manifest is not an object"));
    };
    if m.get("schema").and_then(Value::as_str) != Some(ACCOUNT_MANIFEST_SCHEMA) {
        return Err(refused("manifest-schema", "schema"));
    }
    let base = manifest_path
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    let mode_raw = opt_str(m, "mode")?.unwrap_or_default();
    let claims_verified = match m.get("claims") {
        None | Some(Value::Null) => false,
        Some(Value::Object(c)) => match c.get("verified_mathematical_consolidation") {
            None | Some(Value::Bool(false)) => false,
            Some(Value::Bool(true)) => true,
            Some(_) => return Err(refused("manifest-schema", "claim must be a boolean")),
        },
        Some(_) => return Err(refused("manifest-schema", "claims must be an object")),
    };
    let source = match opt_str(m, "source_root")? {
        Some(root) => source_baseline(&resolve(&base, &root)).map_err(ManifestProblem::Error)?,
        None => SourceInput::Absent(opt_str(m, "source_absent_reason")?),
    };
    let mut blobs = Vec::new();
    let archive = match m.get("archive") {
        None | Some(Value::Null) => None,
        Some(entry) => {
            let (file, bytes) = measure(&base, entry, "archive")?;
            blobs.push(bytes);
            Some(file)
        }
    };
    let list = |key: &str| -> Result<Vec<Value>, ManifestProblem> {
        match m.get(key) {
            None | Some(Value::Null) => Ok(Vec::new()),
            Some(Value::Array(a)) => Ok(a.clone()),
            Some(_) => Err(refused("manifest-schema", format!("{key} must be a list"))),
        }
    };
    let mut shared = Vec::new();
    for entry in list("shared_infrastructure")? {
        shared.push(measure(&base, &entry, "shared")?.0);
    }
    let mut incremental = Vec::new();
    for entry in list("incremental_corpus")? {
        let (file, bytes) = measure(&base, &entry, "incremental")?;
        blobs.push(bytes);
        incremental.push(file);
    }
    let literal_jsonl = match m.get("literal_jsonl") {
        None | Some(Value::Null) => None,
        Some(entry) => Some(measure(&base, entry, "literal-jsonl")?.0),
    };
    let (replay_receipt, receipt_file) = match opt_str(m, "replay_receipt")? {
        None => (None, None),
        Some(path) => {
            let bytes = crate::infrastructure::memory_cap::read_capped("account: replay receipt", resolve(&base, &path))
                .map_err(|e| refused("replay-receipt-missing", format!("{path}: {e}")))?;
            let text = String::from_utf8(bytes.clone())
                .map_err(|e| refused("replay-receipt-schema", e.to_string()))?;
            let value = parse_json_bounded(&text, MAX_JSON_DEPTH)
                .map_err(|e| refused("replay-receipt-schema", e.to_string()))?;
            let file = MeasuredFile {
                path: path.replace('\\', "/"),
                role: "replay-receipt".to_string(),
                bytes: bytes.len() as u64,
                sha256: sha256_hex(&bytes),
                declared_sha256: None,
            };
            blobs.push(bytes);
            (Some(value), Some(file))
        }
    };
    let concat: Vec<u8> = blobs.concat();
    let mut loss_ledger = Vec::new();
    for item in list("loss_ledger")? {
        match item {
            Value::String(s) => loss_ledger.push(s),
            _ => {
                return Err(refused(
                    "manifest-schema",
                    "loss_ledger items must be strings",
                ))
            }
        }
    }
    let observed_toolchain = match lean {
        Some(bin) => Some(measure_toolchain(bin).map_err(ManifestProblem::Error)?),
        None => None,
    };
    Ok(AccountInput {
        mode_raw,
        claims_verified,
        declared_toolchain: opt_str(m, "toolchain")?,
        observed_toolchain,
        source,
        archive,
        shared,
        incremental,
        literal_jsonl,
        incremental_zlib9_bytes: zlib9_len(&concat).map_err(ManifestProblem::Error)?,
        incremental_zstd19_bytes: zstd19_len(&concat).map_err(ManifestProblem::Error)?,
        replay_receipt,
        receipt_file,
        demand: opt_str(m, "demand")?,
        loss_ledger,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The streamed baseline must give the same lengths as compressing the
    /// concatenation in one buffer (the pre-cap code path).
    #[test]
    fn streamed_concat_lengths_equal_one_buffer() {
        let dir = std::env::temp_dir().join(format!("aleph_acct_stream_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("A")).unwrap();
        let mut concat = Vec::new();
        // Mixed sizes, over several zstd/deflate blocks, with cross-file repeats.
        for (i, n) in [1usize, 700, 131_073, 5, 300_000, 2_000_001].iter().enumerate() {
            let body: Vec<u8> = (0..*n).map(|k| b"theorem foo : a = a := rfl\n"[(k * 7 + i) % 27]).collect();
            let rel = format!("A/f{i}.lean");
            fs::write(dir.join(&rel), &body).unwrap();
        }
        let mut names: Vec<String> = (0..6).map(|i| format!("A/f{i}.lean")).collect();
        names.sort();
        for rel in &names {
            concat.extend(fs::read(dir.join(rel)).unwrap());
        }
        let SourceInput::Measured(b) = source_baseline(&dir).unwrap() else { panic!("empty") };
        assert_eq!(b.raw_bytes, concat.len() as u64);
        assert_eq!(b.zlib9_concat_bytes, zlib9_len(&concat).unwrap());
        assert_eq!(b.zstd19_concat_bytes, zstd19_len(&concat).unwrap());
        let _ = fs::remove_dir_all(&dir);
    }
}
