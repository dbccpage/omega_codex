//! Source-tree walk and per-file read for `aleph-ir sync`.
//!
//! AuthorityEffect: None.
//!
//! Walk semantics mirror the Python reference `Inventory._walk`
//! (`os.walk(root, onerror=raise)`, sorted, `followlinks=False`): a
//! symlink to a directory is neither descended nor listed as a file; a
//! symlink to a file (or a broken symlink) is listed as a file and read
//! through, so a broken one fails the walk like Python. Any directory or
//! read error aborts the run: an incomplete snapshot must never
//! reconcile deletions.

use crate::domain::import_header::parse_import_facts;
use crate::domain::inventory::{canon_module, module_of};
use crate::outcome::EngineError;
use sha2::{Digest, Sha256};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::UNIX_EPOCH;

/// One walked file: identity by path, cheap stat facts only.
#[derive(Clone, Debug)]
pub struct WalkedFile {
    /// Root-relative path with `/` separators.
    pub rel: String,
    pub size: i64,
    pub mtime_ns: i64,
}

fn io_err(path: &Path, e: std::io::Error) -> EngineError {
    EngineError::new("io-error", format!("{}: {e}", path.display()))
}

/// Nanoseconds since the Unix epoch (negative before it).
pub fn mtime_ns(meta: &fs::Metadata) -> i64 {
    match meta.modified() {
        Ok(t) => match t.duration_since(UNIX_EPOCH) {
            Ok(d) => i64::try_from(d.as_nanos()).unwrap_or(i64::MAX),
            Err(e) => -i64::try_from(e.duration().as_nanos()).unwrap_or(i64::MAX),
        },
        Err(_) => 0,
    }
}

fn rel_join(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_owned()
    } else {
        format!("{prefix}/{name}")
    }
}

/// Iterative sorted walk. `exclude` holds absolute real paths never listed
/// (the sync database and its journal files).
pub fn walk_tree(root: &Path, exclude: &[PathBuf]) -> Result<Vec<WalkedFile>, EngineError> {
    let mut out = Vec::new();
    let mut stack: Vec<(PathBuf, String)> = vec![(root.to_path_buf(), String::new())];
    while let Some((dir, prefix)) = stack.pop() {
        let mut entries: Vec<(String, fs::DirEntry)> = Vec::new();
        for entry in fs::read_dir(&dir).map_err(|e| io_err(&dir, e))? {
            let entry = entry.map_err(|e| io_err(&dir, e))?;
            let name = entry.file_name().into_string().map_err(|raw| {
                EngineError::new(
                    "non-utf8-path",
                    format!("{}: {:?} is not UTF-8", dir.display(), raw),
                )
            })?;
            entries.push((name, entry));
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        let mut subdirs: Vec<(PathBuf, String)> = Vec::new();
        for (name, entry) in entries {
            let path = entry.path();
            let ftype = entry.file_type().map_err(|e| io_err(&path, e))?;
            let rel = rel_join(&prefix, &name);
            if ftype.is_dir() {
                subdirs.push((path, rel));
                continue;
            }
            if ftype.is_symlink() {
                if let Ok(target) = fs::metadata(&path) {
                    if target.is_dir() {
                        continue; // os.walk lists it as a dir but never descends
                    }
                    if exclude.iter().any(|x| x == &path) {
                        continue;
                    }
                    out.push(WalkedFile {
                        rel,
                        size: i64::try_from(target.len()).unwrap_or(i64::MAX),
                        mtime_ns: mtime_ns(&target),
                    });
                    continue;
                }
                // Broken symlink: listed, and the read fails the run.
                out.push(WalkedFile {
                    rel,
                    size: -1,
                    mtime_ns: 0,
                });
                continue;
            }
            if exclude.iter().any(|x| x == &path) {
                continue;
            }
            let meta = entry.metadata().map_err(|e| io_err(&path, e))?;
            out.push(WalkedFile {
                rel,
                size: i64::try_from(meta.len()).unwrap_or(i64::MAX),
                mtime_ns: mtime_ns(&meta),
            });
        }
        // Depth-first in sorted order: push in reverse so the smallest
        // name is visited first. Order does not affect results.
        for sub in subdirs.into_iter().rev() {
            stack.push(sub);
        }
    }
    out.sort_by(|a, b| a.rel.cmp(&b.rel));
    Ok(out)
}

/// Facts extracted from one file read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileFacts {
    pub rel: String,
    pub size: i64,
    pub mtime_ns: i64,
    pub sha256: String,
    pub module: String,
    pub module_canon: String,
    pub is_lean: bool,
    /// Lean graph targets (`[]` for a non-Lean file).
    pub imports: Vec<String>,
    /// Import-shaped targets of a non-Lean file (side record).
    pub side_imports: Vec<String>,
    pub modifiers: std::collections::BTreeMap<String, Vec<String>>,
    pub anomalies: usize,
    pub bytes_read: u64,
}

/// `rel.lower().endswith(".lean")`, as Python classifies certifiable files.
pub fn is_lean_path(rel: &str) -> bool {
    rel.to_lowercase().ends_with(".lean")
}

/// Read, hash and parse one file. `module_prefix` is the scan root's path
/// relative to the module root (`""` when they coincide), so the module
/// is `module_of(module_prefix/rel)` exactly as Python computes
/// `module_of(relpath(join(scan_real, rel), mod_real))`.
pub fn read_facts(
    scan_root: &Path,
    module_prefix: &str,
    rel: &str,
) -> Result<FileFacts, EngineError> {
    let path = scan_root.join(rel);
    let mut file = fs::File::open(&path).map_err(|e| io_err(&path, e))?;
    if let Ok(m) = file.metadata() {
        crate::infrastructure::memory_cap::admit_bytes(&format!("sync: reading {rel}"), m.len(), 2)?;
    }
    let mut data = Vec::new();
    file.read_to_end(&mut data).map_err(|e| io_err(&path, e))?;
    // Stat the handle after the read; a write racing the read leaves an
    // mtime at or after the run start, which the racy rule re-reads.
    let meta = file.metadata().map_err(|e| io_err(&path, e))?;
    let sha256 = format!("{:x}", Sha256::digest(&data));
    let is_lean = is_lean_path(rel);
    let text = String::from_utf8_lossy(&data);
    let facts = parse_import_facts(&text, is_lean);
    let mod_rel = rel_join(module_prefix, rel);
    let module = module_of(&mod_rel);
    let module_canon = canon_module(&module);
    let (imports, side_imports) = if is_lean {
        (facts.targets, Vec::new())
    } else {
        (Vec::new(), facts.targets)
    };
    Ok(FileFacts {
        rel: rel.to_owned(),
        size: i64::try_from(meta.len()).unwrap_or(i64::MAX),
        mtime_ns: mtime_ns(&meta),
        sha256,
        module,
        module_canon,
        is_lean,
        imports,
        side_imports,
        modifiers: facts.modifiers,
        anomalies: facts.anomalies,
        bytes_read: data.len() as u64,
    })
}
