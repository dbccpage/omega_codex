//! Where the checks read repository files from: a root directory, optionally with some
//! files replaced or hidden in memory. The overrides let a test present an edited Lean
//! source or receipt to the validator without touching the checkout.

use codex_check_common::sha256_hex;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};
use std::time::SystemTime;

#[derive(Clone, Debug)]
pub struct Source {
    root: PathBuf,
    /// Resolved source path to replacement bytes, or `None` for a missing file.
    overrides: HashMap<PathBuf, Option<Vec<u8>>>,
}

type HashCache = Mutex<HashMap<PathBuf, (u64, Option<SystemTime>, String)>>;

fn hash_cache() -> &'static HashCache {
    static CACHE: OnceLock<HashCache> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

impl Source {
    pub fn dir(root: impl AsRef<Path>) -> Source {
        Source { root: root.as_ref().to_path_buf(), overrides: HashMap::new() }
    }
    /// The repository this crate lives in.
    pub fn repo() -> Source {
        Source::dir(codex_check_common::repo_root())
    }
    pub fn with_override(mut self, rel: &str, bytes: impl Into<Vec<u8>>) -> Source {
        self.overrides.insert(self.path(rel), Some(bytes.into()));
        self
    }
    pub fn with_missing(mut self, rel: &str) -> Source {
        self.overrides.insert(self.path(rel), None);
        self
    }
    pub fn root(&self) -> &Path {
        &self.root
    }
    pub fn path(&self, rel: &str) -> PathBuf {
        codex_check_common::recorded_lean_path(&self.root, rel)
    }
    pub fn is_file(&self, rel: &str) -> bool {
        let path = self.path(rel);
        match self.overrides.get(&path) {
            Some(o) => o.is_some(),
            None => path.is_file(),
        }
    }
    pub fn read(&self, rel: &str) -> Result<Vec<u8>, String> {
        let path = self.path(rel);
        match self.overrides.get(&path) {
            Some(Some(b)) => Ok(b.clone()),
            Some(None) => Err(format!("{rel}: no such file")),
            None => std::fs::read(path).map_err(|e| format!("{rel}: {e}")),
        }
    }
    pub fn read_text(&self, rel: &str) -> Result<String, String> {
        String::from_utf8(self.read(rel)?).map_err(|e| format!("{rel}: {e}"))
    }
    /// SHA-256 of the file's bytes. Files on disk are cached by length and modification time.
    pub fn sha256(&self, rel: &str) -> Result<String, String> {
        let path = self.path(rel);
        if self.overrides.contains_key(&path) {
            return Ok(sha256_hex(&self.read(rel)?));
        }
        let meta = std::fs::metadata(&path).map_err(|e| format!("{rel}: {e}"))?;
        let stamp = (meta.len(), meta.modified().ok());
        if let Some((len, modified, sha)) = hash_cache().lock().unwrap().get(&path) {
            if (*len, *modified) == stamp && stamp.1.is_some() {
                return Ok(sha.clone());
            }
        }
        let sha = sha256_hex(&std::fs::read(&path).map_err(|e| format!("{rel}: {e}"))?);
        hash_cache().lock().unwrap().insert(path, (stamp.0, stamp.1, sha.clone()));
        Ok(sha)
    }
}

type ImportCache = Mutex<HashMap<PathBuf, (u64, Option<SystemTime>, Vec<String>)>>;

fn import_cache() -> &'static ImportCache {
    static CACHE: OnceLock<ImportCache> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

impl Source {
    /// Module names imported by a Lean source (empty when it cannot be read). Files on disk
    /// are cached by length and modification time.
    pub fn lean_imports(&self, rel: &str) -> Vec<String> {
        let parse = |s: &Source| crate::textscan::lean_imported_names(&s.read_text(rel).unwrap_or_default());
        let path = self.path(rel);
        if self.overrides.contains_key(&path) {
            return parse(self);
        }
        let Ok(meta) = std::fs::metadata(&path) else { return Vec::new() };
        let stamp = (meta.len(), meta.modified().ok());
        if let Some((len, modified, names)) = import_cache().lock().unwrap().get(&path) {
            if (*len, *modified) == stamp && stamp.1.is_some() {
                return names.clone();
            }
        }
        let names = parse(self);
        import_cache().lock().unwrap().insert(path, (stamp.0, stamp.1, names.clone()));
        names
    }
}
