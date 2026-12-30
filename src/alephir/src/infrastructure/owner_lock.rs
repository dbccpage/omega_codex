//! Process-level ownership of a sync database or an export output
//! directory (ALEPHIR_REFACTOR_005 F05).
//!
//! AuthorityEffect: None.
//!
//! An owner holds an OS advisory lock (`File::try_lock`, `flock` on
//! Unix, `LockFileEx` on Windows) on a lock file for the whole operation.
//! The OS drops the lock when the owning process exits, killed or not, so
//! a crash needs no cleanup: the next invocation takes the lock. A second
//! invocation does not wait; it gets `None` and refuses with a typed busy
//! outcome. SQLite's own locking still guards each statement; this lock
//! guards the operation (fact batches, closure publication, shard
//! publication, temp-file cleanup) as one unit.

use crate::outcome::EngineError;
use std::fs::{File, OpenOptions, TryLockError};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

pub struct OwnerLock {
    file: File,
    path: PathBuf,
}

impl OwnerLock {
    /// Take the lock at `path` or report who holds it. `Ok(Err(holder))`
    /// means another live process owns it; `holder` is what that process
    /// wrote (pid and purpose), for the refusal message only.
    pub fn try_acquire(path: &Path, purpose: &str) -> Result<Result<Self, String>, EngineError> {
        let io =
            |e: std::io::Error| EngineError::new("io-error", format!("{}: {e}", path.display()));
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent).map_err(io)?;
            }
        }
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(path)
            .map_err(io)?;
        match file.try_lock() {
            Ok(()) => {}
            Err(TryLockError::WouldBlock) => {
                let mut holder = String::new();
                let _ = file.read_to_string(&mut holder);
                return Ok(Err(holder.trim().to_owned()));
            }
            Err(TryLockError::Error(e)) => return Err(io(e)),
        }
        file.set_len(0).map_err(io)?;
        file.seek(SeekFrom::Start(0)).map_err(io)?;
        let _ = writeln!(file, "pid={} purpose={purpose}", std::process::id());
        let _ = file.flush();
        Ok(Ok(Self {
            file,
            path: path.to_path_buf(),
        }))
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for OwnerLock {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

/// The database path every operation uses: symlinks and `..` resolved, so
/// a second name for the same database derives the same lock (review of
/// 2abc14bf, P2). A database not yet created resolves through its parent.
pub fn resolve_db_path(db: &Path) -> Result<PathBuf, EngineError> {
    let io = |e: std::io::Error| EngineError::new("io-error", format!("{}: {e}", db.display()));
    if db.exists() {
        return std::fs::canonicalize(db).map_err(io);
    }
    let name = db
        .file_name()
        .ok_or_else(|| EngineError::new("usage", format!("{} names no file", db.display())))?;
    let parent = match db.parent() {
        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
        _ => PathBuf::from("."),
    };
    std::fs::create_dir_all(&parent).map_err(io)?;
    Ok(std::fs::canonicalize(&parent).map_err(io)?.join(name))
}

/// `<db>.owner.lock`: one owner per sync database, shared by `sync` and
/// `export-pool` (both write the database).
pub fn db_lock_path(db: &Path) -> PathBuf {
    let mut s = db.as_os_str().to_owned();
    s.push(".owner.lock");
    PathBuf::from(s)
}

/// `<out>/.export-pool.lock`: one owner per export output directory.
pub fn out_lock_path(out_dir: &Path) -> PathBuf {
    out_dir.join(".export-pool.lock")
}
