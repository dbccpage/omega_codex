#![allow(unsafe_code)] // Minimal RAII wrapper over bundled libsqlite3-sys C FFI.

//! Isolated safe RAII wrapper over `libsqlite3-sys` C FFI.
//!
//! AuthorityEffect: None.
//!
//! This is the ONLY module in `aleph-ir` permitted to contain `unsafe` blocks.
//! All callers (`infrastructure::store`, `application::corpus_ops`) interact
//! strictly through safe Rust types (`SqliteDb`, `Stmt<'_>`, `TxGuard<'_>`).
//!
//! Safety invariants:
//! - Connection ownership: `SqliteDb` owns a single non-null `*mut ffi::sqlite3`
//!   closed exactly once in `Drop`. Containing a raw pointer makes it `!Send` and `!Sync`.
//! - Statement lifetime: `Stmt<'a>` borrows `&'a SqliteDb`, guaranteeing
//!   `sqlite3_finalize` runs before `sqlite3_close` even on early `?` returns or unwind.
//! - Bound string lifetime: `bind_text` checks `i32::try_from(val.len())` and passes
//!   `SQLITE_TRANSIENT` (`-1`) so SQLite copies bytes immediately before returning.
//! - Null/UTF-8 handling: column getters check `sqlite3_column_type` / null pointers
//!   and decode text with `from_utf8_lossy`.
//! - Transaction cleanup: `TxGuard<'a>` rolls back active transactions on `Drop`
//!   unless `commit()` succeeded.

use crate::outcome::EngineError;
use libsqlite3_sys as ffi;
use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int};
use std::path::Path;
use std::ptr;

pub(crate) struct SqliteDb {
    raw: *mut ffi::sqlite3,
}

impl Drop for SqliteDb {
    fn drop(&mut self) {
        if !self.raw.is_null() {
            // SAFETY: `self.raw` is uniquely owned by `self` and non-null, and
            // all `Stmt<'a>` / `TxGuard<'a>` borrows have ended before `Drop`.
            unsafe {
                ffi::sqlite3_close(self.raw);
            }
            self.raw = ptr::null_mut();
        }
    }
}

/// `SQLITE_NOMEM` (also as an extended code) means SQLite hit the memory
/// cap's hard heap limit: report it as the cap refusal, not a store fault.
fn nomem_or(rc: c_int, code: &'static str) -> &'static str {
    if rc & 0xff == ffi::SQLITE_NOMEM {
        crate::infrastructure::memory_cap::REFUSAL_CODE
    } else {
        code
    }
}

impl SqliteDb {
    /// Open (creating if needed) for writing: WAL, `synchronous=NORMAL`
    /// (durable at checkpoint in WAL mode; a crash can lose only the last
    /// committed transactions, never corrupt the file), foreign keys on.
    pub(crate) fn open(path: &Path) -> Result<Self, EngineError> {
        let db = Self::open_with_flags(path, ffi::SQLITE_OPEN_READWRITE | ffi::SQLITE_OPEN_CREATE)?;
        // busy_timeout first: switching to WAL needs a lock, and a second
        // process opening the same file must wait for it, not fail with
        // SQLITE_BUSY (ALEPHIR_REFACTOR_005).
        db.exec("PRAGMA busy_timeout=5000;")?;
        // The journal-mode switch can return SQLITE_BUSY without calling
        // the busy handler when two processes open a fresh file at once;
        // retry it for the same 5 s budget.
        let mut attempts = 0u32;
        loop {
            match db.exec("PRAGMA journal_mode=WAL;") {
                Ok(()) => break,
                Err(e) if attempts < 500 && e.detail.contains("database is locked") => {
                    attempts += 1;
                    std::thread::sleep(std::time::Duration::from_millis(10));
                }
                Err(e) => return Err(e),
            }
        }
        db.exec("PRAGMA synchronous=NORMAL;")?;
        db.exec("PRAGMA foreign_keys=ON;")?;
        Ok(db)
    }

    /// Open an existing database read-only (`SQLITE_OPEN_READONLY`): never
    /// creates a file, never changes the journal mode, and any write
    /// statement fails with `SQLITE_READONLY`.
    pub(crate) fn open_readonly(path: &Path) -> Result<Self, EngineError> {
        let db = Self::open_with_flags(path, ffi::SQLITE_OPEN_READONLY)?;
        db.exec("PRAGMA busy_timeout=5000;")?;
        Ok(db)
    }

    fn open_with_flags(path: &Path, flags: c_int) -> Result<Self, EngineError> {
        let c_path = CString::new(path.to_string_lossy().as_bytes())
            .map_err(|_| EngineError::new("invalid-db-path", "path contains NUL byte"))?;
        let mut raw: *mut ffi::sqlite3 = ptr::null_mut();
        // SAFETY: `c_path` is a valid NUL-terminated CString, `raw` is a valid
        // out-pointer, and a null VFS name selects the default VFS.
        let rc = unsafe { ffi::sqlite3_open_v2(c_path.as_ptr(), &mut raw, flags, ptr::null()) };
        if rc != ffi::SQLITE_OK {
            let msg = if raw.is_null() {
                format!("sqlite3_open_v2 rc={rc}")
            } else {
                // SAFETY: `raw` is non-null from `sqlite3_open_v2`; `sqlite3_errmsg` returns
                // a valid NUL-terminated C string owned by `raw` until `sqlite3_close(raw)`.
                let err = unsafe {
                    CStr::from_ptr(ffi::sqlite3_errmsg(raw))
                        .to_string_lossy()
                        .into_owned()
                };
                // SAFETY: `raw` is non-null and no statements exist on it; close to avoid leaking.
                unsafe {
                    ffi::sqlite3_close(raw);
                }
                err
            };
            return Err(EngineError::new("sqlite-open-error", msg));
        }
        if raw.is_null() {
            return Err(EngineError::new(
                "sqlite-open-error",
                "sqlite3_open_v2 returned OK with null connection handle",
            ));
        }
        let db = Self { raw };
        // Memory cap (infrastructure::memory_cap): process-wide hard heap
        // limit, a bounded page cache, sorts spilled to temp files.
        if let Some(pragmas) = crate::infrastructure::memory_cap::sqlite_pragmas() {
            db.exec(&pragmas)?;
        }
        Ok(db)
    }

    pub(crate) fn errmsg(&self) -> String {
        // SAFETY: `self.raw` is valid and non-null for the lifetime of `&self`.
        // `sqlite3_errmsg` returns a valid NUL-terminated UTF-8 string.
        unsafe {
            CStr::from_ptr(ffi::sqlite3_errmsg(self.raw))
                .to_string_lossy()
                .into_owned()
        }
    }

    pub(crate) fn exec(&self, sql: &str) -> Result<(), EngineError> {
        let c_sql = CString::new(sql)
            .map_err(|_| EngineError::new("sqlite-error", "SQL contains NUL byte"))?;
        let mut err_ptr: *mut c_char = ptr::null_mut();
        // SAFETY: `self.raw` is a valid connection, `c_sql` is NUL-terminated,
        // and `err_ptr` is a valid out-pointer freed below if non-null.
        let rc = unsafe {
            ffi::sqlite3_exec(
                self.raw,
                c_sql.as_ptr(),
                None,
                ptr::null_mut(),
                &mut err_ptr,
            )
        };
        if rc != ffi::SQLITE_OK {
            let msg = if !err_ptr.is_null() {
                // SAFETY: SQLite guarantees `err_ptr` is a NUL-terminated string
                // allocated with `sqlite3_malloc`, to be freed with `sqlite3_free`.
                let s = unsafe { CStr::from_ptr(err_ptr).to_string_lossy().into_owned() };
                // SAFETY: `err_ptr` came from `sqlite3_exec` and is freed once.
                unsafe { ffi::sqlite3_free(err_ptr as *mut _) };
                s
            } else {
                self.errmsg()
            };
            let head: String = sql.trim().chars().take(48).collect();
            return Err(EngineError::new(
                nomem_or(rc, "sqlite-exec-error"),
                format!("{msg} (in: {head})"),
            ));
        }
        Ok(())
    }

    pub(crate) fn prepare(&self, sql: &str) -> Result<Stmt<'_>, EngineError> {
        let c_sql = CString::new(sql)
            .map_err(|_| EngineError::new("sqlite-error", "SQL contains NUL byte"))?;
        let mut stmt: *mut ffi::sqlite3_stmt = ptr::null_mut();
        // SAFETY: `self.raw` is valid, `c_sql` is NUL-terminated (`-1` reads up to NUL),
        // and `stmt` is an out-pointer owned by the returned `Stmt<'_>`.
        let rc = unsafe {
            ffi::sqlite3_prepare_v2(self.raw, c_sql.as_ptr(), -1, &mut stmt, ptr::null_mut())
        };
        if rc != ffi::SQLITE_OK || stmt.is_null() {
            return Err(EngineError::new("sqlite-prepare-error", self.errmsg()));
        }
        Ok(Stmt {
            raw: stmt,
            db: self,
        })
    }

    pub(crate) fn begin_read(&self) -> Result<TxGuard<'_>, EngineError> {
        self.exec("BEGIN;")?;
        Ok(TxGuard {
            db: self,
            active: true,
        })
    }

    pub(crate) fn begin_immediate(&self) -> Result<TxGuard<'_>, EngineError> {
        self.exec("BEGIN IMMEDIATE;")?;
        Ok(TxGuard {
            db: self,
            active: true,
        })
    }

    pub(crate) fn changes(&self) -> i32 {
        // SAFETY: `self.raw` is valid and non-null for `&self`.
        unsafe { ffi::sqlite3_changes(self.raw) }
    }

    pub(crate) fn last_insert_rowid(&self) -> i64 {
        // SAFETY: `self.raw` is valid and non-null for `&self`.
        unsafe { ffi::sqlite3_last_insert_rowid(self.raw) }
    }
}

pub(crate) struct TxGuard<'a> {
    db: &'a SqliteDb,
    active: bool,
}

impl<'a> TxGuard<'a> {
    pub(crate) fn commit(mut self) -> Result<(), EngineError> {
        self.db.exec("COMMIT;")?;
        self.active = false;
        Ok(())
    }
}

impl<'a> Drop for TxGuard<'a> {
    fn drop(&mut self) {
        if self.active {
            let _ = self.db.exec("ROLLBACK;");
            self.active = false;
        }
    }
}

pub(crate) struct Stmt<'a> {
    raw: *mut ffi::sqlite3_stmt,
    db: &'a SqliteDb,
}

impl<'a> Drop for Stmt<'a> {
    fn drop(&mut self) {
        if !self.raw.is_null() {
            // SAFETY: `self.raw` is uniquely owned by `self` and `self.db` is still
            // alive via lifetime `'a`.
            unsafe {
                ffi::sqlite3_finalize(self.raw);
            }
            self.raw = ptr::null_mut();
        }
    }
}

impl<'a> Stmt<'a> {
    pub(crate) fn reset(&mut self) -> Result<(), EngineError> {
        // SAFETY: `self.raw` is valid and non-null for `&mut self`.
        let rc = unsafe { ffi::sqlite3_reset(self.raw) };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-reset-error", self.db.errmsg()));
        }
        // SAFETY: `self.raw` is valid and non-null for `&mut self`.
        let rc = unsafe { ffi::sqlite3_clear_bindings(self.raw) };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-clear-error", self.db.errmsg()));
        }
        Ok(())
    }

    pub(crate) fn bind_text(&mut self, idx: i32, val: &str) -> Result<(), EngineError> {
        let len = i32::try_from(val.len())
            .map_err(|_| EngineError::new("sqlite-bind-error", "text length exceeds i32::MAX"))?;
        // SAFETY: `-1isize` is SQLite's documented `SQLITE_TRANSIENT` sentinel,
        // instructing SQLite to copy `val` immediately during `sqlite3_bind_text`.
        let transient = unsafe { std::mem::transmute::<isize, ffi::sqlite3_destructor_type>(-1) };
        // SAFETY: `self.raw` is valid, `val.as_ptr()` is valid for `len` bytes,
        // and `SQLITE_TRANSIENT` copies the slice before this call returns.
        let rc = unsafe {
            ffi::sqlite3_bind_text(
                self.raw,
                idx as c_int,
                val.as_ptr() as *const c_char,
                len,
                transient,
            )
        };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-bind-error", self.db.errmsg()));
        }
        Ok(())
    }

    pub(crate) fn bind_opt_text(&mut self, idx: i32, val: Option<&str>) -> Result<(), EngineError> {
        match val {
            Some(s) => self.bind_text(idx, s),
            None => self.bind_null(idx),
        }
    }

    pub(crate) fn bind_i64(&mut self, idx: i32, val: i64) -> Result<(), EngineError> {
        // SAFETY: `self.raw` is valid and non-null for `&mut self`.
        let rc = unsafe { ffi::sqlite3_bind_int64(self.raw, idx as c_int, val) };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-bind-error", self.db.errmsg()));
        }
        Ok(())
    }

    pub(crate) fn bind_opt_i64(&mut self, idx: i32, val: Option<i64>) -> Result<(), EngineError> {
        match val {
            Some(v) => self.bind_i64(idx, v),
            None => self.bind_null(idx),
        }
    }

    pub(crate) fn bind_null(&mut self, idx: i32) -> Result<(), EngineError> {
        // SAFETY: `self.raw` is valid and non-null for `&mut self`.
        let rc = unsafe { ffi::sqlite3_bind_null(self.raw, idx as c_int) };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-bind-error", self.db.errmsg()));
        }
        Ok(())
    }

    pub(crate) fn step(&mut self) -> Result<bool, EngineError> {
        // SAFETY: `self.raw` is valid and non-null for `&mut self`.
        let rc = unsafe { ffi::sqlite3_step(self.raw) };
        if rc == ffi::SQLITE_ROW {
            Ok(true)
        } else if rc == ffi::SQLITE_DONE {
            Ok(false)
        } else {
            Err(EngineError::new(nomem_or(rc, "sqlite-step-error"), self.db.errmsg()))
        }
    }

    pub(crate) fn col_i64(&self, col: i32) -> i64 {
        // SAFETY: `self.raw` is valid and positioned on a current row from `step() == Ok(true)`.
        unsafe { ffi::sqlite3_column_int64(self.raw, col as c_int) }
    }

    pub(crate) fn col_opt_i64(&self, col: i32) -> Option<i64> {
        // SAFETY: `self.raw` is valid and positioned on a current row.
        if unsafe { ffi::sqlite3_column_type(self.raw, col as c_int) } == ffi::SQLITE_NULL {
            None
        } else {
            Some(self.col_i64(col))
        }
    }

    pub(crate) fn col_text(&self, col: i32) -> String {
        // SAFETY: `self.raw` is valid and positioned on a current row; `sqlite3_column_text`
        // returns either NULL or a pointer valid until the next `step`/`reset`/`finalize`.
        let ptr = unsafe { ffi::sqlite3_column_text(self.raw, col as c_int) };
        if ptr.is_null() {
            return String::new();
        }
        // SAFETY: `sqlite3_column_bytes` returns the UTF-8 byte length of the same column.
        let raw_len = unsafe { ffi::sqlite3_column_bytes(self.raw, col as c_int) };
        let Ok(len) = usize::try_from(raw_len) else {
            return String::new();
        };
        if len == 0 {
            return String::new();
        }
        // SAFETY: `ptr` is non-null and valid for `len` bytes per SQLite's column lifetime contract.
        let slice = unsafe { std::slice::from_raw_parts(ptr, len) };
        String::from_utf8_lossy(slice).into_owned()
    }

    pub(crate) fn col_opt_text(&self, col: i32) -> Option<String> {
        // SAFETY: `self.raw` is valid and positioned on a current row.
        if unsafe { ffi::sqlite3_column_type(self.raw, col as c_int) } == ffi::SQLITE_NULL {
            None
        } else {
            Some(self.col_text(col))
        }
    }
}
