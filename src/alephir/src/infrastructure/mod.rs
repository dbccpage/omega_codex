//! Infrastructure adapters for AlephIR (JSONL streaming, SQLite FFI/store, Git scanner).
//!
//! AuthorityEffect: None.

pub mod account_io;
pub mod clock;
pub mod export_runner;
pub mod jsonl;
pub mod memory_cap;
pub mod owner_lock;
pub mod replay_runner;
pub mod source_scan;
pub mod sqlite_ffi;
pub mod store;
pub mod sync_store;
pub mod tree_scanner;
