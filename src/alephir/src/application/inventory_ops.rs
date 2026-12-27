//! Inventory use-case orchestration combining pure `domain::inventory`
//! with `infrastructure::tree_scanner`.
//!
//! AuthorityEffect: None.

use crate::domain::inventory::TreeInventory;
use crate::infrastructure::tree_scanner::scan_git_tree;
use crate::outcome::EngineError;
use std::path::Path;

/// Orchestrate Git tree inventory scanning via `infrastructure::tree_scanner`.
pub fn inventory_tree(
    repo: &Path,
    revision: &str,
    out: &Path,
    prefixes: &[String],
) -> Result<TreeInventory, EngineError> {
    scan_git_tree(repo, revision, out, prefixes)
}

