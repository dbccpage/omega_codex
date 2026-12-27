//! Subprocess Git tree scanner (`git rev-parse` + `git ls-tree -rz`).
//!
//! AuthorityEffect: None.

use crate::domain::inventory::{parse_git_tree_records, TreeInventory};
use crate::outcome::EngineError;
use std::path::Path;
use std::process::Command;

/// Record tracked Lean paths and exact Git blob identities without
/// checking out blobs. Port of converge.py `inventory_tree`.
///
/// Divergence from Python, named: paths are decoded as UTF-8 and a
/// non-UTF-8 path is an error, where Python uses surrogateescape and
/// would write lone-surrogate escapes. Manifest bytes for UTF-8
/// paths are identical.
pub fn scan_git_tree(
    repo: &Path,
    revision: &str,
    out: &Path,
    prefixes: &[String],
) -> Result<TreeInventory, EngineError> {
    let rev_arg = format!("{revision}^{{commit}}");
    let rev_out = Command::new("git")
        .args(["rev-parse", "--verify", &rev_arg])
        .current_dir(repo)
        .output()
        .map_err(|e| EngineError::new("git-rev-parse-failed", format!("git rev-parse: {e}")))?;
    if !rev_out.status.success() {
        return Err(EngineError::new(
            "git-rev-parse-failed",
            format!(
                "git rev-parse --verify {rev_arg} failed: {}",
                String::from_utf8_lossy(&rev_out.stderr).trim()
            ),
        ));
    }
    let oid = String::from_utf8_lossy(&rev_out.stdout).trim().to_owned();

    let mut cmd = Command::new("git");
    cmd.args(["ls-tree", "-rz", &oid, "--"])
        .args(prefixes)
        .current_dir(repo);
    let ls_out = cmd
        .output()
        .map_err(|e| EngineError::new("git-ls-tree-failed", format!("git ls-tree: {e}")))?;
    if !ls_out.status.success() {
        return Err(EngineError::new(
            "git-ls-tree-failed",
            format!(
                "git ls-tree failed: {}",
                String::from_utf8_lossy(&ls_out.stderr).trim()
            ),
        ));
    }

    let (manifest, summary) = parse_git_tree_records(&oid, &ls_out.stdout)?;
    if let Some(parent) = out.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)
                .map_err(|e| EngineError::new("io-error", format!("{}: {e}", parent.display())))?;
        }
    }
    std::fs::write(out, manifest)
        .map_err(|e| EngineError::new("io-error", format!("{}: {e}", out.display())))?;
    Ok(summary)
}

