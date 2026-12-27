//! The four receipts this crate writes, where they live, and how each is laid out.
//!
//! AuthorityEffect: None. This maps a receipt name to its checker and file; it adds no check.

use crate::json::Json;
use crate::{development, finite, shadow, spine, Check, CheckError};
use std::path::{Path, PathBuf};

/// The folder, relative to the repository root, that holds the receipts.
pub const RECEIPT_DIR: &str = "dag/derivations/evidence/lean_receipts";

/// One of the four receipts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Receipt {
    /// Phase 2: the finite exact-arithmetic Gleason model.
    Finite,
    /// Phase 3: the continuum shadow.
    Shadow,
    /// Phase 4: the continuum Gleason development.
    Development,
    /// Phase 5: the continuum derivation spine.
    Spine,
}

impl Receipt {
    /// All four, in phase order.
    pub const ALL: [Receipt; 4] = [Receipt::Finite, Receipt::Shadow, Receipt::Development, Receipt::Spine];

    /// Parse a command-line name.
    pub fn parse(name: &str) -> Option<Receipt> {
        Receipt::ALL.into_iter().find(|r| r.name() == name)
    }

    /// The command-line name.
    pub fn name(self) -> &'static str {
        match self {
            Receipt::Finite => "finite",
            Receipt::Shadow => "shadow",
            Receipt::Development => "development",
            Receipt::Spine => "spine",
        }
    }

    /// The receipt's file name in [`RECEIPT_DIR`].
    pub fn file_name(self) -> &'static str {
        match self {
            Receipt::Finite => "gleason_finite_model_receipt.json",
            Receipt::Shadow => "gleason_continuum_shadow_receipt.json",
            Receipt::Development => "gleason_continuum_development_receipt.json",
            Receipt::Spine => "continuum_derivation_spine_receipt.json",
        }
    }

    /// The receipt's default path under `root`.
    pub fn default_path(self, root: &Path) -> PathBuf {
        root.join(RECEIPT_DIR).join(self.file_name())
    }

    /// Whether the receipt file sorts its keys (the finite and shadow receipts do; the other
    /// two keep insertion order).
    pub fn sort_keys(self) -> bool {
        matches!(self, Receipt::Finite | Receipt::Shadow)
    }

    /// Run the checks and return the receipt value.
    pub fn build(self, root: &Path) -> Check<Json> {
        match self {
            Receipt::Finite => finite::verify_all_certificates(root),
            Receipt::Shadow => shadow::verify_all(root),
            Receipt::Development => development::build_receipt(root),
            Receipt::Spine => spine::build_receipt(root),
        }
    }

    /// Run the checks and return the receipt file's exact text.
    pub fn render(self, root: &Path) -> Check<String> {
        Ok(self.build(root)?.dump(self.sort_keys()))
    }

    /// Run the checks and compare with the file at `path`, byte for byte.
    pub fn check_against(self, root: &Path, path: &Path) -> Check<()> {
        let want = std::fs::read_to_string(path).map_err(|e| CheckError(format!("cannot read {}: {e}", path.display())))?;
        let got = self.render(root)?;
        if got == want {
            return Ok(());
        }
        let line = got.lines().zip(want.lines()).position(|(a, b)| a != b).map_or_else(
            || got.lines().count().min(want.lines().count()) + 1,
            |i| i + 1,
        );
        Err(CheckError(format!("{} drifted from {} at line {line}", self.name(), path.display())))
    }
}

/// The nearest ancestor of `start` that holds both `lean4/` and `dag/`.
pub fn find_repo_root(start: &Path) -> Option<PathBuf> {
    start.ancestors().find(|p| p.join("lean4").is_dir() && p.join("dag").is_dir()).map(Path::to_path_buf)
}
