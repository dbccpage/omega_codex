//! Standalone zero-float 256-bit outward-rounded interval and exact cover-tree engine
//! for complex MUB(6).
//!
//! Strictly enforces zero unsafe code and zero floating-point arithmetic.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]

#[path = "cover_tree.rs"]
pub mod cover_tree;
#[path = "dita_torus_global.rs"]
pub mod dita_torus_global;
#[path = "dita_witness.rs"]
pub mod dita_witness;
#[path = "hadamard.rs"]
pub mod hadamard;
#[path = "interval.rs"]
pub mod interval;
#[path = "fourier_quantitative.rs"]
pub mod fourier_quantitative;
#[path = "tao_collar.rs"]
pub mod tao_collar;
#[path = "quartet_cover.rs"]
pub mod quartet_cover;

/// Locate the checked-in Dita certificates from either published package layout.
pub fn artifact_directory(start: &std::path::Path) -> std::path::PathBuf {
    for ancestor in start.ancestors() {
        for relative in ["fm/lean/Math/MUB", "lean4", "lean4/MUB"] {
            let candidate = ancestor.join(relative);
            if candidate.join("dita_torus_lean_slice.json").is_file() {
                return candidate;
            }
        }
    }
    start.join("fm/lean/Math/MUB")
}

#[cfg(test)]
mod source_audit_tests {
    use std::path::PathBuf;

    #[test]
    fn zero_float_and_zero_unix_tokens_in_crate_sources() {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let src_dir = ["src", "rust"]
            .into_iter()
            .map(|name| manifest_dir.join(name))
            .find(|dir| dir.join("n6_cover.rs").is_file())
            .expect("cover source directory");
        let tok_a = concat!("f", "32");
        let tok_b = concat!("f", "64");
        let tok_c = concat!("as f", "32");
        let tok_d = concat!("as f", "64");
        let tok_e = concat!("std::os::", "unix");
        let forbidden = [tok_a, tok_b, tok_c, tok_d, tok_e];
        for name in [
            "n6_cover.rs", "mub_n6_cover.rs", "cover_tree.rs", "dita_torus_global.rs",
            "dita_witness.rs", "fourier_quantitative.rs", "hadamard.rs", "interval.rs",
            "quartet_cover.rs", "tao_collar.rs",
        ] {
            let path = src_dir.join(name);
            let source = std::fs::read_to_string(&path).expect("cover source is readable");
            for token in forbidden {
                assert!(!source.contains(token), "forbidden token {token} in {}", path.display());
            }
        }
    }
}
