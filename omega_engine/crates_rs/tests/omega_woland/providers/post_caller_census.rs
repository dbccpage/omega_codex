//! ar_008 STORY-003: pin which `src` files construct the one real provider client and
//! which name `reqwest::`, so a new path to a provider or a second HTTP stack is seen at
//! review. The census lists constructors; it does not prove each call is PFP. The check
//! inside `VerifiedHttpClient::post_with_status` does that at the socket.
//! Source scan only: std, no git, no network. AuthorityEffect: None.
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

fn walk(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    let entries = fs::read_dir(dir).unwrap_or_else(|e| panic!("cannot read {}: {e}", dir.display()));
    for entry in entries {
        let path = entry
            .unwrap_or_else(|e| panic!("cannot read an entry of {}: {e}", dir.display()))
            .path();
        if path.is_dir() {
            walk(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
}

/// Count lines containing `needle` per `.rs` file under `<root>/*/src/`, keyed by the
/// path relative to `root` with `/` separators. Files with no hit are left out.
fn census(root: &Path, needle: &str) -> BTreeMap<String, usize> {
    let mut files = Vec::new();
    let crates = fs::read_dir(root).unwrap_or_else(|e| panic!("cannot read {}: {e}", root.display()));
    for entry in crates {
        let src = entry
            .unwrap_or_else(|e| panic!("cannot read an entry of {}: {e}", root.display()))
            .path()
            .join("src");
        if src.is_dir() {
            walk(&src, &mut files);
        }
    }
    let mut counts = BTreeMap::new();
    for file in files {
        let text = fs::read_to_string(&file).unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()));
        let hits = text.lines().filter(|line| line.contains(needle)).count();
        if hits > 0 {
            let rel = file.strip_prefix(root).unwrap().components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            counts.insert(rel, hits);
        }
    }
    counts
}

fn pinned(rows: &[(&str, usize)]) -> BTreeMap<String, usize> {
    rows.iter().map(|(path, n)| (path.to_string(), *n)).collect()
}

#[test]
fn provider_post_caller_census() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    assert_eq!(
        census(root, "VerifiedHttpClient::new("),
        pinned(&[
            ("alpha_engine/src/proposer.rs", 1),
            ("omega_symbol_game/src/anthropic_host.rs", 1),
            ("omega_symbol_game/src/server.rs", 2),
            ("omega_symbol_game/src/woland_host.rs", 1),
            ("omega_woland/src/providers/transport.rs", 1),
            ("omega_woland_bench/src/model_port.rs", 1),
        ])
    );
    assert_eq!(
        census(root, "reqwest::"),
        pinned(&[("omega_woland/src/providers/transport.rs", 4)])
    );
}

#[test]
fn provider_post_caller_census_sees_a_new_file() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("x/src/deep")).unwrap();
    fs::write(dir.path().join("x/src/a.rs"), "let c = VerifiedHttpClient::new(t);\n").unwrap();
    fs::write(
        dir.path().join("x/src/deep/b.rs"),
        "let a = VerifiedHttpClient::new(t);\nlet b = VerifiedHttpClient::new(u);\n",
    )
    .unwrap();
    fs::write(dir.path().join("x/src/c.txt"), "VerifiedHttpClient::new(t)\n").unwrap();
    assert_eq!(
        census(dir.path(), "VerifiedHttpClient::new("),
        pinned(&[("x/src/a.rs", 1), ("x/src/deep/b.rs", 2)])
    );
}
