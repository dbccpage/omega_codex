//! Bind each cognitive_warfare claim-row citation to one zip entry.
//! The path universe is the pinned zip. Read failures stay errors.
//! AuthorityEffect: None.
use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const ZIP: &str = r"C:\.ana\cognitive_warfare-main.zip";
const ZIP_SHA256: &str = "5224025864950a00b9eb79b4d202d051be9d85bfb3bf748492875fd1a023af7e";
const ZIP_LEN: u64 = 41_215_811;
const PREFIX: &str = "cognitive_warfare-main";
const ARCHIVE: &str = "dag/derivations/publication_records/";
const PREAMBLE_TESTS: &str = "code/rust/tests/finite_decisions.rs";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn backtick_tokens(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(start) = rest.find('`') {
        let after = &rest[start + 1..];
        let Some(end) = after.find('`') else {
            break;
        };
        out.push(after[..end].to_owned());
        rest = &after[end + 1..];
    }
    out
}

fn is_file_token(token: &str) -> bool {
    token.ends_with(".py") || token.ends_with(".rs") || token.ends_with(".md") || token.ends_with(".json")
}

fn is_test_token(token: &str) -> bool {
    token.starts_with("test_") && !token.contains('/') && !token.contains('.')
}

fn resolve_unique(cited: &str, files: &[String]) -> Result<String, String> {
    let suffix = format!("/{cited}");
    let mut hits: Vec<&str> = files
        .iter()
        .filter(|path| path.as_str() == cited || path.ends_with(&suffix))
        .map(String::as_str)
        .collect();
    hits.sort_unstable();
    match hits.as_slice() {
        [one] => Ok((*one).to_owned()),
        [] => Err(format!("missing cited file: {cited}")),
        many => Err(format!("ambiguous cited file: {cited} -> {}", many.join(", "))),
    }
}

/// Issues are sorted. A missing or unreadable file is an issue string, never an empty source.
fn scan_claims(
    claims: &str,
    files: &[String],
    mut read: impl FnMut(&str) -> Result<String, String>,
) -> Vec<String> {
    let preamble_names_tests = claims.contains(PREAMBLE_TESTS);
    let mut issues = Vec::new();
    for row in claims.lines() {
        if !row.starts_with("| ") {
            continue;
        }
        let mut cells = row.split('|');
        let _ = cells.next();
        let id = cells.next().unwrap_or("").trim();
        if id.is_empty() || id == "Stable ID" || id == "ID" || id.chars().all(|c| c == '-' || c == ':') {
            continue;
        }
        let tokens = backtick_tokens(row);
        let mut cited_paths = Vec::new();
        let mut sources = Vec::new();
        for token in &tokens {
            if !is_file_token(token) {
                continue;
            }
            match resolve_unique(token, files) {
                Ok(path) => match read(&path) {
                    Ok(text) => {
                        cited_paths.push(path);
                        sources.push(text);
                    }
                    Err(error) => issues.push(format!("{id}: {error}")),
                },
                Err(error) => issues.push(format!("{id}: {error}")),
            }
        }
        let tests: Vec<&str> = tokens.iter().filter(|token| is_test_token(token)).map(String::as_str).collect();
        if cited_paths.is_empty() && !tests.is_empty() && preamble_names_tests {
            match resolve_unique(PREAMBLE_TESTS, files) {
                Ok(path) => match read(&path) {
                    Ok(text) => {
                        cited_paths.push(path);
                        sources.push(text);
                    }
                    Err(error) => issues.push(format!("{id}: {error}")),
                },
                Err(error) => issues.push(format!("{id}: {error}")),
            }
        }
        for name in tests {
            let fn_needle = format!("fn {name}(");
            let def_needle = format!("def {name}(");
            let found = sources.iter().any(|source| source.contains(&fn_needle) || source.contains(&def_needle));
            if found {
                continue;
            }
            let mut others = Vec::new();
            for path in files {
                if cited_paths.iter().any(|cited| cited == path) {
                    continue;
                }
                let Ok(text) = read(path) else {
                    continue;
                };
                if text.contains(&fn_needle) || text.contains(&def_needle) {
                    others.push(path.clone());
                }
            }
            let cited = if cited_paths.is_empty() {
                "no file in the row".to_owned()
            } else {
                cited_paths.join(", ")
            };
            if others.is_empty() {
                issues.push(format!("{id}: {name} cited {cited}; absent from that file"));
            } else {
                issues.push(format!("{id}: {name} cited {cited}; found in {}", others.join(", ")));
            }
        }
    }
    issues.sort();
    issues.dedup();
    issues
}

fn zip_bytes_match() {
    let bytes = fs::read(ZIP).unwrap_or_else(|error| panic!("missing zip {ZIP}: {error}"));
    assert_eq!(bytes.len() as u64, ZIP_LEN);
    let digest = format!("{:x}", Sha256::digest(&bytes));
    assert_eq!(digest, ZIP_SHA256);
}

fn extract_zip(dest: &Path) {
    let status = Command::new("tar")
        .args(["-xf", ZIP, "-C"])
        .arg(dest)
        .status()
        .unwrap_or_else(|error| panic!("tar failed to start: {error}"));
    assert!(status.success(), "tar extract failed: {status}");
}

fn tracked_entries(root: &Path) -> Vec<String> {
    let mut files = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let entries = fs::read_dir(&dir).unwrap_or_else(|error| panic!("read_dir {}: {error}", dir.display()));
        for entry in entries {
            let entry = entry.expect("dir entry");
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
                continue;
            }
            let rel = path.strip_prefix(root).expect("prefix").to_string_lossy().replace('\\', "/");
            if rel.starts_with(ARCHIVE) {
                continue;
            }
            files.push(rel);
        }
    }
    files.sort();
    files
}

fn red_list_lines(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(|line| line.strip_prefix("- ").map(str::trim).filter(|line| !line.is_empty()))
        .map(str::to_owned)
        .collect()
}

#[test]
fn claim_row_binds_each_name_to_its_cited_tracked_file() {
    zip_bytes_match();
    let tmp = tempfile::tempdir().expect("tempdir");
    extract_zip(tmp.path());
    let root = tmp.path().join(PREFIX);
    let claims_path = root.join("documentation/programme/claims.md");
    let claims = fs::read_to_string(&claims_path)
        .unwrap_or_else(|error| panic!("unreadable {}: {error}", claims_path.display()));
    assert!(claims.contains(PREAMBLE_TESTS), "preamble does not cite {PREAMBLE_TESTS}");
    let files = tracked_entries(&root);
    assert!(!files.iter().any(|path| path.starts_with(ARCHIVE)));
    assert!(
        !files.iter().any(|path| path.ends_with(
            "publication_records/evidence/economics-v2-source-20261101/witnessed_decisions/demo.py"
        ))
    );
    let issues = scan_claims(&claims, &files, |rel| {
        let path = root.join(rel);
        fs::read_to_string(&path).map_err(|error| format!("unreadable {rel}: {error}"))
    });
    let red_path = repo_root().join(
        "omega_engine/crates_rs/tests/omega_woland/fixtures/cogwar/citation_red_list.md",
    );
    let red_text = fs::read_to_string(&red_path).unwrap_or_else(|error| panic!("unreadable red list: {error}"));
    let mut expected = red_list_lines(&red_text);
    expected.sort();
    expected.dedup();
    assert_eq!(issues, expected);
    assert!(issues.iter().any(|line| line.contains("missing cited file: checker.py")));
    assert!(issues.iter().any(|line| line.contains("absent from that file")));

    let binding = fs::read_to_string(
        repo_root().join(
            "omega_engine/crates_rs/tests/omega_woland/fixtures/cogwar/woland_binding.md",
        ),
    )
    .expect("binding page");
    assert!(binding.contains("`omega_woland/src/checker_ports.rs`"));
    assert!(binding.contains("`omega_woland/src/council.rs`"));
    assert!(binding.contains("`omega_woland/src/ledger.rs`"));
    assert!(binding.contains("not a cogwar council"));
    assert!(binding.contains("not an institution ledger"));
    assert!(binding.contains("`NotMeasured`"));
    assert!(binding.contains("D-wo_008-1"));
    assert!(!binding.contains("](omega_engine"));
}

#[test]
fn same_named_test_in_a_different_file_is_rejected() {
    let files = vec!["pkg/a.rs".to_owned(), "pkg/b.rs".to_owned()];
    let claims = "| SAME | `pkg/b.rs` `test_shared` |\n";
    let issues = scan_claims(claims, &files, |path| match path {
        "pkg/a.rs" => Ok("fn test_shared() {}\n".to_owned()),
        "pkg/b.rs" => Ok("fn test_other() {}\n".to_owned()),
        other => Err(format!("unreadable {other}")),
    });
    assert_eq!(issues.len(), 1, "{issues:?}");
    assert!(issues[0].contains("SAME"), "{}", issues[0]);
    assert!(issues[0].contains("pkg/b.rs"), "{}", issues[0]);
    assert!(issues[0].contains("pkg/a.rs"), "{}", issues[0]);
    assert!(issues[0].contains("found in"), "{}", issues[0]);
}

#[test]
fn missing_cited_file_fails_the_read() {
    let files = vec!["pkg/a.rs".to_owned()];
    let missing = scan_claims("| MISS | `pkg/missing.py` |\n", &files, |_| Ok(String::new()));
    assert!(
        missing.iter().any(|line| line.contains("MISS: missing cited file: pkg/missing.py")),
        "{missing:?}"
    );
    assert!(missing.iter().all(|line| !line.is_empty()));

    let unreadable = scan_claims("| BAD | `pkg/a.rs` `test_anything` |\n", &files, |path| {
        Err(format!("unreadable {path}: denied"))
    });
    assert!(
        unreadable.iter().any(|line| line.contains("unreadable pkg/a.rs: denied")),
        "{unreadable:?}"
    );
    assert!(unreadable.iter().all(|line| line != "Ok()"));
}

#[test]
fn ambiguous_relative_path_is_rejected() {
    let files = vec!["x/foo.py".to_owned(), "y/foo.py".to_owned()];
    let issues = scan_claims("| AMB | `foo.py` |\n", &files, |_| Ok(String::new()));
    assert_eq!(issues.len(), 1, "{issues:?}");
    assert!(issues[0].contains("ambiguous cited file: foo.py"), "{}", issues[0]);
    assert!(issues[0].contains("x/foo.py"), "{}", issues[0]);
    assert!(issues[0].contains("y/foo.py"), "{}", issues[0]);
}
