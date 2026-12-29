//! Hash and return the exact canonical bytes used by a current F2 replay.
use codex_check_common::sha256_hex;
use serde_json::Value;
use std::path::{Component, Path};

fn read_bound_bytes(root: &Path, entry: &Value) -> Result<Vec<u8>, String> {
    let relative = entry["path"]
        .as_str()
        .ok_or("replay input path is missing")?;
    let expected = entry["sha256"]
        .as_str()
        .ok_or("replay input digest is missing")?;
    let path = Path::new(relative);
    if path.is_absolute()
        || relative.contains(['\\', ':'])
        || !path
            .components()
            .all(|part| matches!(part, Component::Normal(_)))
        || relative
            .split('/')
            .any(|part| part.is_empty() || part == "." || part == "..")
    {
        return Err(format!("unsafe replay input path: {relative}"));
    }
    let bytes = std::fs::read(root.join(path)).map_err(|error| format!("{relative}: {error}"))?;
    if sha256_hex(&bytes) != expected {
        return Err(format!("{relative}: digest mismatch"));
    }
    Ok(bytes)
}

pub fn check_bytes(root: &Path, entry: &Value) {
    read_bound_bytes(root, entry).unwrap_or_else(|error| panic!("{error}"));
}

/// Return the buffer whose raw bytes were checked; never resolve a historical alias.
pub fn read_verified_input(root: &Path, manifest: &str, canonical: &str) -> Result<String, String> {
    let raw = std::fs::read(root.join(manifest)).map_err(|error| format!("{manifest}: {error}"))?;
    let manifest: Value = serde_json::from_slice(&raw).map_err(|error| error.to_string())?;
    let inputs = manifest["inputs"]
        .as_array()
        .ok_or("replay inputs are missing")?;
    let mut matches = inputs
        .iter()
        .filter(|entry| entry["path"].as_str() == Some(canonical));
    let entry = matches
        .next()
        .ok_or_else(|| format!("{canonical}: not bound by the replay manifest"))?;
    if matches.next().is_some() {
        return Err(format!("{canonical}: duplicate manifest binding"));
    }
    String::from_utf8(read_bound_bytes(root, entry)?)
        .map_err(|error| format!("{canonical}: {error}"))
}

#[cfg(test)]
pub fn assert_oracle_selection(
    read: fn(&Path) -> Result<String, String>,
    manifest: &str,
    canonical: &str,
    historical: &str,
) {
    let scratch = checks_g09::lean_mutation::TempDir::new("f2-oracle-selection");
    let root = &scratch.0;
    let bytes = b"-- canonical oracle bytes, including CRLF\r\n#check Nat\n";
    let current = root.join(canonical);
    std::fs::create_dir_all(current.parent().unwrap()).unwrap();
    std::fs::write(&current, bytes).unwrap();
    let manifest_path = root.join(manifest);
    std::fs::create_dir_all(manifest_path.parent().unwrap()).unwrap();
    std::fs::write(
        &manifest_path,
        serde_json::to_vec(&serde_json::json!({
            "inputs": [{"path": canonical, "sha256": sha256_hex(bytes)}]
        }))
        .unwrap(),
    )
    .unwrap();

    // Canonical file only: the returned execution buffer is byte-identical.
    assert_eq!(read(root).unwrap().as_bytes(), bytes);
    let shadow = root.join(historical);
    std::fs::create_dir_all(shadow.parent().unwrap()).unwrap();
    std::fs::write(&shadow, b"-- unbound historical shadow\n").unwrap();
    // A different historical copy cannot replace the checked buffer.
    assert_eq!(read(root).unwrap().as_bytes(), bytes);
    // A historical copy cannot substitute for a missing canonical source.
    std::fs::remove_file(&current).unwrap();
    let missing = read(root).unwrap_err();
    assert!(
        missing.contains(canonical) && !missing.contains("digest mismatch"),
        "{missing}"
    );
    // Changed canonical bytes are rejected even while the shadow remains present.
    std::fs::write(&current, b"-- changed canonical bytes\n").unwrap();
    let changed = read(root).unwrap_err();
    assert!(
        changed.contains(canonical) && changed.contains("digest mismatch"),
        "{changed}"
    );
}
