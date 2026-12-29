use codex_check_common::repo_root;
use std::collections::BTreeMap;
use std::fs;

/// The ledgers keep the file names used for the recorded run. Resolve the location
/// at the point of reading so the checks still compare the original SHA-256.
pub fn locations() -> BTreeMap<String, String> {
    fs::read_to_string(repo_root().join("dag/derivation_layout.tsv"))
        .expect("derivation layout")
        .lines()
        .skip(1)
        .map(|row| {
            let mut fields = row.split('\t');
            let previous = fields.next().expect("previous path");
            let current = fields.next().expect("current path");
            (previous.to_owned(), current.to_owned())
        })
        .collect()
}

pub fn current<'a>(locations: &'a BTreeMap<String, String>, recorded: &'a str) -> &'a str {
    locations.get(recorded).map(String::as_str).unwrap_or(recorded)
}
