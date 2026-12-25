//! RN-020 enforcement for the runtime prompt templates: every
//! template file in `templates/` must have a complete six-field
//! audit section in `templates/TEMPLATE_AUDIT.md`, and the audit
//! must not name templates that do not exist.

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;

const FIELDS: [&str; 6] = [
    "operation:",
    "input:",
    "output:",
    "preserved_distinctions:",
    "erased_distinctions:",
    "verification_demand:",
];

fn templates_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("templates")
}

#[test]
fn every_runtime_template_has_a_complete_rn020_audit_section() {
    let dir = templates_dir();
    let mut template_files: BTreeSet<String> = BTreeSet::new();
    for entry in fs::read_dir(&dir).expect("read templates dir") {
        let entry = entry.expect("dir entry");
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.ends_with(".md") && name != "TEMPLATE_AUDIT.md" {
            template_files.insert(name);
        }
    }
    assert!(
        template_files.len() >= 5,
        "expected the five seat templates, found {template_files:?}"
    );

    let audit = fs::read_to_string(dir.join("TEMPLATE_AUDIT.md")).expect("read TEMPLATE_AUDIT.md");
    // Split into sections by `## <file>` headings.
    let mut sections: Vec<(String, String)> = Vec::new();
    let mut current: Option<(String, String)> = None;
    for line in audit.lines() {
        if let Some(heading) = line.strip_prefix("## ") {
            if let Some(done) = current.take() {
                sections.push(done);
            }
            current = Some((heading.trim().to_string(), String::new()));
        } else if let Some((_, body)) = &mut current {
            body.push_str(line);
            body.push('\n');
        }
    }
    if let Some(done) = current.take() {
        sections.push(done);
    }

    let audited: BTreeSet<String> = sections.iter().map(|(name, _)| name.clone()).collect();
    assert_eq!(
        audited, template_files,
        "audit sections and template files must correspond exactly"
    );
    for (name, body) in &sections {
        for field in FIELDS {
            let value = body
                .lines()
                .find(|l| l.trim_start_matches("- ").starts_with(field))
                .unwrap_or_else(|| panic!("{name}: audit section lacks `{field}`"));
            let value = value
                .trim_start_matches("- ")
                .strip_prefix(field)
                .unwrap_or("")
                .trim();
            assert!(!value.is_empty(), "{name}: audit field `{field}` is empty");
        }
    }
}
