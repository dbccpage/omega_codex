//! LBL-01 acceptance. The compile-fail half (a bare T cannot become a
//! Labeled<T>) is in the `labeled` module's doc tests.

use omega_types::labeled::{
    Capacity, CapabilityId, EnumerationAdmission, Integrity, Label, Labeled, ModelTextParser,
    ReceiptId, SeatId, SourceId,
};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

fn receipt() -> ReceiptId {
    ReceiptId::new(format!("sha256:{}", "1f".repeat(32))).unwrap()
}

fn seat(name: &str) -> SourceId {
    SourceId::FreeModel(SeatId::new(name).unwrap())
}

fn model<T: omega_types::labeled::CapacityValue>(value: T, capacity: Capacity) -> Labeled<T> {
    Labeled::mint_untrusted(value, seat("begemot"), capacity, ModelTextParser).unwrap()
}

#[test]
fn join_of_trusted_and_untrusted_is_untrusted_with_the_union_of_sources() {
    let host = Labeled::host_computed(2_i64, receipt(), Capacity::BoundedInteger).unwrap();
    let guess = model(3_i64, Capacity::BoundedInteger);
    let sum = host.join(guess, Capacity::BoundedInteger, |a, b| a + b).unwrap();
    assert_eq!(*sum.value(), 5);
    assert_eq!(sum.integrity(), Integrity::Untrusted);
    assert_eq!(
        sum.sources(),
        &BTreeSet::from([SourceId::HostComputed(receipt()), seat("begemot")])
    );
    let user = Labeled::user_prompt("go".to_owned(), Capacity::FreeText).unwrap();
    let both = user.join(Labeled::host_computed(true, receipt(), Capacity::Bool).unwrap(), Capacity::FreeText, |a, b| format!("{a}{b}")).unwrap();
    assert_eq!(both.integrity(), Integrity::Trusted);
}

#[test]
fn a_model_sourced_value_equal_to_a_host_value_stays_untrusted() {
    let host = Labeled::host_computed("APPLY".to_owned(), receipt(), Capacity::ClosedEnum).unwrap();
    let guess = model("APPLY".to_owned(), Capacity::ClosedEnum);
    assert_eq!(host.value(), guess.value());
    assert_eq!(guess.integrity(), Integrity::Untrusted);
    assert_ne!(host, guess, "equal values with different labels are different labeled values");
    let joined = guess.join(host, Capacity::ClosedEnum, |a, _| a).unwrap();
    assert_eq!(joined.integrity(), Integrity::Untrusted);
}

#[test]
fn mint_untrusted_cannot_launder_a_trusted_source() {
    let refused = Labeled::mint_untrusted(1_i64, SourceId::UserPrompt, Capacity::BoundedInteger, ModelTextParser);
    assert_eq!(refused.err().map(|r| r.code), Some("LABEL_TRUSTED_SOURCE_REFUSED"));
    let refused = Labeled::mint_untrusted(1_i64, SourceId::HostComputed(receipt()), Capacity::BoundedInteger, ModelTextParser);
    assert_eq!(refused.err().map(|r| r.code), Some("LABEL_TRUSTED_SOURCE_REFUSED"));
    let mismatch = Labeled::mint_untrusted(true, seat("x"), Capacity::BoundedInteger, ModelTextParser);
    assert_eq!(mismatch.err().map(|r| r.code), Some("LABEL_CAPACITY_MISMATCH"));
}

#[test]
fn free_text_cannot_be_endorsed_and_a_closed_enum_only_after_admission() {
    let members = BTreeSet::from(["APPLY".to_owned(), "SKIP".to_owned()]);
    let admission = EnumerationAdmission::new("decision", Capacity::ClosedEnum, members.clone()).unwrap();
    let text = model("APPLY".to_owned(), Capacity::FreeText);
    assert_eq!(text.endorse_for_routing(&admission).err().map(|r| r.code), Some("LABEL_FREE_TEXT_NOT_ENDORSABLE"));
    assert_eq!(
        EnumerationAdmission::new("decision", Capacity::FreeText, members).err().map(|r| r.code),
        Some("LABEL_FREE_TEXT_NOT_ENDORSABLE")
    );
    let choice = model("APPLY".to_owned(), Capacity::ClosedEnum);
    let endorsement = choice.endorse_for_routing(&admission).unwrap();
    assert_eq!(endorsement.key, "APPLY");
    assert_eq!(endorsement.integrity, Integrity::Untrusted, "endorsement does not raise integrity");
    let stray = model("DELETE".to_owned(), Capacity::ClosedEnum);
    assert_eq!(stray.endorse_for_routing(&admission).err().map(|r| r.code), Some("LABEL_NOT_ENUMERATED"));
    let flag = model(true, Capacity::Bool);
    assert_eq!(flag.endorse_for_routing(&admission).err().map(|r| r.code), Some("LABEL_ENUMERATION_MISMATCH"));
}

#[test]
fn the_label_round_trips_through_the_canonical_encoder_byte_identically() {
    let tool = SourceId::ToolOutput(CapabilityId::new("fs/read").unwrap());
    let a = Labeled::mint_untrusted("x".to_owned(), tool, Capacity::FreeText, ModelTextParser).unwrap();
    let b = Labeled::host_computed("y".to_owned(), receipt(), Capacity::FreeText).unwrap();
    let joined = a.join(b, Capacity::FreeText, |x, y| x + &y).unwrap();
    let bytes = joined.label().canonical_bytes().unwrap();
    let parsed = Label::from_canonical_bytes(&bytes).unwrap();
    assert_eq!(&parsed, joined.label());
    assert_eq!(parsed.canonical_bytes().unwrap(), bytes);
    let text = String::from_utf8(bytes.clone()).unwrap();
    assert_eq!(
        text,
        format!(r#"{{"capacity":"FREE_TEXT","integrity":"UNTRUSTED","sources":[{{"id":"sha256:{}","kind":"HOST_COMPUTED"}},{{"id":"fs/read","kind":"TOOL_OUTPUT"}}]}}"#, "1f".repeat(32))
    );
    // A label that claims more integrity than its sources allow is refused.
    let forged = text.replace("UNTRUSTED", "TRUSTED");
    assert_eq!(Label::from_canonical_bytes(forged.as_bytes()).err().map(|r| r.code), Some("LABEL_INTEGRITY_MISMATCH"));
    let spaced = text.replacen(':', ": ", 1);
    assert_eq!(Label::from_canonical_bytes(spaced.as_bytes()).err().map(|r| r.code), Some("LABEL_NOT_CANONICAL"));
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        if path.is_dir() {
            if name != "target" && name != ".git" {
                rust_files(&path, out);
            }
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

/// N6: the strict model-text decoder is the only production constructor of
/// Untrusted values. Test files may call it; no other source file may.
#[test]
fn mint_untrusted_has_one_production_call_site() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf();
    let mut files = Vec::new();
    rust_files(&root, &mut files);
    assert!(files.len() > 100, "census found too few files under {}", root.display());
    let mut callers = Vec::new();
    for file in files {
        let rel = file.strip_prefix(&root).unwrap().to_string_lossy().replace('\\', "/");
        if rel.starts_with("tests/") || rel.contains("/tests/") {
            continue;
        }
        let text = std::fs::read_to_string(&file).unwrap_or_default();
        let calls = text.matches("mint_untrusted(").count() - text.matches("fn mint_untrusted(").count();
        if calls > 0 {
            callers.push(rel);
        }
    }
    assert_eq!(callers, vec!["omega_woland/src/model_json.rs".to_owned()]);
}
