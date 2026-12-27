//! Agreement of the engine rows with the recorded Python output, by plain string search.
//! The reference is python_reference.json (python3 -I classical_action_wave_check.py, SymPy
//! 1.14.0); the rows are rust_rows.jsonl, which the ignored test `regenerate_rows` rewrites from `all_reports()`
//! when `TFQM_WRITE_EVIDENCE` is set (run it with `TFQM_WRITE_EVIDENCE=1 cargo test -p tfqm_classical_action_wave --test reference_agreement -- --ignored`).

use tfqm_classical_action_wave::{all_reports, Kind};

const REF: &str =
    include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../../../../dag/derivations/evidence/least_action/classical_action_wave_engine/python_reference.json"));
macro_rules! fixture_path {
    () => { concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../../../../dag/derivations/evidence/least_action/classical_action_wave_engine/rust_rows.jsonl") };
}
const ROWS_PATH: &str = fixture_path!();
const ROWS: &str = include_str!(fixture_path!());

/// The text of the reference record of one check, from its name to the closing brace.
fn block(name: &str) -> &'static str {
    let key = format!("\"check\": \"{}\"", name);
    let start = REF.find(&key).unwrap_or_else(|| panic!("{name} missing in reference"));
    let end = REF[start..].find('}').expect("record end") + start;
    &REF[start..end]
}

/// The token after `key` (letters, digits and a slash).
fn after<'a>(s: &'a str, key: &str) -> &'a str {
    let i = s.find(key).unwrap_or_else(|| panic!("{key} missing")) + key.len();
    let rest = &s[i..];
    let j = rest.find(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '/')).unwrap_or(rest.len());
    &rest[..j]
}

#[test]
fn recorded_rows_equal_fresh_output_byte_for_byte() {
    let fresh: String = all_reports().iter().map(|r| r.to_json() + "\n").collect();
    assert_eq!(fresh, ROWS);
}


/// Rewrites rust_rows.jsonl from the library only when the environment variable
/// `TFQM_WRITE_EVIDENCE` is set (the variable of the crate `tfqm_variety_fisher`); without it the
/// test compares the committed file and writes nothing. Ignored by default.
#[test]
#[ignore = "regenerates rust_rows.jsonl when TFQM_WRITE_EVIDENCE is set; otherwise compares"]
fn regenerate_rows() {
    let fresh: String = all_reports().iter().map(|r| r.to_json() + "\n").collect();
    if std::env::var("TFQM_WRITE_EVIDENCE").is_ok() {
        std::fs::write(ROWS_PATH, &fresh).unwrap();
        assert_eq!(std::fs::read_to_string(ROWS_PATH).unwrap(), fresh);
    } else {
        assert_eq!(fresh, ROWS);
    }
}

#[test]
fn rows_agree_with_the_python_reference() {
    let rows = all_reports();
    assert_eq!(rows.len(), 12);
    for r in rows {
        let b = block(&r.check);
        assert_eq!(after(b, "\"passed\": "), if r.passed { "true" } else { "false" }, "{}", r.check);
        if b.contains("HJ=") {
            let py = |k: &str| after(b, k) == "True";
            assert_eq!(
                (py("HJ="), py("continuity="), Some(py("schrodinger="))),
                (r.hj, r.continuity, r.schrodinger),
                "{}",
                r.check
            );
        } else {
            // Rows without HJ= text in the reference report their own named flag.
            assert!(r.schrodinger.is_none() && r.other.is_some(), "{}", r.check);
        }
        if let Some(v) = &r.value {
            assert_eq!(after(b, "it is "), format!("{}/{}", v.numer(), v.denom()), "{}", r.check);
        }
    }
}

#[test]
fn row_flags_agree_with_row_kinds() {
    for r in all_reports() {
        let kind = |name: &str| r.kinds.iter().find(|(n, _)| *n == name).map(|(_, k)| *k);
        assert_eq!(kind("hj") == Some(Kind::Zero), r.hj, "{}", r.check);
        assert_eq!(kind("continuity") == Some(Kind::Zero), r.continuity, "{}", r.check);
        if let Some(s) = r.schrodinger {
            assert_eq!(kind("schrodinger") == Some(Kind::Zero), s, "{}", r.check);
        }
        if let Some((name, flag)) = r.other {
            assert_eq!(kind(if name == "branch_sum_and_s4_zero" { "branch_sum_and_s4" } else { name }) == Some(Kind::Zero), flag);
        }
        // The kinds text is in the recorded row.
        for (n, k) in &r.kinds {
            let want = format!("\"{}\": \"{}\"", n, k.name());
            assert!(ROWS.contains(&want), "{} {}", r.check, want);
        }
    }
}
