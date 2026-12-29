//! Claim registry: the committed artifact is reproduced, and bad inputs are refused
//! without replacing it.

use checks_g09::build_registry as br;
use checks_g09::lean_mutation::TempDir;
use checks_g09::pyjson::{dumps, parse_bytes, J};
use codex_check_common::{repo_path, sha256_hex};
use std::path::PathBuf;

const PIN: &str = "217130a61a1c591d42f746f7508ffa27b6f7b03b";
const PREVIOUS: &[u8] = b"PREVIOUS REGISTRY\n";

/// A one-unit synthetic input set with a pre-existing output.
struct Fixture {
    _tmp: TempDir,
    units: PathBuf,
    wave: PathBuf,
    out: PathBuf,
    manifest: J,
}

fn default_corrections() -> J {
    J::Arr(vec![J::obj(vec![
        ("id", J::str("U/a")),
        ("field", J::str("status")),
        ("old", J::str("lean_proved")),
        ("new", J::str("open")),
        ("evidence", J::str("e")),
    ])])
}

impl Fixture {
    fn new() -> Fixture {
        Fixture::with("217130a", default_corrections(), true)
    }

    fn with(commit: &str, corrections: J, verified: bool) -> Fixture {
        let tmp = TempDir::new("omega-claim-registry");
        let units = tmp.0.join("units");
        std::fs::create_dir(&units).unwrap();
        let wave = tmp.0.join("wave.json");
        std::fs::write(&wave, "[]").unwrap();
        let out = tmp.0.join("out.json");
        std::fs::write(&out, PREVIOUS).unwrap();
        let mut f = Fixture { _tmp: tmp, units, wave, out, manifest: J::Null };
        let m = J::obj(vec![
            ("unit", J::str("U")),
            ("repo", J::str("19L57G1")),
            ("commit", J::str(commit)),
            (
                "results",
                J::Arr(vec![J::obj(vec![
                    ("id", J::str("U/a")),
                    ("statement", J::str("s")),
                    ("kind", J::str("theorem")),
                    ("status", J::str("lean_proved")),
                    ("source", J::str("f.lean:t")),
                    ("verdict", J::str("REFERENCE")),
                ])]),
            ),
        ]);
        let v = J::obj(vec![("unit", J::str("U")), ("corrections", corrections)]);
        f.write("U.map.json", &m);
        let mut entry = J::obj(vec![
            ("unit", J::str("U")),
            ("status", J::str(if verified { "verified" } else { "mapped" })),
            ("map_sha256", J::Str(f.sha("U.map.json"))),
        ]);
        if verified {
            f.write("U.verify.json", &v);
            entry.set("verify_sha256", J::Str(f.sha("U.verify.json")));
        }
        f.manifest = J::obj(vec![
            ("sources", J::obj(vec![("19L57G1", J::str(PIN))])),
            ("units", J::Arr(vec![entry])),
        ]);
        f.write_manifest();
        f
    }

    fn sha(&self, name: &str) -> String {
        sha256_hex(&std::fs::read(self.units.join(name)).unwrap())
    }

    fn write(&self, name: &str, obj: &J) {
        std::fs::write(self.units.join(name), dumps(obj, None, true)).unwrap();
    }

    fn write_manifest(&self) {
        self.write("MANIFEST.json", &self.manifest);
    }

    fn entry(&mut self) -> &mut J {
        match self.manifest.get_mut("units") {
            Some(J::Arr(units)) => &mut units[0],
            _ => unreachable!(),
        }
    }

    fn run(&self, extra: &[&str]) -> i32 {
        let mut args = vec![
            "--units".to_string(),
            self.units.to_string_lossy().into_owned(),
            "--wave".to_string(),
            self.wave.to_string_lossy().into_owned(),
            "--out".to_string(),
            self.out.to_string_lossy().into_owned(),
        ];
        args.extend(extra.iter().map(|s| s.to_string()));
        br::main(&args)
    }

    fn untouched(&self) -> bool {
        std::fs::read(&self.out).unwrap() == PREVIOUS
    }

    fn registry(&self) -> J {
        parse_bytes(&std::fs::read(&self.out).unwrap()).unwrap()
    }

    /// The refusal code 2 (not merely nonzero), with the previous output intact
    /// and no temporary file left beside it.
    fn assert_refused(&self) {
        assert_eq!(self.run(&[]), 2);
        assert!(self.untouched());
        let leftovers: Vec<_> = std::fs::read_dir(self.out.parent().unwrap())
            .unwrap()
            .filter_map(|e| e.ok())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .filter(|n| n.starts_with(".registry-"))
            .collect();
        assert!(leftovers.is_empty(), "{leftovers:?}");
    }
}

fn at<'a>(v: &'a J, path: &[&str]) -> &'a J {
    path.iter().fold(v, |v, k| match k.parse::<usize>() {
        Ok(i) => &v.as_arr().unwrap()[i],
        Err(_) => v.get(k).unwrap_or_else(|| panic!("no key {k}")),
    })
}

#[test]
fn committed_registry_is_reproduced() {
    assert_eq!(br::main(&["--check".to_string()]), 0);
}

#[test]
fn committed_coverage_names_unmapped_unit() {
    let path = repo_path(br::HERE).join("claim_registry.json");
    let reg = parse_bytes(&std::fs::read(path).unwrap()).unwrap();
    let gaps: Vec<&str> =
        at(&reg, &["coverage_gap"]).as_arr().unwrap().iter().map(|g| at(g, &["unit"]).as_str().unwrap()).collect();
    assert_eq!(gaps, ["L57-research-01"]);
    assert_eq!(at(&reg, &["counts", "units"]).as_i64(), Some(40));
}

#[test]
fn valid_correction_is_applied() {
    let f = Fixture::new();
    assert_eq!(f.run(&[]), 0);
    let reg = f.registry();
    let claim = at(&reg, &["claims", "0"]);
    assert_eq!(at(claim, &["result", "status"]).as_str(), Some("open"));
    assert_eq!(at(claim, &["verification"]).as_str(), Some("verified"));
    // The correction is recorded with its old value, and an open status makes
    // the statement an open obligation.
    assert_eq!(dumps(at(claim, &["corrections"]), None, true), r#"[{"field": "status", "old": "lean_proved", "evidence": "e"}]"#);
    assert_eq!(at(claim, &["open_obligation"]).as_str(), Some("s"));
    assert_eq!(at(claim, &["file"]).as_str(), Some("f.lean"));
    assert_eq!(at(claim, &["theorem"]).as_str(), Some("t"));
    assert_eq!(at(claim, &["commit"]).as_str(), Some("217130a"));
    assert_eq!(at(&reg, &["counts", "verifier_corrections_applied"]).as_i64(), Some(1));
}

#[test]
fn missing_maps_refused_and_output_kept() {
    let f = Fixture::new();
    std::fs::remove_file(f.units.join("U.map.json")).unwrap();
    f.assert_refused();
}

#[test]
fn empty_manifest_refused() {
    let mut f = Fixture::new();
    f.manifest.set("units", J::Arr(vec![]));
    f.write_manifest();
    f.assert_refused();
}

#[test]
fn unlisted_map_refused() {
    let f = Fixture::new();
    f.write("V.map.json", &J::obj(vec![("unit", J::str("V"))]));
    f.assert_refused();
}

#[test]
fn missing_verifier_refused() {
    let f = Fixture::new();
    std::fs::remove_file(f.units.join("U.verify.json")).unwrap();
    f.assert_refused();
}

#[test]
fn corrupt_verifier_refused() {
    let f = Fixture::new();
    std::fs::write(f.units.join("U.verify.json"), "{not json").unwrap();
    f.assert_refused();
}

#[test]
fn verifier_for_other_unit_refused() {
    let mut f = Fixture::new();
    f.write("U.verify.json", &J::obj(vec![("unit", J::str("W")), ("corrections", J::Arr(vec![]))]));
    let sha = f.sha("U.verify.json");
    f.entry().set("verify_sha256", J::Str(sha));
    f.write_manifest();
    f.assert_refused();
}

#[test]
fn unmatched_correction_refused() {
    let corrections = J::Arr(vec![J::obj(vec![
        ("id", J::str("U/zzz")),
        ("field", J::str("status")),
        ("new", J::str("open")),
    ])]);
    Fixture::with("217130a", corrections, true).assert_refused();
}

#[test]
fn mismatched_pin_refused() {
    Fixture::with("deadbeef", default_corrections(), true).assert_refused();
}

#[test]
fn unverified_unit_is_exposed_not_hidden() {
    let f = Fixture::with("217130a", default_corrections(), false);
    assert_eq!(f.run(&[]), 0);
    let reg = f.registry();
    assert_eq!(at(&reg, &["claims", "0", "verification"]).as_str(), Some("mapped"));
    assert_eq!(at(&reg, &["claims", "0", "result", "status"]).as_str(), Some("lean_proved"));
    assert_eq!(at(&reg, &["coverage_gap", "0", "status"]).as_str(), Some("mapped"));
}

#[test]
fn check_mode_detects_drift() {
    let f = Fixture::new();
    assert_eq!(f.run(&["--check"]), 1);
    assert!(f.untouched());
}

// The cases below are not in the Python test; they cover refusals the module
// documents and the Python test left unexercised.

#[test]
fn changed_map_bytes_refused() {
    let f = Fixture::new();
    let path = f.units.join("U.map.json");
    let mut bytes = std::fs::read(&path).unwrap();
    bytes.push(b'\n');
    std::fs::write(&path, bytes).unwrap();
    f.assert_refused();
}

#[test]
fn correction_to_unknown_field_refused() {
    let corrections =
        J::Arr(vec![J::obj(vec![("id", J::str("U/a")), ("field", J::str("id")), ("new", J::str("U/b"))])]);
    Fixture::with("217130a", corrections, true).assert_refused();
}

#[test]
fn short_commit_prefix_refused() {
    // Six characters of the pin: a prefix, but below the seven-character minimum.
    Fixture::with("217130", default_corrections(), true).assert_refused();
}

#[test]
fn check_mode_accepts_a_reproduced_output() {
    let f = Fixture::new();
    assert_eq!(f.run(&[]), 0);
    assert_eq!(f.run(&["--check"]), 0);
}
