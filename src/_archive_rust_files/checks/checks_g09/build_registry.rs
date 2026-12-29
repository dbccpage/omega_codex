//! Build or check `claim_registry.json` from the pinned unit maps
//! (`dag/derivations/integration/legacy_2026-11-09`).
//!
//! Registry shape: Repository -> Commit -> File -> Theorem -> Admissions -> Result
//! -> Countermodel -> Open obligations.
//!
//! Inputs live in `units/`: `MANIFEST.json` names every expected unit, its status
//! (verified | mapped | unmapped), and the sha256 of each map and verifier file.
//! The build refuses, before touching the output, when:
//!   - a manifest unit's map or verifier is missing, malformed, or has a wrong hash;
//!   - a map or verifier file is present that the manifest does not list;
//!   - a map's or verifier's unit field names another unit;
//!   - a map's repository is unknown or its declared commit conflicts with the pin;
//!   - a correction names an unknown claim id or field;
//!   - a required field (`unit`, `status`, `results`, a result `id`, a correction
//!     `new`, a wave slice field) is absent or has the wrong JSON type.
//! The output is written to a temporary file and moved into place only on success.
//!
//! Exit codes: 0 written or reproduced, 1 `--check` found a difference, 2 refused.

use crate::pyjson::{dumps, parse_bytes, J};
use codex_check_common::{repo_path, sha256_hex};
use std::path::{Path, PathBuf};

pub const SCHEMA: &str =
    "Repository -> Commit -> File -> Theorem -> Admissions -> Result -> Countermodel -> Open obligations";
pub const FIELDS: [&str; 8] =
    ["statement", "kind", "status", "source", "admissions", "omega_counterpart", "verdict", "reason"];
pub const HERE: &str = "dag/derivations/integration/legacy_2026-11-09";

/// A refusal: the inputs do not determine a registry.
#[derive(Debug, Clone, PartialEq)]
pub struct RegistryError(pub String);

fn refuse<T>(msg: String) -> Result<T, RegistryError> {
    Err(RegistryError(msg))
}

fn file_name(path: &Path) -> String {
    path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
}

fn load(path: &Path) -> Result<(Vec<u8>, J), RegistryError> {
    let name = file_name(path);
    let raw = std::fs::read(path).map_err(|e| RegistryError(format!("{name}: cannot read ({e})")))?;
    let value = parse_bytes(&raw).map_err(|e| RegistryError(format!("{name}: malformed JSON ({e})")))?;
    Ok((raw, value))
}

/// `d.get(key)` with Python's `None` for an absent key.
fn get<'a>(v: &'a J, key: &str) -> &'a J {
    v.get(key).unwrap_or(&J::Null)
}

/// `d.get(key) or default`.
fn get_or(v: &J, key: &str, default: J) -> J {
    let x = get(v, key);
    if x.truthy() { x.clone() } else { default }
}

fn required_str<'a>(v: &'a J, key: &str, whose: &str) -> Result<&'a str, RegistryError> {
    match v.get(key) {
        Some(J::Str(s)) => Ok(s),
        _ => refuse(format!("{whose}: missing or non-string field '{key}'")),
    }
}

fn pin_matches(declared: &J, pin: &str) -> bool {
    let declared = declared.as_str().unwrap_or("").trim().to_lowercase();
    declared.chars().count() >= 7 && pin.to_lowercase().starts_with(&declared)
}

fn map_and_verify_files(units_dir: &Path) -> Result<Vec<String>, RegistryError> {
    let rd = std::fs::read_dir(units_dir)
        .map_err(|e| RegistryError(format!("{}: cannot read ({e})", file_name(units_dir))))?;
    let mut names: Vec<String> = rd
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".map.json") || n.ends_with(".verify.json"))
        .collect();
    names.sort();
    Ok(names)
}

/// Build the registry value from a units directory and a wave file.
pub fn build(units_dir: &Path, wave_path: &Path) -> Result<J, RegistryError> {
    let (_, manifest) = load(&units_dir.join("MANIFEST.json"))?;
    let pins = get_or(&manifest, "sources", J::Obj(vec![]));
    let entries = match get_or(&manifest, "units", J::Arr(vec![])) {
        J::Arr(a) => a,
        _ => return refuse("MANIFEST.json: units is not a list".into()),
    };
    if entries.is_empty() {
        return refuse("MANIFEST.json lists no units".into());
    }
    let mut names = Vec::new();
    for e in &entries {
        names.push(required_str(e, "unit", "MANIFEST.json unit entry")?);
        required_str(e, "status", "MANIFEST.json unit entry")?;
    }
    let mut dupes: Vec<&str> = Vec::new();
    for (i, n) in names.iter().enumerate() {
        if names[..i].contains(n) && !dupes.contains(n) {
            dupes.push(n);
        }
    }
    if !dupes.is_empty() {
        return refuse(format!("MANIFEST.json lists units twice: {dupes:?}"));
    }

    let mut expected = Vec::new();
    for e in &entries {
        let (unit, status) = (get(e, "unit").as_str().unwrap(), get(e, "status").as_str().unwrap());
        if status == "mapped" || status == "verified" {
            expected.push(format!("{unit}.map.json"));
        }
        if status == "verified" {
            expected.push(format!("{unit}.verify.json"));
        }
    }
    let unexpected: Vec<String> =
        map_and_verify_files(units_dir)?.into_iter().filter(|n| !expected.contains(n)).collect();
    if !unexpected.is_empty() {
        return refuse(format!("files not in MANIFEST.json: {unexpected:?}"));
    }

    let mut claims: Vec<J> = Vec::new();
    let mut applied: i64 = 0;
    let mut coverage: Vec<J> = Vec::new();
    for e in &entries {
        let (unit, status) = (get(e, "unit").as_str().unwrap(), get(e, "status").as_str().unwrap());
        if status == "unmapped" {
            let reason = e.get("reason").cloned().unwrap_or(J::str(""));
            coverage.push(J::obj(vec![("unit", J::str(unit)), ("status", J::str("unmapped")), ("reason", reason)]));
            continue;
        }
        if status != "mapped" && status != "verified" {
            return refuse(format!("{unit}: unknown status '{status}'"));
        }
        let (raw, m) = load(&units_dir.join(format!("{unit}.map.json")))?;
        if get(e, "map_sha256").as_str() != Some(sha256_hex(&raw).as_str()) {
            return refuse(format!("{unit}.map.json: sha256 differs from MANIFEST.json"));
        }
        if get(&m, "unit").as_str() != Some(unit) {
            return refuse(format!("{unit}.map.json: names unit {}", get(&m, "unit").repr()));
        }
        let repo_value = get(&m, "repo");
        let (repo, pin) = match repo_value.as_str().and_then(|r| pins.get(r).map(|p| (r, p))) {
            Some((r, J::Str(p))) => (r, p.as_str()),
            Some(_) => return refuse(format!("{unit}: the pin for {} is not a string", repo_value.repr())),
            None => return refuse(format!("{unit}: unknown repository {}", repo_value.repr())),
        };
        if !pin_matches(get(&m, "commit"), pin) {
            return refuse(format!(
                "{unit}: declared commit {} conflicts with pin {pin}",
                get(&m, "commit").repr()
            ));
        }
        let results = match m.get("results") {
            Some(J::Arr(a)) => a,
            _ => return refuse(format!("{unit}.map.json: no results list")),
        };
        // Claim id -> a copy of the result, in first-seen order.
        let mut res: Vec<(String, J)> = Vec::new();
        for r in results {
            if !matches!(r, J::Obj(_)) {
                return refuse(format!("{unit}.map.json: a result is not an object"));
            }
            let id = required_str(r, "id", &format!("{unit}.map.json result"))?;
            if res.iter().any(|(k, _)| k == id) {
                return refuse(format!("{unit}: duplicate claim ids"));
            }
            res.push((id.to_string(), r.clone()));
        }

        if status == "verified" {
            let (raw, v) = load(&units_dir.join(format!("{unit}.verify.json")))?;
            if get(e, "verify_sha256").as_str() != Some(sha256_hex(&raw).as_str()) {
                return refuse(format!("{unit}.verify.json: sha256 differs from MANIFEST.json"));
            }
            if get(&v, "unit").as_str() != Some(unit) {
                return refuse(format!("{unit}.verify.json: names unit {}", get(&v, "unit").repr()));
            }
            let corrections = match v.get("corrections") {
                Some(J::Arr(a)) => a,
                _ => return refuse(format!("{unit}.verify.json: no corrections list")),
            };
            for c in corrections {
                let id = get(c, "id");
                let slot = id.as_str().and_then(|id| res.iter_mut().find(|(k, _)| k == id));
                let Some((_, r)) = slot else {
                    return refuse(format!("{unit}.verify.json: correction for unknown claim {}", id.repr()));
                };
                let field = match get(c, "field").as_str() {
                    Some(f) if FIELDS.contains(&f) => f,
                    _ => {
                        return refuse(format!(
                            "{unit}.verify.json: correction to unknown field {}",
                            get(c, "field").repr()
                        ))
                    }
                };
                let Some(new) = c.get("new") else {
                    return refuse(format!("{unit}.verify.json: correction without a new value"));
                };
                r.set(field, new.clone());
                let note = J::obj(vec![
                    ("field", J::str(field)),
                    ("old", get(c, "old").clone()),
                    ("evidence", get(c, "evidence").clone()),
                ]);
                if r.get("corrections").is_none() {
                    r.set("corrections", J::Arr(vec![]));
                }
                match r.get_mut("corrections") {
                    Some(J::Arr(list)) => list.push(note),
                    _ => return refuse(format!("{unit}.map.json: a result's corrections is not a list")),
                }
                applied += 1;
            }
        } else {
            coverage.push(J::obj(vec![
                ("unit", J::str(unit)),
                ("status", J::str("mapped")),
                ("reason", J::str("map not verified")),
            ]));
        }

        for (id, r) in &res {
            let source = match get_or(r, "source", J::str("")) {
                J::Str(s) => s,
                _ => return refuse(format!("{unit}: claim '{id}' has a non-string source")),
            };
            let (file, thm) = match source.split_once(':') {
                Some((f, t)) => (f.to_string(), t.to_string()),
                None => (source.clone(), String::new()),
            };
            let oc = match get_or(r, "omega_counterpart", J::Obj(vec![])) {
                J::Str(s) => J::obj(vec![
                    ("kind", J::str(if s.contains(':') { "lean_decl" } else { "ref" })),
                    ("ref", J::Str(s)),
                ]),
                other @ J::Obj(_) => other,
                _ => return refuse(format!("{unit}: claim '{id}' has an unusable omega_counterpart")),
            };
            let kind = get(r, "kind");
            let status_is_open = get(r, "status").as_str() == Some("open");
            let statement = get(r, "statement");
            claims.push(J::obj(vec![
                ("id", J::str(id)),
                ("repository", J::str(repo)),
                ("commit", J::Str(pin.chars().take(7).collect())),
                ("file", J::Str(file)),
                ("theorem", if thm.is_empty() { J::Null } else { J::Str(thm) }),
                ("kind", kind.clone()),
                ("admissions", get_or(r, "admissions", J::Arr(vec![]))),
                ("result", J::obj(vec![("statement", statement.clone()), ("status", get(r, "status").clone())])),
                ("countermodel", if kind.as_str() == Some("countermodel") { statement.clone() } else { J::Null }),
                (
                    "open_obligation",
                    if kind.as_str() == Some("open") || status_is_open { statement.clone() } else { J::Null },
                ),
                (
                    "omega",
                    J::obj(vec![("kind", get(&oc, "kind").clone()), ("ref", get_or(&oc, "ref", J::Null))]),
                ),
                ("verdict", get(r, "verdict").clone()),
                ("reason", get(r, "reason").clone()),
                ("verification", J::str(status)),
                ("corrections", r.get("corrections").cloned().unwrap_or(J::Arr(vec![]))),
                ("unit", J::str(unit)),
            ]));
        }
    }

    let (_, wave) = load(wave_path)?;
    let wave_name = file_name(wave_path);
    let slices = match &wave {
        J::Arr(a) => a,
        _ => return refuse(format!("{wave_name}: not a list")),
    };
    let mut wave1 = Vec::new();
    for s in slices {
        let mut row = Vec::new();
        for key in ["id", "title", "targets", "sources"] {
            match s.get(key) {
                Some(v) => row.push((key, v.clone())),
                None => return refuse(format!("{wave_name}: a slice lacks '{key}'")),
            }
        }
        wave1.push(J::obj(row));
    }

    // Verdict counts, sorted by verdict.
    let mut by: Vec<(String, i64)> = Vec::new();
    for c in &claims {
        let key = match get(c, "verdict") {
            J::Str(s) => s.clone(),
            other => {
                return refuse(format!("claim {}: verdict {} is not a string", get(c, "id").repr(), other.repr()))
            }
        };
        match by.iter_mut().find(|(k, _)| *k == key) {
            Some(slot) => slot.1 += 1,
            None => by.push((key, 1)),
        }
    }
    by.sort();
    let count = |key: &str| claims.iter().filter(|c| get(c, key).truthy()).count() as i64;
    let sources = match &pins {
        J::Obj(m) => J::Obj(m.iter().map(|(k, v)| (k.clone(), J::obj(vec![("commit", v.clone())]))).collect()),
        _ => return refuse("MANIFEST.json: sources is not an object".into()),
    };
    Ok(J::obj(vec![
        ("schema", J::str(SCHEMA)),
        ("sources", sources),
        ("omega_base", get(&manifest, "omega_base").clone()),
        ("coverage_gap", J::Arr(coverage)),
        (
            "counts",
            J::obj(vec![
                ("units", J::int(entries.len() as i64)),
                ("claims", J::int(claims.len() as i64)),
                ("verifier_corrections_applied", J::int(applied)),
                ("by_verdict", J::Obj(by.into_iter().map(|(k, n)| (k, J::int(n))).collect())),
                ("countermodels", J::int(count("countermodel"))),
                ("open_obligations", J::int(count("open_obligation"))),
            ]),
        ),
        ("wave1_slices", J::Arr(wave1)),
        ("claims", J::Arr(claims)),
    ]))
}

/// The registry file bytes: one-space indent, non-ASCII kept, final newline.
pub fn render(registry: &J) -> Vec<u8> {
    let mut text = dumps(registry, Some(1), false);
    text.push('\n');
    text.into_bytes()
}

/// Command line: `[--units DIR] [--wave PATH] [--out PATH] [--check]`.
/// Defaults are the committed files under `dag/derivations/integration/legacy_2026-11-09`.
pub fn main(args: &[String]) -> i32 {
    let mut units: PathBuf = repo_path(HERE).join("units");
    let mut wave: PathBuf = repo_path(HERE).join("wave1.json");
    let mut out: PathBuf = repo_path(HERE).join("claim_registry.json");
    let mut check = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let (flag, inline) = match a.split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f, Some(v.to_string())),
            _ => (a.as_str(), None),
        };
        let slot = match flag {
            "--check" if inline.is_none() => {
                check = true;
                continue;
            }
            "--units" => &mut units,
            "--wave" => &mut wave,
            "--out" => &mut out,
            _ => {
                eprintln!("usage: build_registry [--units DIR] [--wave PATH] [--out PATH] [--check]");
                eprintln!("build_registry: error: unrecognized arguments: {a}");
                return 2;
            }
        };
        match inline.or_else(|| it.next().cloned()) {
            Some(v) => *slot = PathBuf::from(v),
            None => {
                eprintln!("build_registry: error: argument {flag}: expected one argument");
                return 2;
            }
        }
    }
    let data = match build(&units, &wave) {
        Ok(registry) => render(&registry),
        Err(RegistryError(msg)) => {
            eprintln!("registry: refused: {msg}");
            return 2;
        }
    };
    let out_name = file_name(&out);
    if check {
        if std::fs::read(&out).ok().as_deref() != Some(data.as_slice()) {
            eprintln!("registry: {out_name} is not reproduced by its inputs");
            return 1;
        }
        println!("registry: reproduced");
        return 0;
    }
    let parent = out.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let tmp = parent.join(format!(".registry-{}.json", std::process::id()));
    let written = std::fs::write(&tmp, &data).and_then(|_| std::fs::rename(&tmp, &out));
    if let Err(e) = written {
        let _ = std::fs::remove_file(&tmp);
        eprintln!("registry: cannot write {out_name}: {e}");
        return 1;
    }
    println!("registry: wrote {out_name}");
    0
}
