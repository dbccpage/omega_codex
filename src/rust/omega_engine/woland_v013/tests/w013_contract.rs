//! W-013 contract.
//! Default profile calls `woland_v013::dispatch` (no `--compat`).
//! Each compat profile calls `woland_v013::dispatch_profile`.
//! AuthorityEffect stays None.
//! A compat fixture is also run on the historical `woland_v00N` binary.
//! The v013 `--compat v00N` wire must match, including whether `row` is present.

use serde_json::{json, Value};
use std::collections::HashMap;
use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use woland_v013::{dispatch, dispatch_profile, Profile};

const SEATS: [&str; 22] = [
    "hella",
    "azazello",
    "natasha",
    "yaroslava",
    "begemot",
    "jeremy",
    "koroviev",
    "annushka",
    "polina",
    "bengalsky",
    "stravinsky",
    "liudmila",
    "levy_matvei",
    "aphranius",
    "pontius_pilate",
    "mark_ratslayer",
    "yeshua",
    "margarita",
    "abadonna",
    "master",
    "woland",
    "bezdomny",
];

const ATTACHMENT_OPERAD: &str =
    "op_dbb295b2e7391546d24ea194534d6cf131434b0a8098369a3802b5eb1c685b60";
const EIGHT_GLYPH_TAPE: &str =
    "op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f";

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        static N: AtomicU64 = AtomicU64::new(0);
        let path = env::temp_dir().join(format!(
            "woland-w013-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).expect("temp dir");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct RestoreCwd(PathBuf);

impl Drop for RestoreCwd {
    fn drop(&mut self) {
        let _ = env::set_current_dir(&self.0);
    }
}

static CWD: Mutex<()> = Mutex::new(());

fn with_temp_cwd<T>(body: impl FnOnce() -> T) -> T {
    let _guard = CWD.lock().expect("cwd lock");
    let dir = TempDir::new();
    let old = env::current_dir().expect("cwd");
    env::set_current_dir(&dir.0).expect("chdir");
    let _restore = RestoreCwd(old);
    body()
}

fn library_default(cmd: &str, body: &Value) -> Result<Value, String> {
    with_temp_cwd(|| dispatch(cmd, body))
}

fn library_profile(profile: Profile, cmd: &str, body: &Value) -> Result<Value, String> {
    with_temp_cwd(|| dispatch_profile(profile, cmd, body))
}

#[derive(Debug)]
struct Wire {
    code: i32,
    body: Value,
}

fn run_program(exe: &Path, args: &[&str], cmd: &str, body: &Value, dir: &Path) -> Wire {
    let envelope = json!({"cmd": cmd, "body": body});
    let mut child = Command::new(exe)
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|err| panic!("spawn {}: {err}", exe.display()));
    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(&serde_json::to_vec(&envelope).expect("envelope"))
        .expect("write stdin");
    let output = child.wait_with_output().expect("wait");
    let text = String::from_utf8(output.stdout).expect("stdout utf-8");
    let parsed: Value = serde_json::from_str(text.trim()).unwrap_or_else(|err| {
        panic!(
            "stdout was not JSON from {} {args:?}: {err}; stdout={text:?}; stderr={}",
            exe.display(),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    Wire {
        code: output.status.code().unwrap_or_else(|| {
            panic!(
                "no exit code from {} stderr={}",
                exe.display(),
                String::from_utf8_lossy(&output.stderr)
            )
        }),
        body: parsed,
    }
}

fn v013_bin() -> &'static Path {
    Path::new(env!("CARGO_BIN_EXE_woland_v013"))
}

fn run_v013(args: &[&str], cmd: &str, body: &Value) -> Wire {
    let dir = TempDir::new();
    run_program(v013_bin(), args, cmd, body, &dir.0)
}

fn historical_binary(version: &str) -> PathBuf {
    static CACHE: OnceLock<Mutex<HashMap<String, PathBuf>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let mut guard = cache.lock().expect("historical build lock");
    if let Some(path) = guard.get(version) {
        return path.clone();
    }
    let crate_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .expect("repo root")
        .join("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine")
        .join(format!("woland_{version}"));
    let manifest = crate_dir.join("Cargo.toml");
    let target = PathBuf::from(r"C:\Users\a343o\AppData\Local\Temp\woland-target-w013-hist");
    let output = Command::new("cargo")
        .args([
            "build",
            "--offline",
            "--locked",
            "--manifest-path",
        ])
        .arg(&manifest)
        .arg("--bin")
        .arg(format!("woland_{version}"))
        .env("CARGO_TARGET_DIR", &target)
        .env("CARGO_NET_OFFLINE", "true")
        .env("CARGO_TERM_COLOR", "never")
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|err| panic!("spawn cargo for {version}: {err}"));
    assert!(
        output.status.success(),
        "build woland_{version} failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let exe = target
        .join("debug")
        .join(format!("woland_{version}{}", env::consts::EXE_SUFFIX));
    assert!(exe.is_file(), "missing historical binary {}", exe.display());
    guard.insert(version.to_string(), exe.clone());
    exe
}

fn trace() -> Value {
    json!({
        "trace_id": "t1",
        "stage_sequence": ["INTAKE", "CHECK"],
        "input_colours": ["Prompt"],
        "output_colour": "Audit",
        "arity": 1,
        "check_passed": true
    })
}

fn receipt_body() -> Value {
    json!({
        "status": "sealed",
        "command": "woland_v001 dry-run",
        "git_rev": "abc",
        "input_sha256": "ab".repeat(32),
        "models": {"requested": [], "returned": []},
        "calls": 0,
        "cost_usd": 0,
        "operads_found": 1,
        "antibodies_kept": 0,
        "antibodies_dropped": 0,
        "authority_effect": "None",
        "authorized_by": null
    })
}

fn construct() -> Value {
    json!({
        "seat": "Construct",
        "colour": "Claim",
        "trace_id": "tr-construct",
        "candidate_text": "candidate",
        "route_or_gap": "gap",
        "breaks_d4": "d4 note",
        "breaks_d5": "d5 note",
        "projection_only": false,
        "moment_only": false,
        "welch_k": "unset",
        "claim_bound": "bound"
    })
}

fn quarantine_signal_2() -> Value {
    json!({
        "op": "record",
        "pattern_match": false,
        "danger_match": true,
        "danger_independent": true,
        "severity": "HIGH",
        "operad_id": ATTACHMENT_OPERAD,
        "budget_state": "Settled",
        "tape_id": EIGHT_GLYPH_TAPE
    })
}

fn assert_no_authority_grant(value: &Value) {
    match value {
        Value::Object(map) => {
            if let Some(effect) = map.get("authority_effect") {
                assert_eq!(effect, "None", "{value}");
            }
            if let Some(authorized_by) = map.get("authorized_by") {
                assert!(authorized_by.is_null(), "{value}");
            }
            for child in map.values() {
                assert_no_authority_grant(child);
            }
        }
        Value::Array(items) => {
            for item in items {
                assert_no_authority_grant(item);
            }
        }
        _ => {}
    }
}

fn assert_refusal_keys(profile: Profile, body: &Value, error: &str) {
    assert_eq!(body["ok"], false);
    assert_eq!(body["error"], error);
    let map = body.as_object().expect("refusal object");
    if profile.refusal_has_row() {
        assert!(map.contains_key("row"), "refusal omitted row: {body}");
        assert!(body["row"].is_null(), "{body}");
    } else {
        assert!(!map.contains_key("row"), "v001-v004 refusal emitted row: {body}");
        let mut keys: Vec<&str> = map.keys().map(String::as_str).collect();
        keys.sort_unstable();
        assert_eq!(keys, ["error", "ok"], "{body}");
    }
}

fn assert_profile_matches_historical(
    version: &str,
    profile: Profile,
    cmd: &str,
    body: &Value,
) -> Wire {
    let historical_dir = TempDir::new();
    let compat_dir = TempDir::new();
    let historical = run_program(&historical_binary(version), &[], cmd, body, &historical_dir.0);
    let compat = run_program(
        v013_bin(),
        &["--compat", version],
        cmd,
        body,
        &compat_dir.0,
    );
    assert_eq!(
        compat.code, historical.code,
        "{version} {cmd} exit status diverged\nhistorical={historical:?}\ncompat={compat:?}",
        historical = historical.body,
        compat = compat.body
    );
    assert_eq!(
        compat.body, historical.body,
        "{version} {cmd} wire shape diverged"
    );
    match library_profile(profile, cmd, body) {
        Ok(value) => {
            assert_eq!(compat.code, 0, "{version} {cmd}");
            assert_eq!(compat.body, value, "{version} {cmd} library wire");
            assert_no_authority_grant(&value);
        }
        Err(err) => {
            assert_eq!(compat.code, 1, "{version} {cmd}");
            assert_refusal_keys(profile, &compat.body, &err);
            assert_no_authority_grant(&compat.body);
        }
    }
    compat
}

fn assert_compat_version(version: &str, profile: Profile, success_cmd: &str, success_body: Value) {
    assert_eq!(Profile::parse(version), Some(profile));
    let refusal = assert_profile_matches_historical(version, profile, "not-a-command", &json!({}));
    assert_eq!(refusal.code, 1, "{version} refusal exit");
    let opposite = if profile.refusal_has_row() {
        "v001"
    } else {
        "v005"
    };
    let other = run_v013(&["--compat", opposite], "not-a-command", &json!({}));
    assert_ne!(
        refusal.body, other.body,
        "a {version} refusal shape used as the result of a different profile is a failure"
    );
    if profile.refusal_has_row() {
        assert!(refusal.body.get("row").is_some());
        assert!(other.body.get("row").is_none());
    } else {
        assert!(refusal.body.get("row").is_none());
        assert_eq!(other.body["row"], Value::Null);
    }
    let success = assert_profile_matches_historical(version, profile, success_cmd, &success_body);
    if success_cmd == "lean" && success.code != 0 {
        assert_eq!(success.code, 1, "{version} lean");
        assert!(success.body.get("row").is_some(), "{version} lean refusal row");
        assert!(success.body["row"].is_null());
        return;
    }
    assert_eq!(success.code, 0, "{version} {success_cmd} {success:?}");
    assert_eq!(success.body["ok"], true, "{version} {success_cmd}");
    assert_no_authority_grant(&success.body);
}

fn assert_default_refusal(cmd: &str, body: Value, error: &str) {
    let library = library_default(cmd, &body).expect_err(cmd);
    assert_eq!(library, error);
    let same = library_profile(Profile::V013, cmd, &body).expect_err("default profile");
    assert_eq!(same, library);
    let wire = run_v013(&[], cmd, &body);
    assert_eq!(wire.code, 1, "{cmd} {wire:?}");
    assert_eq!(
        wire.body,
        json!({"ok": false, "error": error, "row": null})
    );
    let mut keys: Vec<&str> = wire
        .body
        .as_object()
        .expect("object")
        .keys()
        .map(String::as_str)
        .collect();
    keys.sort_unstable();
    assert_eq!(keys, ["error", "ok", "row"]);
}

fn assert_command_ok(cmd: &str, body: Value) {
    let value = library_default(cmd, &body).unwrap_or_else(|err| panic!("{cmd} is not callable: {err}"));
    assert_eq!(value.get("ok"), Some(&json!(true)), "{cmd} {value}");
    assert_ne!(
        value.get("error").and_then(Value::as_str),
        Some(format!("unknown command: {cmd}").as_str())
    );
    assert_no_authority_grant(&value);
}

#[test]
fn t_w013_001_default_mine_refusal_shape() {
    assert_eq!(Profile::parse("v013"), Some(Profile::V013));
    let traces = json!([trace()]);
    assert_default_refusal(
        "mine-operads",
        json!({"prompt_template_id": "single_slot"}),
        "missing property: traces",
    );
    assert_default_refusal(
        "mine-operads",
        json!({"traces": traces}),
        "missing property: prompt_template_id",
    );
    assert_default_refusal(
        "not-a-command",
        json!({}),
        "unknown command: not-a-command",
    );

    let mined = library_default(
        "mine-operads",
        &json!({"traces": [trace()], "prompt_template_id": "single_slot"}),
    )
    .expect("v011 route");
    assert_eq!(mined["ok"], true);
    assert_eq!(mined["row"]["prompt_template_id"], "single_slot");
    assert_eq!(mined["authority_effect"], "None");
    assert!(mined["authorized_by"].is_null());
    assert_eq!(mined["prompt_template_loaded"], false);
    assert_eq!(mined["model_called"], false);
    let wire = run_v013(
        &[],
        "mine-operads",
        &json!({"traces": [trace()], "prompt_template_id": "single_slot"}),
    );
    assert_eq!(wire.code, 0, "{wire:?}");
    assert_eq!(wire.body, mined);

    assert_command_ok("validate", construct());
    assert_command_ok("canon", json!({"n": 1}));
    assert_command_ok(
        "screen",
        json!({"antibodies": [], "clean_panel": []}),
    );
    assert_command_ok("receipt", receipt_body());
    assert_command_ok("budget", json!({"op": "preflight_refuse"}));
    assert_command_ok("tape", json!({"op": "leave_recorded"}));
    assert_command_ok("quarantine", quarantine_signal_2());
    assert_command_ok("genome", json!({"op": "record", "text": "w013"}));
    match library_default("lean", &json!({"op": "check", "snippet": "import Init"})) {
        Ok(value) => {
            assert_eq!(value["ok"], true);
            assert_eq!(value["authority_effect"], "None");
            assert!(value["authorized_by"].is_null());
            assert_eq!(value["row"]["snippet"], "import Init");
        }
        Err(err) => {
            assert_ne!(err, "unknown command: lean");
            assert!(
                err == "LEAN_UNAVAILABLE" || err == "LEAN_SPAWN_FAILED" || err == "LEAN_EXIT_MISSING",
                "{err}"
            );
        }
    }
    assert_command_ok(
        "symbol",
        json!({"op": "dry_run", "candidate": {"disposition": "refuse", "id": "local"}}),
    );
    assert_command_ok("roster", json!({"op": "bind", "seats": SEATS}));
    assert_command_ok(
        "tower",
        json!({"op": "move", "move": "discharge", "change": "none", "s": 3, "d": 1, "b": 0}),
    );
    assert_command_ok("collapse", json!(["AA", "AA", "B"]));
    assert_command_ok(
        "catalog",
        json!({"kind": "stage", "file": "stage_2_ideation.yaml"}),
    );
}

#[test]
fn t_w013_002_default_refuses_traces_only_body_v001_accepts() {
    let body = json!({"traces": [trace()]});
    let accepted = library_profile(Profile::V001, "mine-operads", &body).expect("v001 traces only");
    assert_eq!(accepted["ok"], true);
    assert!(accepted.get("operads").is_some());
    assert!(accepted.get("row").is_none());

    let refused = library_default("mine-operads", &body).expect_err("default traces only");
    assert_eq!(refused, "missing property: prompt_template_id");
    let wire = run_v013(&[], "mine-operads", &body);
    assert_eq!(wire.code, 1);
    assert_eq!(
        wire.body,
        json!({"ok": false, "error": "missing property: prompt_template_id", "row": null})
    );

    let v001_wire = run_v013(&["--compat", "v001"], "mine-operads", &body);
    assert_eq!(v001_wire.code, 0, "{v001_wire:?}");
    assert_eq!(v001_wire.body, accepted);
    // Treating the default profile as --compat v001 is a failure.
    assert_ne!(wire.body, v001_wire.body);
    assert_ne!(wire.code, v001_wire.code);
    assert!(v001_wire.body.get("row").is_none());
    assert!(wire.body.get("row").is_some());
}

#[test]
fn t_w013_c001_compat_v001_wire_shape() {
    assert_compat_version("v001", Profile::V001, "canon", json!({"n": 1}));
    let mined = assert_profile_matches_historical(
        "v001",
        Profile::V001,
        "mine-operads",
        &json!({"traces": [trace()]}),
    );
    assert_eq!(mined.code, 0);
    assert_eq!(mined.body["ok"], true);
    assert!(mined.body.get("row").is_none());
    let receipt = assert_profile_matches_historical("v001", Profile::V001, "receipt", &receipt_body());
    assert_eq!(receipt.code, 0);
    assert_eq!(receipt.body["receipt"]["authority_effect"], "None");
    assert!(receipt.body["receipt"]["authorized_by"].is_null());
}

#[test]
fn t_w013_c002_compat_v002_wire_shape() {
    assert_compat_version(
        "v002",
        Profile::V002,
        "budget",
        json!({"op": "preflight_refuse"}),
    );
}

#[test]
fn t_w013_c003_compat_v003_wire_shape() {
    assert_compat_version("v003", Profile::V003, "tape", json!({"op": "leave_recorded"}));
}

#[test]
fn t_w013_c004_compat_v004_wire_shape() {
    assert_compat_version("v004", Profile::V004, "quarantine", quarantine_signal_2());
}

#[test]
fn t_w013_c005_compat_v005_wire_shape() {
    assert_compat_version(
        "v005",
        Profile::V005,
        "genome",
        json!({"op": "record", "text": "w013"}),
    );
}

#[test]
fn t_w013_c006_compat_v006_wire_shape() {
    assert_compat_version(
        "v006",
        Profile::V006,
        "lean",
        json!({"op": "check", "snippet": "import Init"}),
    );
}

#[test]
fn t_w013_c007_compat_v007_wire_shape() {
    assert_compat_version(
        "v007",
        Profile::V007,
        "symbol",
        json!({"op": "dry_run", "candidate": {"disposition": "refuse", "id": "local"}}),
    );
}

#[test]
fn t_w013_c008_compat_v008_wire_shape() {
    assert_compat_version(
        "v008",
        Profile::V008,
        "roster",
        json!({"op": "bind", "seats": SEATS}),
    );
}

#[test]
fn t_w013_c009_compat_v009_wire_shape() {
    assert_compat_version(
        "v009",
        Profile::V009,
        "tower",
        json!({"op": "move", "move": "refuse", "change": "none", "s": 3, "d": 1, "b": 0}),
    );
}

#[test]
fn t_w013_c010_compat_v010_wire_shape() {
    assert_compat_version("v010", Profile::V010, "collapse", json!(["AA", "AA", "B"]));
}

#[test]
fn t_w013_c011_compat_v011_wire_shape() {
    assert_compat_version(
        "v011",
        Profile::V011,
        "mine-operads",
        json!({"traces": [trace()], "prompt_template_id": "single_slot"}),
    );
}

#[test]
fn t_w013_c012_compat_v012_wire_shape() {
    assert_compat_version(
        "v012",
        Profile::V012,
        "catalog",
        json!({"kind": "stage", "file": "stage_2_ideation.yaml"}),
    );
}
