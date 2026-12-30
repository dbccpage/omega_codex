use serde_json::{json, Value};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn aleph_ir_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_aleph-ir"))
}

fn run_cli(args: &[&str], stdin_data: Option<&str>) -> (i32, Value, String) {
    let mut cmd = Command::new(aleph_ir_bin());
    cmd.args(args).stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin_data.is_some() {
        cmd.stdin(Stdio::piped());
    } else {
        cmd.stdin(Stdio::null());
    }

    let mut child = cmd.spawn().expect("spawn aleph-ir");
    if let Some(data) = stdin_data {
        let mut stdin = child.stdin.take().expect("stdin handle");
        let owned = data.to_owned();
        let writer = std::thread::spawn(move || {
            let _ = stdin.write_all(owned.as_bytes());
            let _ = stdin.flush();
        });
        let output = child.wait_with_output().expect("wait aleph-ir");
        writer.join().expect("stdin writer");
        let code = output.status.code().expect("exit code");
        let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
        let stderr = String::from_utf8(output.stderr).expect("utf8 stderr");
        let parsed: Value = serde_json::from_str(stdout.trim()).unwrap_or_else(|e| {
            panic!("invalid stdout JSON: {e}\nstdout={stdout}\nstderr={stderr}")
        });
        return (code, parsed, stderr);
    }

    let output = child.wait_with_output().expect("wait aleph-ir");
    let code = output.status.code().expect("exit code");
    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    let stderr = String::from_utf8(output.stderr).expect("utf8 stderr");
    let parsed: Value = serde_json::from_str(stdout.trim())
        .unwrap_or_else(|e| panic!("invalid stdout JSON: {e}\nstdout={stdout}\nstderr={stderr}"));
    (code, parsed, stderr)
}

#[test]
fn cli_preserves_engine_envelope_and_exit_codes() {
    // Exit 0: component-witness
    let (code, v, _) = run_cli(&["component-witness"], None);
    assert_eq!(code, 0);
    assert_eq!(v["schema"], "aleph_ir.engine_result/v1");
    assert_eq!(v["authority_effect"], "None");
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(v["payload"]["path_count"], 5);

    // Exit 0: valid dag-stats
    let valid_jsonl =
        "{\"module\":\"M\",\"name\":\"a\",\"kind\":\"def\",\"type_tree\":[\"sort\",[\"0\"]],\"body_tree\":null}\n";
    let (code, v, _) = run_cli(&["dag-stats", "-"], Some(valid_jsonl));
    assert_eq!(code, 0);
    assert_eq!(v["schema"], "aleph_ir.engine_result/v1");
    assert_eq!(v["authority_effect"], "None");
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(v["payload"]["declarations"], 1);

    // Exit 11: refused outcomes (empty corpus & boolean bvar)
    for (label, input, expected_code) in [
        ("empty", "   \n", "empty-corpus"),
        (
            "bool-v",
            "{\"module\":\"M\",\"name\":\"b\",\"kind\":\"def\",\"type_tree\":[\"v\",true],\"body_tree\":null}\n",
            "malformed-expr",
        ),
    ] {
        let (code, v, _) = run_cli(&["dag-stats", "-"], Some(input));
        assert_eq!(code, 11, "expected exit 11 for {label}, got {v}");
        assert_eq!(v["schema"], "aleph_ir.engine_result/v1");
        assert_eq!(v["authority_effect"], "None");
        assert_eq!(v["outcome"], "refused");
        assert_eq!(v["payload"]["code"], expected_code);
    }

    // Exit 2: EngineError on malformed JSON and CLI usage errors
    for (label, args, stdin_data, expected_err) in [
        (
            "malformed-json",
            vec!["dag-stats", "-"],
            Some("{not-json\n"),
            "malformed-json",
        ),
        ("unknown-subcmd", vec!["no-such-command"], None, "usage"),
        ("missing-flag", vec!["dag-stats"], None, "usage"),
    ] {
        let (code, v, _) = run_cli(&args, stdin_data);
        assert_eq!(code, 2, "expected exit 2 for {label}, got {v}");
        assert_eq!(v["schema"], "aleph_ir.engine_result/v1");
        assert_eq!(v["authority_effect"], "None");
        assert!(
            v.get("outcome").is_none(),
            "EngineError should not carry outcome: {v}"
        );
        assert_eq!(v["error"]["code"], expected_err);
    }
}

#[test]
fn cli_inventory_uses_engine_envelope() {
    let (code, v, _) = run_cli(&["inventory", "canon", "A.«B.C»", "Init.Data.List"], None);
    // ALEPHIR_REFACTOR_005: inventory joined the EngineEnvelope contract.
    assert_eq!(code, 0);
    assert_eq!(v["schema"], "aleph_ir.engine_result/v1", "{v}");
    assert_eq!(v["authority_effect"], "None");
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(v["payload"]["canon"], json!(["A.«B.C»", "Init.Data.List"]));

    let fp_in = json!({
        "a": {
            "source_digest": "sa",
            "edges": [["B", "resolved", "b"]],
            "certifiable": true,
            "incomplete_reasons": []
        },
        "b": {
            "source_digest": "sb",
            "edges": [],
            "certifiable": true,
            "incomplete_reasons": []
        }
    })
    .to_string();
    let (code, v, _) = run_cli(&["inventory", "fingerprint", "--input", "-"], Some(&fp_in));
    assert_eq!(code, 0);
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(v["payload"]["values"]["a"]["status"], "complete");
    assert_eq!(v["payload"]["values"]["b"]["status"], "complete");

    let reuse_in = json!({
        "compiler_version": "lean4.35.0",
        "source_digest": "s",
        "artifact_compiler": "other",
        "artifact_source_digest": "s",
        "package": "Aleph",
        "closure_status": "complete",
        "dependency_builds": []
    })
    .to_string();
    let (code, v, _) = run_cli(&["inventory", "reuse", "--input", "-"], Some(&reuse_in));
    // A refused reuse decision is a valid decision (accepted payload).
    assert_eq!(code, 0);
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(v["payload"]["reuse"], false);
    assert_eq!(v["payload"]["provenance"], "refused");

    // Usage error still exits 2 with EngineError JSON
    let (code, v, _) = run_cli(&["inventory", "unknown-sub"], None);
    assert_eq!(code, 2);
    assert_eq!(v["error"]["code"], "usage");
}

#[test]
fn cli_ingest_and_query_roundtrip_via_sqlite_ffi() {
    let unique = format!(
        "alephir_m1_cli_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock")
            .as_nanos()
    );
    let tmp_dir = std::env::temp_dir().join(unique);
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let db_path = tmp_dir.join("corpus.sqlite");
    let db_str = db_path.to_str().expect("utf8 path");

    let decl_jsonl = concat!(
        "{\"schema_version\":1,\"module\":\"M\",\"source_file\":\"M.lean\",",
        "\"name\":\"M.id_thm\",\"kind\":\"theorem\",\"level_params\":[],",
        "\"type_tree\":[\"sort\",[\"0\"]],\"body_tree\":null,",
        "\"type_binders\":[],\"body_binders\":[],\"deps_type\":[],\"deps_body\":[],\"extra\":{}}\n"
    );

    let (code, v, _) = run_cli(
        &["ingest", "--db", db_str, "--input", "-"],
        Some(decl_jsonl),
    );
    assert_eq!(code, 0, "ingest failed: {v}");
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(v["payload"]["declarations_inserted"], 1);

    // ALEPHIR_REFACTOR_002 F05: a malformed (string) schema_version is
    // refused, never defaulted to v1 as this fixture used to rely on.
    let bad_version = decl_jsonl.replace("\"schema_version\":1,", "\"schema_version\":\"1.0\",");
    let (code, v, _) = run_cli(
        &["ingest", "--db", db_str, "--input", "-"],
        Some(&bad_version),
    );
    assert_eq!(code, 2, "string schema_version must be refused: {v}");
    assert_eq!(v["error"]["code"], "unsupported-record-schema");

    let (code, v, _) = run_cli(&["query", "--db", db_str, "--name", "M.id_thm"], None);
    assert_eq!(code, 0, "query failed: {v}");
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(v["payload"][0]["name"], "M.id_thm");

    let _ = std::fs::remove_dir_all(&tmp_dir);
}
