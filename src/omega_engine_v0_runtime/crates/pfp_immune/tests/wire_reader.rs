use pfp_immune::{decide, handle_decide, DecideInput, Outcome, WireRational};
use serde_json::{json, Value};
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn typed(matches: Vec<String>, danger: i64, denominator: i64) -> DecideInput {
    DecideInput {
        signal1_matches: matches,
        danger_score: WireRational {
            num: danger,
            den: denominator,
        },
        threshold: WireRational { num: 1, den: 2 },
    }
}

#[test]
fn typed_and_json_decide_preserve_each_exact_disposition() {
    let actual = decide(typed(vec![], 0, 1)).unwrap();
    let expected = json!({"status":"PASS","disposition":"no rule match and no host danger"});
    assert_eq!(
        serde_json::from_str::<Value>(actual.json()).unwrap(),
        expected
    );
    assert!(matches!(actual, Outcome::Pass { .. }));
    let json_input =
        r#"{"signal1_matches":[],"danger_score":{"num":0,"den":1},"threshold":{"num":1,"den":2}}"#;
    assert_eq!(handle_decide(json_input).unwrap(), actual);
    let both = decide(typed(vec!["exact-rule".to_owned()], 1, 1)).unwrap();
    assert!(matches!(both, Outcome::Fail { .. }));
    assert_eq!(
        serde_json::from_str::<Value>(both.json()).unwrap(),
        json!({"status":"HOLD_OR_REPAIR",
                      "disposition":"two-signal activation: rule match and host danger score 1/1 exceeds threshold 1/2"})
    );
    assert_eq!(
        decide(typed(vec![], 0, 0)).unwrap_err(),
        "division by zero in rational denominator"
    );
    assert_eq!(
        handle_decide(&json_input.replace("\"den\":1", "\"den\":0")).unwrap_err(),
        "division by zero in rational denominator"
    );
}

#[test]
fn public_cli_runs_the_shared_decision_on_actual_input() {
    let unique = format!(
        "w03-immune-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    let path = std::env::temp_dir().join(unique);
    let raw =
        r#"{"signal1_matches":[],"danger_score":{"num":0,"den":1},"threshold":{"num":1,"den":2}}"#;
    std::fs::File::create(&path)
        .unwrap()
        .write_all(raw.as_bytes())
        .unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_pfp_immune"))
        .arg("decide")
        .arg("--input")
        .arg(&path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            std::fs::remove_file(&path).unwrap();
            panic!("immune CLI exceeded its bounded deadline");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let output = child.wait_with_output().unwrap();
    std::fs::remove_file(&path).unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        serde_json::from_slice::<Value>(&output.stdout).unwrap(),
        json!({"status":"PASS","disposition":"no rule match and no host danger"})
    );
    assert_eq!(output.stderr, b"");
}
