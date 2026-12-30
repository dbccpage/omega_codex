//! Memory cap (`--max-memory`, `ALEPH_IR_MAX_MEMORY`): every stop is a clean
//! envelope with a known exit code, never an abort.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output};

fn bin() -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_aleph-ir"));
    c.env_remove("ALEPH_IR_MAX_MEMORY");
    c
}

fn tmp(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("aleph_r16_{}_{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn envelope(out: &Output) -> serde_json::Value {
    let text = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines.len(), 1, "exactly one envelope line, got {text:?}");
    serde_json::from_str(lines[0]).expect("envelope is JSON")
}

fn big_file(dir: &PathBuf, name: &str, bytes: usize, newline: bool) -> PathBuf {
    let p = dir.join(name);
    let mut f = std::fs::File::create(&p).unwrap();
    let chunk = vec![b'a'; 1 << 20];
    for _ in 0..(bytes >> 20) {
        f.write_all(&chunk).unwrap();
    }
    if newline {
        f.write_all(b"\n").unwrap();
    }
    p
}

#[test]
fn bad_settings_are_usage_errors() {
    for v in ["12", "1M", "2X", "1.2.3G"] {
        let out = bin().args(["component-witness", "--max-memory", v]).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{v}");
        assert_eq!(envelope(&out)["error"]["code"], "usage");
    }
    let out = bin().arg("component-witness").env("ALEPH_IR_MAX_MEMORY", "lots").output().unwrap();
    assert_eq!(out.status.code(), Some(2), "a bad env value is refused, not ignored");
}

#[test]
fn memory_report_names_cap_and_source() {
    let out = bin().args(["component-witness", "--memory-report"]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let err = String::from_utf8_lossy(&out.stderr);
    let rep: serde_json::Value = serde_json::from_str(err.lines().last().unwrap()).unwrap();
    assert_eq!(rep["schema"], "aleph_ir.memory-report/v1");
    assert_eq!(rep["max_memory_bytes"], 2u64 << 30, "default is 2 GiB");
    assert_eq!(rep["source"], "default");
    let out = bin()
        .args(["component-witness", "--memory-report"])
        .env("ALEPH_IR_MAX_MEMORY", "3G")
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    let rep: serde_json::Value = serde_json::from_str(err.lines().last().unwrap()).unwrap();
    assert_eq!(rep["max_memory_bytes"], 3u64 << 30);
    assert_eq!(rep["source"], "env");
    let out = bin()
        .args(["component-witness", "--memory-report", "--max-memory", "unlimited"])
        .env("ALEPH_IR_MAX_MEMORY", "3G")
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    let rep: serde_json::Value = serde_json::from_str(err.lines().last().unwrap()).unwrap();
    assert!(rep["max_memory_bytes"].is_null(), "flag beats env");
}

#[test]
fn whole_file_read_is_refused_up_front() {
    let d = tmp("admit");
    let archive = big_file(&d, "a.bin", 24 << 20, false);
    let out = bin()
        .args(["archive-statements", "--archive"])
        .arg(&archive)
        .arg("--out")
        .arg(d.join("o.jsonl"))
        .args(["--max-memory", "64M"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(11), "{}", String::from_utf8_lossy(&out.stdout));
    let env = envelope(&out);
    assert_eq!(env["outcome"], "refused");
    assert_eq!(env["payload"]["code"], "memory-cap-exceeded");
}

#[test]
fn streaming_reader_stops_with_a_budget_receipt() {
    let d = tmp("stream");
    let input = big_file(&d, "one_line.jsonl", 48 << 20, true);
    let out = bin()
        .args(["dag-stats", "--max-memory", "64M"])
        .arg(&input)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(13), "{}", String::from_utf8_lossy(&out.stdout));
    let env = envelope(&out);
    assert_eq!(env["outcome"], "budget_exhausted");
    assert_eq!(env["payload"]["budget_kind"], "max_memory");
    assert_eq!(env["payload"]["limit"], 64u64 << 20);
}

#[test]
fn hard_line_trip_prints_refusal_and_exits_11() {
    // verify-witness reads the witness whole without an admission check, so
    // a witness bigger than the cap reaches the allocator's hard line.
    let d = tmp("trip");
    let witness = big_file(&d, "w.json", 80 << 20, false);
    let input = d.join("in.jsonl");
    std::fs::write(&input, "").unwrap();
    let out = bin()
        .args(["verify-witness", "--max-memory", "64M", "--input"])
        .arg(&input)
        .arg("--witness")
        .arg(&witness)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(11), "{}", String::from_utf8_lossy(&out.stdout));
    let env = envelope(&out);
    assert_eq!(env["payload"]["code"], "memory-cap-exceeded");
}

#[cfg(target_os = "linux")]
#[test]
fn child_over_cap_is_killed_not_waited_on() {
    use aleph_ir::infrastructure::memory_cap::{install, CapSetting};
    use std::time::{Duration, Instant};
    if Command::new("python3").arg("-c").arg("0").status().is_err() {
        return;
    }
    install(CapSetting::Bytes(128 << 20), |_, _| std::process::exit(11));
    let mut child = Command::new("python3")
        .args(["-c", "import time; x = bytearray(400 << 20); x[::4096] = b'1' * len(x[::4096]); time.sleep(30)"])
        .spawn()
        .unwrap();
    let start = Instant::now();
    let res = aleph_ir::infrastructure::export_runner::wait_capped(
        &mut child,
        Instant::now() + Duration::from_secs(60),
        Duration::from_millis(10),
    )
    .unwrap();
    match res {
        Err(rss) => assert!(rss > 128 << 20, "killed at {rss}"),
        Ok(st) => panic!("child was not killed by the cap: {st:?}"),
    }
    assert!(start.elapsed() < Duration::from_secs(20));
}
