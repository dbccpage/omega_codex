#![allow(dead_code)]
use std::{collections::HashMap, path::PathBuf};

// Harness types mirror only the boundary; the implementation is the audited file.
struct SandboxConfig {
    command: Vec<String>,
    cwd: Option<PathBuf>,
    timeout_ms: u64,
    memory_limit_bytes: u64,
    max_output_bytes: usize,
    env: HashMap<String, String>,
}
#[derive(Debug)]
enum SandboxOutcome {
    Completed {
        exit_code: i32,
        stdout: String,
        stderr: String,
        duration_ms: u64,
        peak_memory_bytes: u64,
    },
    TimedOut,
    MemoryLimitExceeded,
    OutputLimitExceeded,
    LaunchRefused(String),
    IsolationUnavailable(String),
}
#[path = "../omega_engine/crates_rs/omega_sandbox/src/windows.rs"]
mod windows;

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("late-output") => {
            std::thread::sleep(std::time::Duration::from_millis(1500));
            println!("{}", "x".repeat(4096));
            return;
        }
        Some("root-child") => {
            std::process::Command::new(std::env::current_exe().unwrap())
                .arg("late-output")
                .stdout(std::process::Stdio::inherit())
                .stderr(std::process::Stdio::inherit())
                .spawn()
                .unwrap();
            return;
        }
        _ => {}
    }
    let config = SandboxConfig {
        command: vec![
            std::env::current_exe()
                .unwrap()
                .to_string_lossy()
                .into_owned(),
            "root-child".into(),
        ],
        cwd: None,
        timeout_ms: 5000,
        memory_limit_bytes: 256 * 1024 * 1024,
        max_output_bytes: 64,
        env: HashMap::new(),
    };
    let result = windows::run_windows(&config);
    println!("Actual Windows sandbox outcome: {result:?}");
    match result {
        SandboxOutcome::Completed {
            exit_code: 0,
            stdout,
            ..
        } if stdout.is_empty() => {
            println!(
                "REPRODUCED: late inherited-pipe overflow was reported as successful empty output"
            );
        }
        SandboxOutcome::OutputLimitExceeded => println!("NOT_REPRODUCED: overflow was retained"),
        other => panic!("Probe did not reach the reviewed path: {other:?}"),
    }
}
