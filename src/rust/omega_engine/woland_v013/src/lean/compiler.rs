use super::CompilerResult;
use std::env;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const TOOLCHAIN: &str = "leanprover--lean4---v4.33.0";

/// Inspect code tokens outside strings, line comments, and nested block comments.
pub(super) fn validate(snippet: &str) -> Result<(), String> {
    if snippet.trim().is_empty() {
        return Err("EMPTY_SNIPPET".into());
    }
    let mut imports = 0;
    let mut block_depth = 0usize;
    let mut quoted = false;
    for line in snippet.lines() {
        let mut chars = line.chars().peekable();
        while let Some(ch) = chars.next() {
            if block_depth > 0 {
                if ch == '/' && chars.next_if_eq(&'-').is_some() {
                    block_depth += 1;
                } else if ch == '-' && chars.next_if_eq(&'/').is_some() {
                    block_depth -= 1;
                }
            } else if quoted {
                if ch == '\\' {
                    chars.next();
                } else if ch == '"' {
                    quoted = false;
                }
            } else if ch == '-' && chars.next_if_eq(&'-').is_some() {
                break;
            } else if ch == '/' && chars.next_if_eq(&'-').is_some() {
                block_depth = 1;
            } else if ch == '"' {
                quoted = true;
            } else if ch.is_alphanumeric() || ch == '_' {
                let mut token = String::from(ch);
                while let Some(next) =
                    chars.next_if(|c| c.is_alphanumeric() || *c == '_' || *c == '\'')
                {
                    token.push(next);
                }
                if token == "import" {
                    if line != "import Init" {
                        return Err("IMPORT_NOT_INIT".into());
                    }
                    imports += 1;
                    if imports > 1 {
                        return Err("MULTIPLE_IMPORTS".into());
                    }
                }
            }
        }
    }
    Ok(())
}

fn installed() -> Option<PathBuf> {
    let exe = format!("lean{}", env::consts::EXE_SUFFIX);
    let mut candidates = Vec::new();
    if cfg!(windows) {
        candidates.push(
            Path::new(r"C:\Users\a343o\source\repos\.elan\toolchains")
                .join(TOOLCHAIN)
                .join("bin")
                .join(&exe),
        );
    }
    for bin in env::split_paths(&env::var_os("PATH").unwrap_or_default()) {
        if let Some(root) = bin.parent() {
            if root.ends_with(TOOLCHAIN) {
                candidates.push(bin.join(&exe));
            }
            if root.ends_with(".elan") {
                candidates.push(
                    root.join("toolchains")
                        .join(TOOLCHAIN)
                        .join("bin")
                        .join(&exe),
                );
            }
        }
    }
    candidates.into_iter().find(|path| path.is_file())
}

pub(super) fn run(snippet: &str) -> Result<CompilerResult, String> {
    let exe = installed().ok_or("LEAN_UNAVAILABLE")?;
    let mut child = Command::new(exe)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|_| "LEAN_SPAWN_FAILED")?;
    let mut stdin = child.stdin.take().ok_or("LEAN_STDIN_MISSING")?;
    let output = std::thread::scope(|scope| -> Result<_, String> {
        let writer = scope.spawn(move || stdin.write_all(snippet.as_bytes()));
        let output = child.wait_with_output().map_err(|_| "LEAN_WAIT_FAILED")?;
        writer
            .join()
            .map_err(|_| "LEAN_STDIN_FAILED")?
            .map_err(|_| "LEAN_STDIN_FAILED")?;
        Ok(output)
    })?;
    Ok(CompilerResult {
        exit: output.status.code(),
        stdout_empty: output.stdout.is_empty(),
        stderr_empty: output.stderr.is_empty(),
    })
}
