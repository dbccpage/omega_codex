//! Native subprocess behavior fixtures. AuthorityEffect: None.
use std::io::{self, BufRead, Write};
use std::process::{Command, Stdio};
use std::time::Duration;

fn line(input: &mut impl BufRead) {
    let mut line = String::new();
    input.read_line(&mut line).unwrap();
}
fn emit(text: &str, crlf: bool) {
    let mut out = io::stdout().lock();
    write!(out, "{text}{}", if crlf { "\r\n" } else { "\n" }).unwrap();
    out.flush().unwrap();
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = if args.get(1).map(String::as_str) == Some("context-replay") {
        args.get(2).map(String::as_str).unwrap_or("")
    } else {
        args.get(1).map(String::as_str).unwrap_or("")
    };
    const REPLY: &str = r#"{"schema":"omega.context.replay.v1","outcome":{"kind":"fixture"}}"#;
    match mode {
        "hold" => std::thread::sleep(Duration::from_millis(800)),
        "replay-open-pipe" => {
            Command::new(std::env::current_exe().unwrap())
                .arg("hold")
                .stdin(Stdio::inherit())
                .stdout(Stdio::inherit())
                .stderr(Stdio::inherit())
                .spawn()
                .unwrap();
            emit(REPLY, false);
        }
        "replay-stderr" => {
            io::stderr().write_all(&vec![b'e'; 256 * 1024]).unwrap();
            emit(REPLY, false);
        }
        "replay-output-flood" => {
            let _ = io::stdout().write_all(&vec![b'x'; (1 << 20) + 1]);
            std::thread::sleep(Duration::from_secs(2));
        }
        mode if mode.starts_with("mcp-") => {
            let mut input = io::stdin().lock();
            let crlf = mode == "mcp-crlf";
            line(&mut input);
            if mode == "mcp-unsupported" {
                emit(
                    r#"{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"1900-01-01"}}"#,
                    false,
                );
                return;
            }
            emit(
                r#"{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-06-18"}}"#,
                crlf,
            );
            line(&mut input);
            line(&mut input);
            match mode {
                "mcp-pages" => {
                    emit(
                        r#"{"jsonrpc":"2.0","id":99,"method":"sampling/createMessage"}"#,
                        false,
                    );
                    emit(
                        r#"{"jsonrpc":"2.0","method":"notifications/tools/list_changed"}"#,
                        false,
                    );
                    emit(
                        r#"{"jsonrpc":"2.0","id":2,"result":{"tools":[{"name":"a","inputSchema":{}}],"nextCursor":"p2","ttlMs":60000}}"#,
                        false,
                    );
                    let mut reply = String::new();
                    input.read_line(&mut reply).unwrap();
                    assert!(reply.contains("-32601") && reply.contains("99"));
                    line(&mut input);
                    emit(
                        r#"{"jsonrpc":"2.0","id":3,"result":{"tools":[{"name":"b","inputSchema":{}}],"ttlMs":30000}}"#,
                        false,
                    );
                }
                "mcp-float" => emit(
                    r#"{"jsonrpc":"2.0","id":2,"result":{"tools":[{"name":"a","inputSchema":{"minimum":1.5}}]}}"#,
                    false,
                ),
                "mcp-cursor-loop" => {
                    emit(
                        r#"{"jsonrpc":"2.0","id":2,"result":{"tools":[],"nextCursor":"same"}}"#,
                        false,
                    );
                    line(&mut input);
                    emit(
                        r#"{"jsonrpc":"2.0","id":3,"result":{"tools":[],"nextCursor":"same"}}"#,
                        false,
                    );
                }
                "mcp-noise" => {
                    for _ in 0..70 {
                        emit(
                            r#"{"jsonrpc":"2.0","method":"notifications/tools/list_changed"}"#,
                            false,
                        );
                        std::thread::sleep(Duration::from_millis(20));
                    }
                }
                "mcp-block-write" => {
                    emit(
                        &format!(
                            r#"{{"jsonrpc":"2.0","id":2,"result":{{"tools":[],"nextCursor":"{}"}}}}"#,
                            "x".repeat(900_000)
                        ),
                        false,
                    );
                    std::thread::sleep(Duration::from_secs(2));
                }
                _ => emit(r#"{"jsonrpc":"2.0","id":2,"result":{"tools":[]}}"#, true),
            }
        }
        _ => {
            let real =
                std::fs::read_to_string(std::env::current_exe().unwrap().with_extension("real"))
                    .unwrap();
            let output = Command::new(real)
                .args(&args[1..])
                .stdin(Stdio::inherit())
                .output()
                .unwrap();
            assert!(output.status.success());
            let output = String::from_utf8(output.stdout)
                .unwrap()
                .replace("\"feasible\"", "\"feasible_changed\"")
                .replace("\"verified\"", "\"verified_changed\"");
            print!("{output}");
        }
    }
}
