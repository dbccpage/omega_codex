use aleph::wire::handle_jsonl_line;
use std::env;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Write};
use std::process;

fn run_reader<R: BufRead, W: Write>(reader: R, mut out: W) -> io::Result<()> {
    for line_res in reader.lines() {
        let line = line_res?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        match handle_jsonl_line(trimmed) {
            Ok(resp) => {
                writeln!(out, "{resp}")?;
            }
            Err(err) => {
                writeln!(
                    out,
                    "{}",
                    serde_json::json!({
                        "id": "",
                        "op": "",
                        "ok": false,
                        "result": { "error": err.to_string() },
                        "authority_effect": "none"
                    })
                )?;
            }
        }
    }
    out.flush()
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let stdout = io::stdout();
    let out = stdout.lock();
    let res = if args.len() == 3 && args[1] == "--fixtures" {
        match File::open(&args[2]) {
            Ok(file) => run_reader(BufReader::new(file), out),
            Err(e) => {
                eprintln!("failed to open {}: {e}", args[2]);
                process::exit(1);
            }
        }
    } else if args.len() == 1 {
        let stdin = io::stdin();
        run_reader(stdin.lock(), out)
    } else {
        eprintln!("usage: aleph-check [--fixtures <path>]");
        process::exit(2);
    };
    if let Err(e) = res {
        eprintln!("io error: {e}");
        process::exit(1);
    }
}

