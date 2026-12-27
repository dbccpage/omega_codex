use aleph::stage024::Stage024Candidate;
use aleph::wire::handle_jsonl_line;
use std::env;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Write};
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

fn run_stage024(args: &[String]) -> i32 {
    let default_packet = "<stage024<sub<s0><s1>><amb<x0><x1><x2>><m<<s0><x0>><<s1><x1>>><truth<true><false>><true<true>><chi<<x0><true>><<x1><true>><<x2><false>>>>";
    let packet = if args.is_empty() {
        default_packet.to_string()
    } else if args[0] == "-" || args[0] == "--stdin" {
        let mut buffer = String::new();
        if let Err(e) = io::stdin().read_to_string(&mut buffer) {
            eprintln!("error reading stdin: {e}");
            return 1;
        }
        buffer
    } else {
        args.join(" ")
    };

    match Stage024Candidate::parse_boundary_packet(packet.trim()).and_then(|cand| cand.verify()) {
        Ok(receipt) => match serde_json::to_string_pretty(&receipt) {
            Ok(json_str) => {
                println!("{json_str}");
                0
            }
            Err(e) => {
                eprintln!("serialization failed: {e}");
                1
            }
        },
        Err(e) => {
            eprintln!("REJECT: {e}");
            2
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "stage024" {
        process::exit(run_stage024(&args[2..]));
    }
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
        eprintln!("usage: aleph-check [--fixtures <path>] | aleph-check stage024 [<packet>|--stdin]");
        process::exit(2);
    };
    if let Err(e) = res {
        eprintln!("io error: {e}");
        process::exit(1);
    }
}

