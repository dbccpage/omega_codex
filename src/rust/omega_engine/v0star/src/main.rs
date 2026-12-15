use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use v0star::{experiment_receipts, measure_report, representative_json};

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        Some("measure") => {
            let mut historical = PathBuf::from("_ow/uros_ascent_tower");
            let mut package = PathBuf::from("src/rust/omega_engine/v0star");
            let mut lean_log = None;
            while let Some(flag) = args.next() {
                match flag.as_str() {
                    "--historical" => {
                        if let Some(path) = args.next() {
                            historical = PathBuf::from(path);
                        }
                    }
                    "--package" => {
                        if let Some(path) = args.next() {
                            package = PathBuf::from(path);
                        }
                    }
                    "--lean-log" => lean_log = args.next(),
                    _ => {}
                }
            }
            print!(
                "{}",
                measure_report(&historical, &package, lean_log.as_deref())
            );
            ExitCode::SUCCESS
        }
        Some("experiments") => match experiment_receipts() {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("experiments failed: {err:?}");
                ExitCode::FAILURE
            }
        },
        _ => match representative_json() {
            Ok(text) => {
                println!("{text}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("run failed: {err:?}");
                ExitCode::FAILURE
            }
        },
    }
}
