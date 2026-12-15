use std::env;
use std::io::{self, Read};
use std::process::ExitCode;

use _v0::white_barn::{admit, Arrival};

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let arrival = match args.next().as_deref() {
        Some("--person") => Arrival::Person,
        Some("--water") => Arrival::FromWater,
        Some("-") => {
            let mut buf = String::new();
            if io::stdin().read_to_string(&mut buf).is_err() {
                eprintln!("the slat could not be read");
                return ExitCode::from(1);
            }
            Arrival::Slip(buf)
        }
        Some(first) => {
            let mut prompt = first.to_string();
            for arg in args {
                prompt.push(' ');
                prompt.push_str(&arg);
            }
            Arrival::Slip(prompt)
        }
        None => Arrival::Slip(String::new()),
    };
    match admit(arrival) {
        Ok(passage) => {
            print!("{}", passage.report());
            ExitCode::from(0)
        }
        Err(refusal) => {
            eprintln!("{refusal}");
            ExitCode::from(1)
        }
    }
}
