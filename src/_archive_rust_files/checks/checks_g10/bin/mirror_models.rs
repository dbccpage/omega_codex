//! Prints the two mirror models, the base-interface decoder count and the four
//! Boolean extra-channel completions as indented JSON.

fn main() {
    match checks_g10::mirror_models::report() {
        Ok(report) => println!("{}", report.dumps_indent2()),
        Err(message) => {
            eprintln!("ValueError: {message}");
            std::process::exit(1);
        }
    }
}
