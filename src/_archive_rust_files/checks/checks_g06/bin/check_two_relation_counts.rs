//! Prints the two-relation orbit-count report (one JSON line, sorted keys), the
//! label and bound, then PASS or FAIL. Exit 0 exactly when every computed value
//! equals the expected one; 1 otherwise (also on an internal consistency error).

fn main() {
    match checks_g06::two_relation_counts::main_output() {
        Ok((code, text)) => {
            print!("{text}");
            std::process::exit(code);
        }
        Err(e) => {
            eprintln!("AssertionError: {e}");
            std::process::exit(1);
        }
    }
}
