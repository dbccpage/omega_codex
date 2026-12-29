use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if line.is_empty() {
            continue;
        }
        let out = engine_finite_probability::pfp_u1_selector_segment::replay(&line).expect("unknown public-input line");
        println!("{}", out);
    }
}
