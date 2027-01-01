use anomalon_core::compiler::lexer::tokenize;
use std::fs;

fn main() {
    let src = fs::read_to_string("../docs/autop/textbook/l161_universal_synthesis.atp").unwrap();
    let tokens = tokenize(&src);
    for t in &tokens {
        println!("{:?}", t.token);
    }
}
