//! Usage: register_wave2_dag_nodes [--write-unvalidated]
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match checks_g08::wave2_dag_nodes::register(&args) {
        Ok(code) => std::process::exit(code),
        Err(e) => {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
    }
}
