//! Native subprocess fixture shared by transport regression tests.
//! AuthorityEffect: None.
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub fn binary() -> &'static Path {
    static BINARY: OnceLock<PathBuf> = OnceLock::new();
    BINARY
        .get_or_init(|| {
            let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
                "{}-process-fixture-{}",
                env!("CARGO_PKG_NAME"),
                std::process::id()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            let binary = dir.join(format!("fixture{}", std::env::consts::EXE_SUFFIX));
            let source = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../tests/common/fixtures/subprocess.rs");
            let result = std::process::Command::new("rustc")
                .args([
                    "--edition=2021",
                    "-C",
                    "debuginfo=0",
                    "--crate-name",
                    "omega_process_fixture",
                ])
                .arg(source)
                .arg("-o")
                .arg(&binary)
                .output()
                .unwrap();
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            binary
        })
        .as_path()
}
