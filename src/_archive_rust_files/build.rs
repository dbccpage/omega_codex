use std::{fs, path::Path};
use toml_edit::DocumentMut;

fn main() {
    let package = Path::new(env!("CARGO_MANIFEST_DIR"))
        .canonicalize()
        .expect("locate TFQM package");
    let manifest_path = package.join("Cargo.toml");
    println!("cargo:rerun-if-changed={}", manifest_path.display());
    let manifest: DocumentMut = fs::read_to_string(&manifest_path)
        .expect("read TFQM manifest")
        .parse()
        .expect("parse TFQM manifest");

    // The member's library is under its package directory. Its test targets
    // and this build script live outside it, alongside the other Rust packages.
    let mut external = Vec::new();
    // These parts of the aggregate are compiled by their owning crates.
    for directory in ["../math/algebraic_fields", "../math/homology/tfqm"] {
        let root = package.join(directory).canonicalize().expect("locate TFQM sources");
        external.extend(governance::repo::package_sources(&root).expect("read TFQM sources"));
    }
    for test in manifest["test"]
        .as_array_of_tables()
        .expect("TFQM test targets")
    {
        let path = test["path"].as_str().expect("TFQM test target path");
        external.push(package.join(path).canonicalize().expect("locate TFQM test"));
    }
    let script = manifest["package"]["build"]
        .as_str()
        .expect("TFQM build script");
    external.push(
        package
            .join(script)
            .canonicalize()
            .expect("locate TFQM build script"),
    );
    governance::buildtime::run_including(&package, env!("CARGO_PKG_NAME"), &external);
}
