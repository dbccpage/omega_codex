//! Original-host replay. The pinned Lean Rat operations use Classical.choice.
use checks_g02::lean_checker::{check, verify_receipt, ModuleConfig};
use codex_check_common::repo_root;
use std::{collections::BTreeSet, fs};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let module = "Reasoning.GradeTwo.RationalEntropy";
    let receipt = "dag/derivations/integration/grade2_agent4/RationalEntropy.json";
    let config = ModuleConfig {
        module: module.into(),
        namespace: format!("{module}."),
        receipt: receipt.into(),
        imports: vec!["Std".into()],
        allowed_axioms: BTreeSet::from([
            "Classical.choice".into(),
            "Quot.sound".into(),
            "propext".into(),
        ]),
        standalone: true,
        scoped_lakefile: None,
        aliases: Vec::new(),
        scoped_import_sources: Default::default(),
    };
    let root = repo_root();
    let result = check(&root, &config)?;
    match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => verify_receipt(
            &result.value(),
            &serde_json::from_slice(&fs::read(root.join(receipt))?)?,
            &config,
        )?,
        [arg] if arg == "--write" => fs::write(root.join(receipt), result.text())?,
        _ => return Err("expected no argument, or --write".into()),
    }
    println!(
        "Verified {} original-host rational entropy declarations",
        result.value()["theorems_checked"]
    );
    Ok(())
}
