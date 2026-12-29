//! Replay the recovered Lean programs with their original classical terms.
use checks_g02::lean_checker::{check, verify_receipt, ModuleConfig};
use codex_check_common::repo_root;
use std::collections::BTreeSet;
use std::fs;

const DIR: &str = "dag/derivations/integration/agent3_grade_one_fixtures";
const MODULES: &[(&str, &str, &[&str])] = &[
    ("OriginalRationalGates", "original_rational_gates", &["Tfqm.Imported.OperatorLifts.Lifts", "Regulate"]),
    ("OriginalTopology", "original_topology", &["Topology50"]),
];

/// Compare the worksheet's owner-to-declaration assignment with the source
/// sections, independently of the hashes and theorem sets in the receipt.
fn check_worksheet(root: &std::path::Path, config: &ModuleConfig, worksheet_receipt: &str) -> Result<(), String> {
    use checks_g02::lean_checker::{module_source_rel, theorem_full_names};
    use std::collections::BTreeMap;

    let index = fs::read_to_string(root.join("lean4/DerivationSources/Integration/Agent3GradeOneFixtures/WORKSHEET.tsv")).map_err(|e| e.to_string())?;
    let mut expected = BTreeMap::new();
    for line in index.lines().skip(1) {
        let fields: Vec<_> = line.split('\t').collect();
        let [owe, _, host, receipt, names] = fields.as_slice() else {
            return Err(format!("Malformed grade-one worksheet row: {line}"));
        };
        if *receipt != worksheet_receipt {
            continue;
        }
        let labels: BTreeSet<_> = names.split(',').map(str::to_string).collect();
        if *host != "original-host" || names.is_empty() || labels.len() != names.split(',').count()
            || expected.insert(owe.to_string(), labels).is_some()
        {
            return Err(format!("Invalid or repeated original-host worksheet row: {owe}"));
        }
    }
    let source = fs::read_to_string(codex_check_common::recorded_path(root, module_source_rel(&config.module))).map_err(|e| e.to_string())?;
    let mut actual: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for section in source.split("\n-- OWE-").skip(1) {
        let (id, body) = section.split_once('\n').ok_or("Unterminated obligation marker")?;
        let key = format!("OWE-{}", id.trim_end_matches('\r'));
        let names = actual.entry(key).or_default();
        for (label, _) in theorem_full_names(body, &config.namespace) {
            if !names.insert(label.clone()) {
                return Err(format!("Repeated theorem {label} under OWE-{id}"));
            }
        }
    }
    let all_names: BTreeSet<_> = theorem_full_names(&source, &config.namespace)
        .into_iter()
        .map(|(label, _)| label)
        .collect();
    let assigned: BTreeSet<_> = actual.values().flatten().cloned().collect();
    if expected.is_empty() || actual != expected || all_names != assigned {
        return Err(format!("{}: worksheet and Lean owner declarations disagree", config.module));
    }
    Ok(())
}

fn run(write: bool) -> Result<(), String> {
    let root = repo_root();
    for &(name, receipt_name, imports) in MODULES {
        let module = format!("Reasoning.GradeOne.{name}");
        let config = ModuleConfig {
            namespace: format!("{module}."),
            module,
            allowed_axioms: BTreeSet::from(["Classical.choice".into(), "Quot.sound".into(), "propext".into()]),
            imports: imports.iter().map(|s| (*s).to_owned()).collect(),
            receipt: format!("{DIR}/evidence/source_layout_v2/{receipt_name}.json"),
            scoped_lakefile: Some(format!("{DIR}/lakefile_original_hosts.toml")),
            aliases: Vec::new(),
            scoped_import_sources: Default::default(),
            standalone: false,
        };
        check_worksheet(&root, &config, &format!("{DIR}/{name}.json"))?;
        let result = check(&root, &config)?;
        let path = root.join(&config.receipt);
        if write {
            fs::write(path, result.text()).map_err(|e| e.to_string())?;
        } else {
            let bytes = fs::read(path).map_err(|e| e.to_string())?;
            let reviewed = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
            verify_receipt(&result.value(), &reviewed, &config)?;
        }
        println!("{name}: {} checked declarations", result.value()["theorems_checked"]);
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [] => run(false),
        [arg] if arg == "--write" => run(true),
        _ => Err("usage: check_grade_one_original_hosts [--write]".into()),
    }
}
