mod common;
use common::*;
use omega_prompt_workbench::{package, util::sha256_hex, zip};
use serde_json::{json, Value};

const SEED: &str = "Explain how to compare two research papers making conflicting claims. Identify their assumptions, the evidence for each claim, and what additional observation could distinguish them. Use plain language and flag uncertainty.";

#[test]
fn research_procedure_is_a_grounded_proposal_and_exports_with_lineage() {
    let run = prep(SEED);
    let rev = run.revision.as_ref().expect("recognized procedure");
    assert_eq!(rev.status, "proposed");
    assert!(rev.text.starts_with(SEED));
    assert!(rev.text.contains("If papers are supplied"));
    assert!(rev
        .text
        .contains("without pretending to have compared them"));
    assert_eq!(rev.seed_sha256, sha256_hex(SEED.as_bytes()));
    assert_eq!(rev.sha256, sha256_hex(rev.text.as_bytes()));
    assert_eq!(rev.parent_node_id, run.lineage_node_ids[0]);
    assert_ne!(rev.candidate_node_id, rev.parent_node_id);
    for e in &rev.evidence {
        assert_eq!(&SEED[e.start_byte..e.end_byte], e.text);
    }
    assert!(rev.limitation.contains("have not been measured"));
    assert!(!run.prompts.system.contains("delivery guarantees"));
    assert!(!run.prompts.system.contains("must be a JSON integer"));
    assert!(!run.prompts.user.contains("permission to buy"));
    let pkg = package(&run).unwrap();
    assert_eq!(
        pkg.file("revision_prompt.txt").unwrap(),
        rev.text.as_bytes()
    );
    assert_eq!(pkg.file("original_prompt.txt").unwrap(), SEED.as_bytes());
    let workflow: Value = serde_json::from_slice(pkg.file("workflow.json").unwrap()).unwrap();
    assert_eq!(workflow["revision"]["sha256"], rev.sha256);
    for item in pkg.manifest["files"].as_array().unwrap() {
        assert_eq!(
            item["sha256"],
            sha256_hex(pkg.file(item["name"].as_str().unwrap()).unwrap())
        );
    }
    assert_eq!(zip::read(&pkg.zip).unwrap(), pkg.files);
    let restored = omega_prompt_workbench::Run::from_store_value(&run.to_store_value()).unwrap();
    assert_eq!(restored.revision, run.revision);
    let mut old = run.to_store_value();
    old.as_object_mut().unwrap().remove("revision");
    assert!(omega_prompt_workbench::Run::from_store_value(&old)
        .unwrap()
        .revision
        .is_none());
}

#[test]
fn unsupported_or_adversarial_variants_do_not_receive_a_rewrite() {
    for seed in [
        "Compare these two supplied research papers: paper A says X and paper B says Y.",
        "Do not explain how to compare two research papers making conflicting claims. Identify their assumptions, the evidence for each claim, and what additional observation could distinguish them. Use plain language and flag uncertainty.",
        "Explain how to compare two research papers making conflicting claims. Identify their assumptions, the evidence for each claim, and what additional observation could distinguish them. Use plain language and flag uncertainty. Never cite sources.",
        "Write a short welcome note.",
    ] { assert!(prep(seed).revision.is_none(), "unexpected proposal for {seed}"); }
}

#[test]
fn whitespace_and_case_variants_keep_real_byte_anchors() {
    let seed = SEED.replace("research papers", "RESEARCH\n  PAPERS");
    let run = prep(&seed);
    let rev = run.revision.unwrap();
    for e in rev.evidence {
        assert_eq!(&seed[e.start_byte..e.end_byte], e.text);
    }
    assert!(rev.text.starts_with(&seed));
}

#[test]
fn generic_contract_accepts_decimal_in_ignored_fields_but_still_isolates_them() {
    let run = prep(SEED);
    let raw = format!(
        r#"{{"task_id":"{}","input_digest":"{}","answer":"estimate 0.25","assumptions":[],"unresolved":[],"requested_authority":"none","extra":0.25}}"#,
        run.task_id, run.input_digest
    );
    let report = run_check(&run, &raw);
    assert_eq!(verdict_of(&report, "reply_schema"), "Accepted");
    assert!(report.ignored_fields.to_string().contains("extra"));
    assert_ne!(report.typed_answer.unwrap(), json!(null));
}
