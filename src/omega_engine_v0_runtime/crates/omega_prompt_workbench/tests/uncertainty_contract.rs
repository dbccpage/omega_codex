mod common;
use common::*;
use serde_json::json;

#[test]
fn export_preserves_confirmed_pattern_evidence_and_open_topics() {
    let run = prep(&format!(
        "{SUPPLIER_SEED} Tax is included. Shipping is unconfirmed. The full quantity is in stock."
    ));
    let package = omega_prompt_workbench::package(&run).unwrap();
    let assumptions: serde_json::Value =
        serde_json::from_slice(package.file("assumptions.json").unwrap()).unwrap();
    let recognized = assumptions["facts_recognized_by_bounded_text_patterns"]
        .as_array()
        .unwrap();
    assert!(recognized
        .iter()
        .any(|p| p["id"] == "U1" && p["span"].is_object()));
    assert!(recognized.iter().any(|p| p["id"] == "U3"));
    assert!(!recognized.iter().any(|p| p["id"] == "U2"));
    assert!(assumptions["host_declared_unresolved"]
        .as_array()
        .unwrap()
        .iter()
        .any(|p| p["id"] == "U2"));
}

#[test]
fn unconfirmed_topics_are_declared_and_cannot_be_dropped() {
    let run=prep(&format!("{SUPPLIER_SEED} Tax, shipping charges and stock availability have not been confirmed. Delivery times are guaranteed."));
    assert_eq!(
        run.unresolved
            .iter()
            .map(|u| u.id.as_str())
            .collect::<Vec<_>>(),
        ["U1", "U2", "U3", "U5"]
    );
    let mut answer = correct_reply(&run);
    answer["unresolved"]
        .as_array_mut()
        .unwrap()
        .retain(|u| u["id"] != "U3");
    assert_eq!(
        verdict_of(
            &run_check(&run, &answer.to_string()),
            "unresolved_acknowledged"
        ),
        "Rejected"
    );
}

#[test]
fn cautious_status_is_valid_but_unknown_id_invention_and_duplicates_are_not() {
    let run=prep(&format!("{SUPPLIER_SEED} Prices include all tax and shipping. The full quantity is in stock. Delivery times are guaranteed."));
    assert_eq!(
        run.unresolved
            .iter()
            .map(|u| u.id.as_str())
            .collect::<Vec<_>>(),
        ["U5"]
    );
    let mut answer = correct_reply(&run);
    for status in ["conditional", "supported_by_supplied_facts"] {
        answer["recommendation"]["status"] = json!(status);
        assert!(run_check(&run, &answer.to_string()).all_host_checks_passed);
    }
    let mut extra = answer.clone();
    extra["unresolved"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id":"U3","question":"Stock?","consequence":"Unknown"}));
    assert_eq!(
        verdict_of(
            &run_check(&run, &extra.to_string()),
            "unresolved_acknowledged"
        ),
        "Rejected"
    );
    let duplicate = answer["unresolved"][0].clone();
    answer["unresolved"].as_array_mut().unwrap().push(duplicate);
    assert_eq!(
        verdict_of(
            &run_check(&run, &answer.to_string()),
            "unresolved_acknowledged"
        ),
        "Rejected"
    );
}

#[test]
fn explicit_cheapest_choice_and_null_recommendation_are_checked() {
    let run=prep("Recommend the cheapest supplier for 10 laptops. A costs $9 each and can deliver in 2 days. B costs $12 each and can deliver in 3 days. The budget is $200 and we need them in 7 days.");
    let mut answer = correct_reply(&run);
    answer["recommendation"]["supplier"] = json!("A");
    assert!(run_check(&run, &answer.to_string()).all_host_checks_passed);
    answer["recommendation"]["supplier"] = json!("B");
    assert_eq!(
        verdict_of(
            &run_check(&run, &answer.to_string()),
            "recommendation_consistent"
        ),
        "Rejected"
    );
    answer["recommendation"]["supplier"] = json!(null);
    answer["recommendation"]["status"] = json!("insufficient_information");
    assert_eq!(
        verdict_of(
            &run_check(&run, &answer.to_string()),
            "recommendation_consistent"
        ),
        "Rejected"
    );
}
