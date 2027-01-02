//! Rust op inventory checks against the Python check_inventory goldens. AuthorityEffect: None.
use serde_json::{json, Value};

#[test]
fn rust_checks_match_every_python_golden() {
    let fixture: Value =
        serde_json::from_str(include_str!("fixtures/op_inventory_goldens.json")).unwrap();
    let cases = fixture["cases"].as_array().unwrap();
    assert!(cases.len() >= 14);
    for case in cases {
        let payload = json!({
            "inventory_json": case["inventory_json"],
            "subcolour_order": case["subcolour_order"],
            "coarse": fixture["coarse"],
        });
        let got = omega_operads::op_inventory::check_request(&payload).unwrap();
        let mut flat: Vec<Value> = got["global"].as_array().unwrap().clone();
        for skill in got["skills"].as_array().unwrap() {
            flat.extend(skill.as_array().unwrap().iter().cloned());
        }
        assert_eq!(
            Value::Array(flat),
            case["expected"],
            "case {}",
            case["name"]
        );
    }
}
