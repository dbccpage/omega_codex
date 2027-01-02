//! Rust compose against the Python compose goldens. AuthorityEffect: None.
use serde_json::Value;

#[test]
fn rust_compose_matches_every_python_golden() {
    let raw = include_str!("fixtures/compose_goldens.json");
    let fixture: Value = serde_json::from_str(raw).unwrap();
    let cases = fixture["cases"].as_array().unwrap();
    assert!(cases.len() > 300);
    for case in cases {
        let inventory = fixture["inventories"][case["inventory"].as_str().unwrap()]
            .as_str()
            .unwrap();
        let inputs: Vec<String> = case["inputs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap().to_owned())
            .collect();
        let got = omega_operads::compose::compose(
            inventory,
            &inputs,
            case["goal"].as_str().unwrap(),
            &case["max_ops"],
            case["bound_only"].as_bool().unwrap(),
        )
        .unwrap();
        assert_eq!(got, case["expected"], "case {case}");
    }
}
