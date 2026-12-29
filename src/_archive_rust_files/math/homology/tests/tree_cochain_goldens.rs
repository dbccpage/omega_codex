//! Replays tree-cochain goldens through the Rust port.
//! AuthorityEffect: None.
//!
//! Each case holds a host payload and the recorded answer, or a refusal. A
//! `KeyError` on a vertex maps to `VERTEX_UNKNOWN`; every `ValueError` message
//! must be reproduced exactly. The seven `multi` cases follow the edge-index
//! chord rule: a parallel copy of a tree edge is its own chord, so the chord
//! count equals the cycle rank. The other cases match the frozen Python answers.

use engine_homology::tree_cochain_wire::{answer, ACTIONS};
use serde_json::Value;

const GOLDENS: &str = include_str!("fixtures/pfp_tree_cochain_goldens.json");

#[test]
fn every_frozen_python_case_is_reproduced() {
    let file: Value = serde_json::from_str(GOLDENS).expect("golden file parses");
    let cases = file["cases"].as_array().expect("cases");
    assert!(cases.len() > 200, "golden census shrank to {}", cases.len());
    let mut failures = Vec::new();
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let action = case["action"].as_str().unwrap();
        assert!(ACTIONS.contains(&action), "{name}: unknown action {action}");
        let got = answer(action, &case["payload"]);
        match (&case["refusal"], got) {
            (Value::Null, Ok(value)) => {
                if value != case["expected"] {
                    failures.push(format!(
                        "{name}: answer differs\n got {value}\nwant {}",
                        case["expected"]
                    ));
                }
            }
            (Value::Null, Err(err)) => failures.push(format!("{name}: refused {err}")),
            (refusal, Ok(_)) => {
                failures.push(format!("{name}: answered, Python refused {refusal}"))
            }
            (refusal, Err(err)) => {
                let python = refusal["python_error"].as_str().unwrap();
                let message = refusal["message"].as_str().unwrap();
                let same = match python {
                    "KeyError" => {
                        err.code == "VERTEX_UNKNOWN" && message == format!("'{}'", err.message)
                    }
                    "ValueError" => err.message == message,
                    _ => false,
                };
                if !same {
                    failures.push(format!(
                        "{name}: refusal {err} vs Python {python}: {message}"
                    ));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {} cases differ:\n{}",
        failures.len(),
        cases.len(),
        failures.join("\n")
    );
}
