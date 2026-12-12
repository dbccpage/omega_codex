//! Ported v010 tests, run against the v010 compatibility profile.
use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};
fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V010, cmd, body)
}

#[test]
fn distinct_neighbors_and_separated_repeats_survive() {
    for (input, expected) in [
        (json!(["A", "A"]), json!(["A"])),
        (json!(["A", "A", "A"]), json!(["A"])),
        (json!(["A", "A", "B"]), json!(["A", "B"])),
        (json!(["A", "B"]), json!(["A", "B"])),
        (json!(["A", "B", "A"]), json!(["A", "B", "A"])),
        (json!(["é", "e\u{301}"]), json!(["é", "e\u{301}"])),
    ] {
        let got = dispatch("collapse", &input).unwrap();
        assert_eq!(got["row"]["labels"], expected);
        assert_eq!(got["historical_rows_updated"], false);
    }
}

#[test]
fn every_word_through_length_seven_keeps_one_label_per_adjacent_run() {
    let alphabet = ["A", "B", "C"];
    for length in 1..=7 {
        for mut k in 0..3usize.pow(length) {
            let mut labels = Vec::new();
            for _ in 0..length {
                labels.push(alphabet[k % 3]);
                k /= 3;
            }
            let expected: Vec<_> = (0..labels.len())
                .filter(|&i| i == 0 || labels[i - 1] != labels[i])
                .map(|i| labels[i])
                .collect();
            let result = dispatch("collapse", &json!(labels)).unwrap();
            assert_eq!(result["row"]["labels"], json!(expected));
            let again = dispatch("collapse", &result["row"]["labels"]).unwrap();
            assert_eq!(again, result);
        }
    }
}

#[test]
fn malformed_tail_never_yields_a_partial_row() {
    for bad in [
        json!([]),
        json!(["A", ""]),
        json!(["A", false]),
        json!(["A", 0.0]),
        json!({"op":"labels","labels":["A"]}),
    ] {
        assert!(dispatch("collapse", &bad).is_err());
    }
}
