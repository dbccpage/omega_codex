//! W-003 contract on `dispatch_profile(Profile::V003, ...)`.
//! AuthorityEffect: None. The v003 command is `tape`.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

const ALPHABET: [&str; 8] = ["E", "R", "C", "I", "Λ", "D", "M", "T"];
const EIGHT_TAPE_ID: &str =
    "op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f";

fn v003(cmd: &str, body: Value) -> Result<Value, String> {
    dispatch_profile(Profile::V003, cmd, &body)
}

fn mine(letters: Value) -> Result<Value, String> {
    v003("tape", json!({"op": "mine", "letters": letters}))
}

fn assert_no_tape_id(err: &str) {
    assert!(
        err.contains("operad_id_emitted=false"),
        "refusal did not record that no id was emitted: {err}"
    );
    assert!(
        !err.contains("op_"),
        "refusal made a tape id: {err}"
    );
}

#[test]
fn v003_command_is_tape_and_authority_effect_stays_none() {
    let recorded = v003("tape", json!({"op": "leave_recorded"})).expect("tape");
    assert_eq!(recorded["ok"], json!(true));
    assert_eq!(recorded["authority_effect"], json!("None"));
    assert!(recorded["authorized_by"].is_null());

    let wired = v003("tape", json!(null)).expect_err("tape body");
    assert_eq!(wired, "body must be an object");

    for cmd in [
        "Tape",
        "validate",
        "canon",
        "mine-operads",
        "screen",
        "receipt",
        "budget",
        "quarantine",
        "genome",
        "lean",
        "symbol",
        "roster",
        "tower",
        "collapse",
        "catalog",
    ] {
        assert_eq!(
            v003(cmd, json!({"op": "leave_recorded"})).expect_err(cmd),
            format!("unknown command: {cmd}")
        );
    }
}

#[test]
fn eight_letter_alphabet_is_accepted_and_lambda_is_stored_as_the_glyph() {
    let mined = mine(json!(ALPHABET)).expect("alphabet");
    assert_eq!(mined["ok"], json!(true));
    assert_eq!(mined["authority_effect"], json!("None"));
    assert!(mined["authorized_by"].is_null());
    assert_eq!(mined["tape"], json!(ALPHABET));
    assert_eq!(mined["tape_id"], json!(EIGHT_TAPE_ID));
    assert_eq!(mined["letters"][4]["input"], json!("Λ"));
    assert_eq!(mined["letters"][4]["glyph"], json!("Λ"));
    assert_eq!(mined["letters"][4]["python_closed_tape_token"], json!("Lambda"));
    assert_eq!(mined["spelling"]["v003_glyph"], json!("Λ"));
    assert_eq!(mined["spelling"]["machine_py_token"], json!("Lambda"));

    let alias = mine(json!(["E", "R", "C", "I", "Lambda", "D", "M", "T"])).expect("lambda alias");
    assert_eq!(alias["authority_effect"], json!("None"));
    assert!(alias["authorized_by"].is_null());
    assert_eq!(alias["tape"], json!(ALPHABET));
    assert_eq!(alias["tape_id"], json!(EIGHT_TAPE_ID));
    assert_eq!(alias["letters"][4]["input"], json!("Lambda"));
    assert_eq!(alias["letters"][4]["glyph"], json!("Λ"));

    for letter in ALPHABET {
        let one = mine(json!([letter])).expect(letter);
        assert_eq!(one["authority_effect"], json!("None"));
        assert_eq!(one["tape"], json!([letter]));
        let tape_id = one["tape_id"].as_str().expect("tape_id");
        assert!(tape_id.starts_with("op_"), "{letter}: {tape_id}");
        assert_eq!(tape_id.len(), 67, "{letter}");
    }
}

#[test]
fn cp_stage_seat_and_gate_are_refused_before_a_tape_id() {
    let cases = [
        (
            json!(["CP"]),
            "MOTIF_CP_BEFORE_MINING operad_id_emitted=false",
        ),
        (
            json!(["E", "CP", "T"]),
            "MOTIF_CP_BEFORE_MINING operad_id_emitted=false",
        ),
        (
            json!(["Z", "CP"]),
            "MOTIF_CP_BEFORE_MINING operad_id_emitted=false",
        ),
        (
            json!(["INTAKE"]),
            "NOT_TAPE_V001_STAGE token=INTAKE operad_id_emitted=false",
        ),
        (
            json!(["PROPOSE"]),
            "NOT_TAPE_V001_STAGE token=PROPOSE operad_id_emitted=false",
        ),
        (
            json!(["CHECK"]),
            "NOT_TAPE_V001_STAGE token=CHECK operad_id_emitted=false",
        ),
        (
            json!(["Construct"]),
            "NOT_TAPE_PROTOCOL_SEAT token=Construct operad_id_emitted=false",
        ),
        (
            json!(["PFP-01-HELLA"]),
            "NOT_TAPE_PFP_GATE token=PFP-01-HELLA operad_id_emitted=false",
        ),
    ];
    for (letters, expected) in cases {
        let err = mine(letters).expect_err("refusal");
        assert_eq!(err, expected);
        assert_no_tape_id(&err);
    }

    let separate = mine(json!(["C", "P"])).expect_err("P is not CP");
    assert_eq!(
        separate,
        "CLOSED_ALPHABET token=P operad_id_emitted=false"
    );
    assert!(!separate.contains("MOTIF_CP"));
    assert_no_tape_id(&separate);

    let ninth = mine(json!(["Z"])).expect_err("ninth letter");
    assert_eq!(ninth, "CLOSED_ALPHABET token=Z operad_id_emitted=false");
    assert_no_tape_id(&ninth);
}
