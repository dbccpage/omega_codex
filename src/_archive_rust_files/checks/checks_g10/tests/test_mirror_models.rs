//! Semantic checks of the two-model mirror slice. Ported from `tests/test_mirror_models.py`.

use checks_g10::mirror_models::{enumerate_case, identity_answer, observe, referents, report, DecodingTable};

#[test]
fn shared_presentations_do_not_fix_referent_count() {
    assert_eq!(referents("one_referent"), Ok((0, 0)));
    assert_eq!(referents("two_referents"), Ok((0, 1)));
    assert_eq!(identity_answer("one_referent"), Ok(true));
    assert_eq!(identity_answer("two_referents"), Ok(false));
}

#[test]
fn full_accessible_tables_are_identical() {
    let expected = [false, true, true, false];
    assert_eq!(observe("one_referent"), Ok(expected));
    assert_eq!(observe("two_referents"), Ok(expected));
}

#[test]
fn no_base_decoder_answers_both_models() {
    assert_eq!(
        enumerate_case().unwrap().base_interface,
        DecodingTable { reachable_values: 1, decoders_examined: 2, correct_decoders: 0 }
    );
}

#[test]
fn all_boolean_extra_channels() {
    let rows = enumerate_case().unwrap().boolean_completions;
    assert_eq!(
        rows.iter().map(|r| r.extra_values).collect::<Vec<_>>(),
        [[false, false], [false, true], [true, false], [true, true]]
    );
    assert_eq!(rows.iter().map(|r| r.table.correct_decoders).collect::<Vec<_>>(), [0, 1, 1, 0]);
    assert_eq!(rows.iter().map(|r| r.table.decoders_examined).collect::<Vec<_>>(), [2, 4, 4, 2]);
}

#[test]
fn invalid_model_is_not_silently_interpreted() {
    assert_eq!(observe("unadmitted_model"), Err("Unknown model".to_string()));
}

/// The printed report has the top-level keys in the declared order.
#[test]
fn report_layout() {
    let text = report().unwrap().dumps_indent2();
    let order: Vec<usize> = ["\"models\"", "\"base_interface\"", "\"boolean_completions\"", "\"scope\""]
        .iter()
        .map(|k| text.find(k).unwrap())
        .collect();
    assert!(order.windows(2).all(|w| w[0] < w[1]));
}
