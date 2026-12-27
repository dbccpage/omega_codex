//! Ported finite model, Cosmos control, and Lean replay vector tests.
//!
//! `AuthorityEffect: None`.

use aleph::fence::{exposed, Encoding, Refused, ALL_ENCODINGS, MIN_EXPOSURE};
use aleph::finite_models::{
    available, available_after_any_withdrawal, cells, collision, contains_b, cosmos_checks,
    extension_count, finite_checks_pass, glyph_count, length_view, mark_difference, memory_a,
    memory_b, partition_count, table_count, FiniteMark, HistoryEvent, TableMode, WolandGlyph,
    WordGlyph,
};
use aleph::AlephError;

#[test]
fn test_encoding_exposure_matches_finite_floor() {
    let expected = [
        (Encoding::FieldlessCarrier, 4usize),
        (Encoding::EmptyCarrier, 3),
        (Encoding::NumeralOne, 2),
        (Encoding::Singleton, 4),
        (Encoding::Terminal, 3),
        (Encoding::Totality, 2),
        (Encoding::Substance, 2),
        (Encoding::State, 2),
        (Encoding::UnityOfParts, 3),
        (Encoding::AlephMark, 4),
        (Encoding::TrivialRelation, 3),
        (Encoding::DirectedOnBool, 4),
    ];

    assert_eq!(ALL_ENCODINGS.len(), 12);
    for (enc, len) in expected {
        let items = exposed(enc);
        assert!(items.len() >= MIN_EXPOSURE);
        assert_eq!(items.len(), len);
    }
    assert_eq!(exposed(Encoding::NumeralOne).len(), MIN_EXPOSURE);
    assert_eq!(exposed(Encoding::Totality).len(), MIN_EXPOSURE);
    assert!(exposed(Encoding::NumeralOne).contains(&Refused::Number));
}

#[test]
fn test_cosmos_witnesses_preserve_report_and_demand_distinctions() {
    assert!(!mark_difference(FiniteMark::Lo, FiniteMark::Lo));
    assert_eq!(
        cosmos_checks(),
        vec![
            ("irreflexive mark difference", true),
            ("tolerance is not transitive", true),
            ("clean-parity memory collision", true),
            ("distinct memory originals", true),
            ("readmission vs permanent withdrawal", true),
            ("withdrawal shrinks inventory", true),
        ]
    );
    assert!(finite_checks_pass());

    let ma = memory_a();
    let mb = memory_b();
    assert_eq!(ma.report(), mb.report());
    assert_ne!(ma.values, mb.values);
    assert!(collision(|h| h.report(), |h| h.values.clone(), &ma, &mb));
}

#[test]
fn test_woland_history_distinguishes_last_event_from_any_withdrawal() {
    let history = vec![
        HistoryEvent::Admit {
            expression: String::new(),
        },
        HistoryEvent::Withdraw {
            expression: String::new(),
        },
        HistoryEvent::Admit {
            expression: String::new(),
        },
    ];
    assert!(available(&history, ""));
    assert!(!available_after_any_withdrawal(&history, ""));

    let shrunk = vec![
        HistoryEvent::Admit {
            expression: WolandGlyph::A.as_str().to_string(),
        },
        HistoryEvent::Withdraw {
            expression: WolandGlyph::A.as_str().to_string(),
        },
    ];
    assert_eq!(glyph_count(&shrunk), 0);
}

#[test]
fn test_word_length_collision_keeps_the_demand_separate() {
    let left = vec![WordGlyph::A];
    let right = vec![WordGlyph::B];
    assert_eq!(length_view(&left), length_view(&right));
    assert!(collision(|s| length_view(s), |s| contains_b(s), &left, &right));
}

#[test]
fn test_table_counts_match_lean_small_replay_vectors() {
    let cases = [
        (TableMode::All, [1u64, 14, 594]),
        (TableMode::Closed, [1, 4, 20]),
        (TableMode::Unit, [1, 6, 99]),
        (TableMode::Both, [1, 2, 3]),
        (TableMode::Upper, [1, 1, 2]),
        (TableMode::Base, [1, 2, 11]),
    ];
    for (mode, expected) in cases {
        let actual: Vec<u64> = (1..=3).map(|n| table_count(n, mode).unwrap()).collect();
        assert_eq!(actual, expected);
    }
}

#[test]
fn test_partition_and_extension_counts_match_lean_small_replay_vectors() {
    let parts: Vec<u64> = (1..=6).map(|n| partition_count(n).unwrap()).collect();
    assert_eq!(parts, vec![1, 2, 5, 15, 52, 203]);

    let ext_unmarked: Vec<u64> = (1..=4).map(|n| extension_count(n, false).unwrap()).collect();
    assert_eq!(ext_unmarked, vec![1, 2, 16, 768]);

    let ext_marked: Vec<u64> = (1..=4).map(|n| extension_count(n, true).unwrap()).collect();
    assert_eq!(ext_marked, vec![1, 1, 5, 168]);
}

#[test]
fn test_cells_uses_lean_triangle_order() {
    assert_eq!(
        cells(2),
        vec![(0, 0), (1, 1), (0, 1), (2, 2), (1, 2), (0, 2)]
    );
}

#[test]
fn test_out_of_range_replay_inputs_fail_closed() {
    assert!(matches!(
        table_count(9, TableMode::All),
        Err(AlephError::OutOfRange { .. })
    ));
    assert!(matches!(
        partition_count(12),
        Err(AlephError::OutOfRange { .. })
    ));
    assert!(matches!(
        extension_count(12, false),
        Err(AlephError::OutOfRange { .. })
    ));
}
