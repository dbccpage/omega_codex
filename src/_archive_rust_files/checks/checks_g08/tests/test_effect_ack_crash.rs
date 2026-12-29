//! Finite check of a recovery decision after an unacknowledged non-idempotent effect.

#[derive(Clone, Copy)]
enum Retry {
    Hold,
    Run,
}

fn count_after(previous: u8, decision: Retry) -> u8 {
    previous + u8::from(matches!(decision, Retry::Run))
}

#[test]
fn equal_recovery_evidence_precludes_exactly_once_for_both_cuts() {
    let durable_pin_and_journal = [b"intent-only".as_slice(); 2];
    assert_eq!(durable_pin_and_journal[0], durable_pin_and_journal[1]);
    let outcomes = [Retry::Hold, Retry::Run]
        .map(|decision| [0, 1].map(|completed| count_after(completed, decision)));

    assert_eq!(outcomes, [[0, 1], [1, 2]]);
    assert!(!outcomes.contains(&[1, 1]));
}

#[test]
fn trustworthy_readback_supplies_the_missing_choice() {
    for happened in [false, true] {
        let decision = if happened { Retry::Hold } else { Retry::Run };
        assert_eq!(count_after(u8::from(happened), decision), 1);
    }
}
