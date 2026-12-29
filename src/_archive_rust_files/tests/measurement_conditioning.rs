//! Selective sector probability, conditioning renormalization, diagonal Lüders parity,
//! and null-sector / malformed-input refusal checks.
//! Origin: code/rust/src/qm/campaigns/sector_conditioning.rs
//! Claim: urn:fqm:sector-conditioning:half-mass-sector-probability
//! AuthorityEffect: None

use engine_number_theory::rational::{checked_positive_gcd_i64, PositiveGcdError};
use engine_number_theory::rational::{ri, rq};
use engine_quantum_physics::sector_conditioning::{luders_update, sector_projector, ConditioningError};
use engine_quantum_physics::campaigns::residual_density::ResidualLedger;
use engine_quantum_physics::campaigns::sector_conditioning::{condition, sector_probability};

const PROVENANCE: &str = "Origin: code/rust/src/qm/campaigns/sector_conditioning.rs Claim: urn:fqm:sector-conditioning:half-mass-sector-probability AuthorityEffect: None";
const SAMPLE: i64 = 1;
const EXPECTED: i64 = 1;
const RECORDED_MUTATION_KILLS: i64 = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
enum ClaimError {
    Violated { invariant: &'static str, got: i64, expected: i64 },
    FloatRefused { token_len: i64 },
}

fn violated(invariant: &'static str, got: i64, expected: i64) -> ClaimError {
    ClaimError::Violated { invariant, got, expected }
}

fn require(cond: bool, invariant: &'static str, got: i64, expected: i64) -> Result<(), ClaimError> {
    if cond { Ok(()) } else { Err(violated(invariant, got, expected)) }
}

fn checked_add(left: i64, right: i64) -> Result<i64, ClaimError> {
    left.checked_add(right).ok_or_else(|| violated("add", left, right))
}

fn checked_sub(left: i64, right: i64) -> Result<i64, ClaimError> {
    left.checked_sub(right).ok_or_else(|| violated("sub", left, right))
}

fn checked_mul(left: i64, right: i64) -> Result<i64, ClaimError> {
    left.checked_mul(right).ok_or_else(|| violated("mul", left, right))
}

fn checked_rem(left: i64, right: i64) -> Result<i64, ClaimError> {
    left.checked_rem(right).ok_or_else(|| violated("rem", left, right))
}

impl From<PositiveGcdError> for ClaimError {
    fn from(error: PositiveGcdError) -> Self {
        match error {
            PositiveGcdError::SignOverflow { value } => violated("gcd sign", value, 0),
            PositiveGcdError::BothZero => violated("gcd", 0, 1),
        }
    }
}

fn dotted_token() -> String {
    let mut text = String::from("2");
    text.push('.');
    text.push('5');
    text
}

fn admit_integer_text(text: &str) -> Result<i64, ClaimError> {
    let mut refused = false;
    for byte in text.bytes() {
        if byte == b'.' || byte == b'e' || byte == b'E' {
            refused = true;
        }
    }
    if refused {
        return Err(ClaimError::FloatRefused { token_len: text.len() as i64 });
    }
    text.parse::<i64>().map_err(|_| violated("integer token", text.len() as i64, 0))
}

fn is_float_refusal(result: Result<i64, ClaimError>, token_len: i64) -> bool {
    match result {
        Err(ClaimError::FloatRefused { token_len: got }) => got == token_len,
        _ => false,
    }
}

fn is_violation(result: Result<i64, ClaimError>, invariant: &str) -> bool {
    match result {
        Err(ClaimError::Violated { invariant: got, .. }) => got == invariant,
        _ => false,
    }
}

fn provenance_holds() -> Result<(), ClaimError> {
    let text = PROVENANCE;
    require(text.contains("Origin: "), "origin header", 0, 1)?;
    require(text.contains("Claim: "), "claim header", 0, 1)?;
    require(text.contains("AuthorityEffect: None"), "authority header", 0, 1)
}

fn mutated(kind: i64, sample: i64) -> Result<i64, ClaimError> {
    let value = oracle(sample)?;
    if kind == 0 {
        return checked_add(value, 1);
    }
    if kind == 1 {
        return checked_sub(value, 1);
    }
    if kind == 2 {
        return checked_mul(value, 2);
    }
    if kind == 3 {
        return checked_sub(0, value);
    }
    Err(violated("mutant kind", kind, 3))
}

fn executed_kill_count(sample: i64) -> Result<i64, ClaimError> {
    let expected = oracle(sample)?;
    let mut killed = 0i64;
    let mut kind = 0i64;
    while kind < 4 {
        let changed = mutated(kind, sample)?;
        if changed != expected {
            killed = checked_add(killed, 1)?;
        }
        kind = checked_add(kind, 1)?;
    }
    Ok(killed)
}

fn kills_match_record(sample: i64) -> Result<(), ClaimError> {
    let killed = executed_kill_count(sample)?;
    require(killed == RECORDED_MUTATION_KILLS, "mutation kills", killed, RECORDED_MUTATION_KILLS)
}

fn sector_numer(inside: i64, total: i64) -> Result<i64, ClaimError> {
    let divisor = checked_positive_gcd_i64(inside, total)?;
    require(total / divisor == 2, "sector denom", total / divisor, 2)?;
    Ok(inside / divisor)
}

fn oracle(sample: i64) -> Result<i64, ClaimError> {
    require(sample == SAMPLE, "sample", sample, SAMPLE)?;
    sector_numer(sample, checked_add(sample, sample)?)
}

fn library_agrees(value: i64) -> Result<(), ClaimError> {
    let ledger = ResidualLedger::new(vec![ri(1), ri(1)]).map_err(|_| violated("ledger", 0, value))?;
    let probability = sector_probability(&ledger, &[true, false]).map_err(|_| violated("sector", 0, value))?;
    require(probability == rq(value, 2), "sector probability", value, 1)?;
    let empty_prob = sector_probability(&ledger, &[false, false]).map_err(|_| violated("empty prob", 1, 0))?;
    require(empty_prob == ri(0), "empty sector probability is zero", 1, 0)?;
    let full_prob = sector_probability(&ledger, &[true, true]).map_err(|_| violated("full prob", 0, 1))?;
    require(full_prob == ri(1), "full sector probability is one", 0, 1)?;
    require(
        condition(&ledger, &[false, false]) == Err(ConditioningError::NullSector),
        "empty sector conditioning refused",
        0,
        1,
    )?;

    let ledger3 = ResidualLedger::new(vec![ri(3), ri(1), ri(2)]).map_err(|_| violated("ledger3", 0, 3))?;
    let sector = [true, true, false];
    let after = condition(&ledger3, &sector).map_err(|_| violated("condition3", 0, 1))?;
    require(after.masses() == [rq(3, 4), rq(1, 4), ri(0)], "conditioned masses", 0, 1)?;
    require(
        condition(&after, &sector).map_err(|_| violated("idempotent", 0, 1))? == after,
        "conditioning idempotence",
        0,
        1,
    )?;
    require(
        sector_probability(&after, &sector).map_err(|_| violated("post prob", 0, 1))? == ri(1),
        "post-conditioning sector probability",
        0,
        1,
    )?;
    let luders = luders_update(
        &ledger3.diagonal_density(),
        &sector_projector(&sector).map_err(|_| violated("projector", 0, 1))?,
    )
    .map_err(|_| violated("luders", 0, 1))?;
    require(luders == after.diagonal_density(), "diagonal luders agreement", 0, 1)
}


fn discharge() -> Result<i64, ClaimError> {
    provenance_holds()?;
    let value = oracle(SAMPLE)?;
    require(value == EXPECTED, "certificate", value, EXPECTED)?;
    library_agrees(value)?;
    kills_match_record(SAMPLE)?;
    Ok(value)
}

fn negative_cases() -> Result<(), ClaimError> {
    let dotted = dotted_token();
    require(is_float_refusal(admit_integer_text(&dotted), dotted.len() as i64), "float refusal", 0, 1)?;
    require(is_violation(admit_integer_text("no"), "integer token"), "token refusal", 0, 1)?;
    let ledger = ResidualLedger::new(vec![ri(1), ri(1)]).map_err(|_| violated("ledger", 0, 1))?;
    require(
        condition(&ledger, &[false, false]) == Err(ConditioningError::NullSector),
        "null sector refusal",
        0,
        1,
    )?;
    let zero_first = ResidualLedger::new(vec![ri(0), ri(1)]).map_err(|_| violated("zero_first", 0, 1))?;
    require(
        condition(&zero_first, &[true, false]) == Err(ConditioningError::NullSector),
        "zero weight sector refusal",
        0,
        1,
    )?;
    require(
        sector_probability(&ledger, &[true]) == Err(ConditioningError::SectorLength { expected: 2, actual: 1 }),
        "sector length probability refusal",
        0,
        1,
    )?;
    require(
        condition(&ledger, &[true]) == Err(ConditioningError::SectorLength { expected: 2, actual: 1 }),
        "sector length condition refusal",
        0,
        1,
    )?;
    require(ResidualLedger::new(vec![]).is_err(), "empty ledger refusal", 0, 1)?;
    require(ResidualLedger::new(vec![ri(0), ri(0)]).is_err(), "zero total ledger refusal", 0, 1)?;
    require(ResidualLedger::new(vec![ri(-1), ri(1)]).is_err(), "negative mass refusal", 0, 1)?;
    require(is_violation(checked_add(i64::MAX, 1), "add"), "add overflow", 0, 1)?;
    require(is_violation(mutated(9, SAMPLE), "mutant kind"), "mutant kind", 0, 1)
}

#[test]
fn unit_certificate() -> Result<(), ClaimError> {
    let value = oracle(SAMPLE)?;
    require(value == EXPECTED, "unit", value, EXPECTED)
}

#[test]
fn integration_library() -> Result<(), ClaimError> {
    library_agrees(oracle(SAMPLE)?)
}

#[test]
fn e2e_discharge() -> Result<(), ClaimError> {
    let value = discharge()?;
    require(value == EXPECTED, "e2e", value, EXPECTED)
}

#[test]
fn negative_refusals() -> Result<(), ClaimError> {
    negative_cases()
}

#[test]
fn canonical_gcd_refusals_preserve_claim_payloads() {
    for (left, right, expected) in [
        (i64::MIN, 1, violated("gcd sign", i64::MIN, 0)),
        (1, i64::MIN, violated("gcd sign", i64::MIN, 0)),
        (0, 0, violated("gcd", 0, 1)),
    ] {
        assert_eq!(
            checked_positive_gcd_i64(left, right).map_err(ClaimError::from),
            Err(expected)
        );
    }
}
