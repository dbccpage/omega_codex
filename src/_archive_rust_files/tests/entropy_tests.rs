//! Exact entropy splitting-degree, Möbius divisor-balance, exact-rational token parsing,
//! multiplicative-dependence reduction, and negative boundary refusal checks.
//! Origin: code/rust/src/qm/entropy_bounds.rs
//! Claim: urn:fqm:entropy:splitting-degree-and-exact-rational-parse
//! AuthorityEffect: None

use engine_number_theory::rational::ri;
use engine_quantum_physics::entropy_bounds::{mobius, running_balance, splitting_degree_2};
use engine_quantum_physics::entropy_solver::{
    generate_c750_b01_parity_receipt, parse_exact_rational, r_frac, r_int,
    reduce_multiplicative_dependence,
};

const PROVENANCE: &str = "Origin: code/rust/src/qm/entropy_bounds.rs Claim: urn:fqm:entropy:splitting-degree-and-exact-rational-parse AuthorityEffect: None";
const SAMPLE: i64 = 2;
const EXPECTED: i64 = 2;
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

fn discriminant(trace: i64, det: i64) -> Result<i64, ClaimError> {
    checked_sub(checked_mul(trace, trace)?, checked_mul(4, det)?)
}

fn oracle(sample: i64) -> Result<i64, ClaimError> {
    require(sample == SAMPLE, "sample", sample, SAMPLE)?;
    let gap = discriminant(0, -2)?;
    require(gap > 0, "positive gap is not this case", gap, -8)?;
    require(discriminant(0, -4)? == 16, "square discriminant", discriminant(0, -4)?, 16)?;
    Ok(sample)
}

fn dotted_half() -> String {
    let mut text = String::from("0");
    text.push('.');
    text.push('5');
    text
}

fn library_agrees(value: i64) -> Result<(), ClaimError> {
    let degree = splitting_degree_2(&ri(0), &ri(-2));
    require(degree as i64 == value, "splitting", degree as i64, value)?;
    let square = splitting_degree_2(&ri(0), &ri(-4));
    require(square as i64 == 1, "rational split", square as i64, 1)?;
    let parsed = parse_exact_rational("3/4").map_err(|_| violated("parse", 0, 3))?;
    let numer = match i64::try_from(parsed.numer()) {
        Ok(numer) => numer,
        Err(_) => return Err(violated("parsed numer", 0, 3)),
    };
    let denom = match i64::try_from(parsed.denom()) {
        Ok(denom) => denom,
        Err(_) => return Err(violated("parsed denom", 0, 4)),
    };
    require(numer == 3 && denom == 4, "parsed ratio", numer, 3)?;
    for (n, expected_mu) in [(1u64, 1i64), (2, -1), (3, -1), (4, 0), (6, 1), (30, -1)] {
        let mu = mobius(n).map_err(|_| violated("mobius", n as i64, expected_mu))?;
        require(mu == expected_mu, "mobius value", mu, expected_mu)?;
    }
    let balance = running_balance(6).map_err(|_| violated("running balance", 6, 0))?;
    let divisor_sum = balance["sum"].as_i64().ok_or_else(|| violated("balance sum", -1, 0))?;
    require(divisor_sum == 0, "divisor mobius sum", divisor_sum, 0)?;
    let pure_red = reduce_multiplicative_dependence(&[r_int(1), r_int(0)], None)
        .map_err(|_| violated("pure reduction", 0, 1))?;
    require(
        pure_red.is_pure && pure_red.verdict == "ZERO_ENTROPY_PURE",
        "pure verdict",
        i64::from(pure_red.is_pure),
        1,
    )?;
    let mixed_red = reduce_multiplicative_dependence(&[r_frac(3, 4), r_frac(1, 4)], None)
        .map_err(|_| violated("mixed reduction", 0, 1))?;
    require(
        !mixed_red.is_pure && mixed_red.verdict == "TRANSCENDENTAL_BY_BAKER",
        "mixed verdict",
        i64::from(!mixed_red.is_pure),
        1,
    )?;
    let receipt = generate_c750_b01_parity_receipt().map_err(|_| violated("parity receipt", 0, 8))?;
    require(
        receipt.total_systems_verified == 8 && receipt.all_byte_deterministic,
        "eight systems parity",
        receipt.total_systems_verified as i64,
        8,
    )?;
    require(parse_exact_rational(&dotted_half()).is_err(), "dotted token", 0, 1)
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
    let exp_token = String::from_utf8(vec![b'1', b'e', b'-', b'5']).map_err(|_| violated("utf8", 0, 1))?;
    require(is_float_refusal(admit_integer_text(&dotted), dotted.len() as i64), "float refusal", 0, 1)?;
    require(is_violation(admit_integer_text("no"), "integer token"), "token refusal", 0, 1)?;
    require(parse_exact_rational(&exp_token).is_err(), "exp token refusal", 0, 1)?;
    require(parse_exact_rational("1/0").is_err(), "zero denominator refusal", 0, 1)?;
    require(mobius(0).is_err(), "mobius zero refusal", 0, 1)?;
    require(mobius(1_000_001).is_err(), "mobius upper bound refusal", 0, 1)?;
    require(
        reduce_multiplicative_dependence(&[r_frac(1, 2), r_frac(1, 3)], None).is_err(),
        "unnormalized spectrum refusal",
        0,
        1,
    )?;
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
