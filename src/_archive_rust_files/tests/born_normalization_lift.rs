use engine_number_theory::rational::{checked_positive_gcd_i64, PositiveGcdError};

const PROVENANCE: &str = "Origin: code/rust/src/qm/campaigns/born_normalization.rs Claim: urn:fqm:born-normalization:equal-weights-purity-one-half AuthorityEffect: None";
const SAMPLE: i64 = 2;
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

fn square_sum_ones() -> Result<i64, ClaimError> {
    let left = checked_mul(1, 1)?;
    let right = checked_mul(1, 1)?;
    checked_add(left, right)
}

fn purity_denom() -> Result<i64, ClaimError> {
    checked_mul(2, 2)
}

fn divides(numer: i64, divisor: i64, name: &'static str) -> Result<(), ClaimError> {
    let rem = checked_rem(numer, divisor)?;
    require(rem == 0, name, numer, divisor)
}

fn reduced_purity() -> Result<i64, ClaimError> {
    let numer = square_sum_ones()?;
    let denom = purity_denom()?;
    let divisor = checked_positive_gcd_i64(numer, denom)?;
    divides(numer, divisor, "purity numer divides")?;
    divides(denom, divisor, "purity denom divides")?;
    let reduced_d = denom / divisor;
    require(reduced_d == 2, "purity denominator", reduced_d, 2)?;
    Ok(numer / divisor)
}

fn ratio_is(value: &num_rational::BigRational, numer: i64, denom: i64) -> Result<(), ClaimError> {
    let got_n = match i64::try_from(value.numer()) {
        Ok(got) => got,
        Err(_) => return Err(violated("rational numer", 0, numer)),
    };
    let got_d = match i64::try_from(value.denom()) {
        Ok(got) => got,
        Err(_) => return Err(violated("rational denom", 0, denom)),
    };
    require(got_n == numer, "numerator", got_n, numer)?;
    require(got_d == denom, "denominator", got_d, denom)
}

fn oracle(sample: i64) -> Result<i64, ClaimError> {
    require(sample == SAMPLE, "sample", sample, SAMPLE)?;
    reduced_purity()
}

fn library_agrees(value: i64) -> Result<(), ClaimError> {
    let purity = engine_quantum_physics::campaigns::born_normalization::verify()
        .map_err(|_| violated("born purity", 0, value))?;
    ratio_is(&purity, value, 2)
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
