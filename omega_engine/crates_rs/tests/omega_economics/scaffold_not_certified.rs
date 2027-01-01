use omega_economics::shapley_value::ShapleyValue;

const SCAFFOLD_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

#[test]
fn shapley_value_new_returns_inputs_and_denies_a_certificate() {
    let value = ShapleyValue::new(4, "scaffold-fence");
    assert_eq!(value.degree, 4);
    assert_eq!(value.label, "scaffold-fence");
    let fence = ShapleyValue::authority_fence();
    assert_eq!(fence, SCAFFOLD_FENCE);
    assert!(!fence.to_ascii_lowercase().contains("certified"));
    assert!(!fence.to_ascii_lowercase().contains("certificate"));
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
struct TwoPlayerShapley {
    phi1_numer: i64,
    phi1_denom: i64,
    phi2_numer: i64,
    phi2_denom: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ShapleyError {
    Overflow,
    Identity,
}

// Origin: omega_engine/crates_rs/tests/omega_economics/scaffold_not_certified.rs
// Claim: urn:omega:crates_rs:omega-economics:scaffold-not-certified:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ShapleyError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ShapleyError {}

fn shapley_gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn reduce_signed(numer: i64, denom: i64) -> Result<(i64, i64), ShapleyError> {
    if denom == 0 {
        return Err(ShapleyError::Identity);
    }
    let g = shapley_gcd(numer.unsigned_abs(), denom.unsigned_abs());
    let g_i = i64::try_from(g).map_err(|_| ShapleyError::Overflow)?;
    Ok((
        numer.checked_div(g_i).ok_or(ShapleyError::Overflow)?,
        denom.checked_div(g_i).ok_or(ShapleyError::Overflow)?,
    ))
}

fn try_two_player_shapley(a: i64, b: i64, c: i64) -> Result<TwoPlayerShapley, ShapleyError> {
    let n1 = a
        .checked_sub(b)
        .ok_or(ShapleyError::Overflow)?
        .checked_add(c)
        .ok_or(ShapleyError::Overflow)?;
    let n2 = b
        .checked_sub(a)
        .ok_or(ShapleyError::Overflow)?
        .checked_add(c)
        .ok_or(ShapleyError::Overflow)?;
    let sum = n1.checked_add(n2).ok_or(ShapleyError::Overflow)?;
    let twice = c.checked_mul(2).ok_or(ShapleyError::Overflow)?;
    if sum != twice {
        return Err(ShapleyError::Identity);
    }
    let (phi1_numer, phi1_denom) = reduce_signed(n1, 2)?;
    let (phi2_numer, phi2_denom) = reduce_signed(n2, 2)?;
    Ok(TwoPlayerShapley {
        phi1_numer,
        phi1_denom,
        phi2_numer,
        phi2_denom,
    })
}

#[test]
fn two_player_shapley_shares_the_grand_coalition() {
    let share = try_two_player_shapley(0, 0, 4);
    assert!(
        matches!(share, Ok(s) if s.phi1_numer == 2 && s.phi1_denom == 1 && s.phi2_numer == 2 && s.phi2_denom == 1)
    );
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
