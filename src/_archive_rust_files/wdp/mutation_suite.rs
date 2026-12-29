//! A test suite read as a finite institution over a mutant carrier.
//!
//! Carrier point 0 is the original program `P0`; points `1..n` are its mutants.
//! A member is one test, a table `carrier -> {0 pass, 1 fail}`. classCount and
//! separation redundancy come from [`crate::institution::Institution`]; the ease
//! value is the exact least total price of tests whose union separates `P0`
//! from every killed mutant, solved by a dynamic program over subsets of the
//! killed mutants. Every number is VERIFIED_FINITE on exactly the carrier
//! supplied, never a claim about unseen mutants. AuthorityEffect: None.
use crate::institution::{Carrier, Institution, Presentation};
use serde::Deserialize;
use serde_json::{json, Value};

pub const REQUEST_SCHEMA: &str = "omega.wdp.mutation-suite-request.v1";
pub const RESPONSE_SCHEMA: &str = "omega.wdp.mutation-suite-analysis.v1";
/// Hard bound: the exact cover table has `2^MAX_KILLED` entries.
pub const MAX_KILLED: usize = engine_solvers::solver_weighted_set_cover::MAX_UNIVERSE_BITS;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    schema: String,
    test_ids: Vec<String>,
    columns: Vec<Vec<u64>>,
    prices: Vec<u64>,
    n_points: usize,
}

fn refuse(code: &str, detail: impl std::fmt::Display) -> String {
    format!("{code}: {detail}")
}

/// `num/den` in lowest terms, or `0` when the denominator is zero.
fn ratio(num: u64, den: u64) -> String {
    if den == 0 || num == 0 {
        return "0".into();
    }
    let g = engine_number_theory::rational::gcd_u64(num, den);
    if den / g == 1 {
        (num / g).to_string()
    } else {
        format!("{}/{}", num / g, den / g)
    }
}

fn validate(request: &Request) -> Result<(), String> {
    if request.schema != REQUEST_SCHEMA {
        return Err(refuse("SCHEMA_UNSUPPORTED", &request.schema));
    }
    if request.test_ids.len() != request.columns.len() {
        return Err(refuse("COLUMN_ARITY", "one column per test"));
    }
    if request.n_points == 0 {
        return Err(refuse("CARRIER_EMPTY", "point 0 is the original program"));
    }
    if request.columns.iter().any(|c| c.len() != request.n_points) {
        return Err(refuse(
            "COLUMN_LENGTH",
            "each column is aligned to the carrier",
        ));
    }
    if request.columns.iter().flatten().any(|v| *v > 1) {
        return Err(refuse("COLUMN_VALUE", "values are 0 (pass) or 1 (fail)"));
    }
    if request.columns.iter().any(|c| c[0] != 0) {
        return Err(refuse("BASELINE_FAILS", "every member passes the original"));
    }
    if request.prices.len() != request.columns.len() {
        return Err(refuse("PRICE_ARITY", "one price per test"));
    }
    if request.prices.contains(&0) {
        return Err(refuse("PRICE_NONPOSITIVE", "prices are positive integers"));
    }
    Ok(())
}

/// Exact least total price of members separating point 0 from every killed
/// point, with the first witness reached by the ascending-state program.
fn min_cover(
    columns: &[Vec<u64>],
    prices: &[u64],
    killed: &[usize],
) -> Result<(u64, Vec<usize>), String> {
    if killed.len() > MAX_KILLED {
        return Err(refuse(
            "CAP_OUT_OF_BOUNDS",
            "too many mutants for the exact cover",
        ));
    }
    if killed.is_empty() {
        return Ok((0, Vec::new()));
    }
    let masks: Vec<usize> = columns
        .iter()
        .map(|col| {
            killed
                .iter()
                .enumerate()
                .filter(|(_, &m)| col[m] != col[0])
                .fold(0usize, |mask, (bit, _)| mask | (1 << bit))
        })
        .collect();
    use engine_solvers::solver_weighted_set_cover::{minimum_cost_cover, CoverError};
    minimum_cost_cover(killed.len(), &masks, prices).map_err(|error| match error {
        CoverError::UniverseTooLarge => {
            refuse("CAP_OUT_OF_BOUNDS", "too many mutants for the exact cover")
        }
        CoverError::PriceOverflow => refuse("PRICE_OVERFLOW", "the suite price exceeds u64"),
        CoverError::Uncoverable => {
            refuse("COVER_UNREACHABLE", "killed mutant with no covering test")
        }
        _ => refuse("COVER_INPUT_INVALID", error),
    })
}

fn institution(columns: &[Vec<u64>], n_points: usize) -> Result<Institution, String> {
    let points = (0..n_points as u64).collect();
    let carrier = Carrier::new(points).map_err(|e| refuse("INSTITUTION_REFUSED", e))?;
    let members = columns
        .iter()
        .map(|c| Presentation::new(c.clone()))
        .collect();
    Institution::new(carrier, members).map_err(|e| refuse("INSTITUTION_REFUSED", e))
}

/// Analyse one suite over one carrier. Errors are `CODE: detail` strings.
pub fn analyse(payload: &Value) -> Result<Value, String> {
    let request: Request =
        serde_json::from_value(payload.clone()).map_err(|e| refuse("REQUEST_INVALID", e))?;
    validate(&request)?;
    let (columns, n) = (&request.columns, request.n_points);
    let whole = institution(columns, n)?;
    let total = whole.class_count();
    let mut redundancy = Vec::with_capacity(n - 1);
    for m in 1..n as u64 {
        redundancy.push(
            whole
                .redundancy(0, m)
                .map_err(|e| refuse("INSTITUTION_REFUSED", e))?,
        );
    }
    let killed: Vec<usize> = (1..n).filter(|&m| redundancy[m - 1] > 0).collect();
    let surviving: Vec<usize> = (1..n).filter(|&m| redundancy[m - 1] == 0).collect();
    let suite_price = request
        .prices
        .iter()
        .try_fold(0u64, |acc, p| acc.checked_add(*p))
        .ok_or_else(|| refuse("PRICE_OVERFLOW", "the suite price exceeds u64"))?;
    let (ease_cost, witness) = min_cover(columns, &request.prices, &killed)?;
    let mut without = Vec::with_capacity(columns.len());
    for position in 0..columns.len() {
        let rest = whole
            .without_members(&[position])
            .map_err(|e| refuse("INSTITUTION_REFUSED", e))?;
        without.push(rest.class_count());
    }
    let constant: Vec<usize> = columns
        .iter()
        .enumerate()
        .filter(|(_, c)| c.iter().all(|v| *v == c[0]))
        .map(|(i, _)| i)
        .collect();
    let neutral: Vec<usize> = (0..columns.len())
        .filter(|&i| without[i] == total)
        .collect();
    Ok(json!({
        "schema": RESPONSE_SCHEMA,
        "n_points": n,
        "class_count": total,
        "killed": killed,
        "surviving": surviving,
        "redundancy_by_mutant": redundancy,
        "ease_cost": ease_cost,
        "ease_witness": witness,
        "constant_members": constant,
        "removal_neutral_members": neutral,
        "class_count_without": without,
        "mutation_score": ratio(killed.len() as u64, (n - 1) as u64),
        "ease_ratio": ratio(ease_cost, suite_price),
        "status": "VERIFIED_FINITE",
        "authority_effect": "None",
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(columns: Value, prices: Value, n: usize) -> Value {
        let ids: Vec<String> = (0..columns.as_array().unwrap().len())
            .map(|i| format!("t{i}"))
            .collect();
        json!({"schema": REQUEST_SCHEMA, "test_ids": ids, "columns": columns, "prices": prices, "n_points": n})
    }

    #[test]
    fn the_hand_computed_suite() {
        let cols = json!([[0, 1, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0]]);
        let out = analyse(&request(cols, json!([1, 1, 1]), 4)).unwrap();
        assert_eq!(out["class_count"], json!(3));
        assert_eq!(out["killed"], json!([1, 2]));
        assert_eq!(out["surviving"], json!([3]));
        assert_eq!(out["redundancy_by_mutant"], json!([2, 1, 0]));
        assert_eq!(
            (out["ease_cost"].clone(), out["ease_witness"].clone()),
            (json!(1), json!([0]))
        );
        assert_eq!(out["class_count_without"], json!([2, 2, 3]));
        assert_eq!(out["removal_neutral_members"], json!([2]));
        assert_eq!(out["mutation_score"], json!("2/3"));
        assert_eq!(out["ease_ratio"], json!("1/3"));
    }

    #[test]
    fn declared_prices_steer_the_cover() {
        let cols = json!([[0, 1, 1], [0, 1, 0], [0, 0, 1]]);
        let out = analyse(&request(cols.clone(), json!([10, 1, 1]), 3)).unwrap();
        assert_eq!(
            (out["ease_cost"].clone(), out["ease_witness"].clone()),
            (json!(2), json!([1, 2]))
        );
        let out = analyse(&request(cols, json!([1, 1, 1]), 3)).unwrap();
        assert_eq!(
            (out["ease_cost"].clone(), out["ease_witness"].clone()),
            (json!(1), json!([0]))
        );
    }

    #[test]
    fn out_of_contract_input_is_refused_with_its_code() {
        let code = |r: Value| {
            analyse(&r)
                .unwrap_err()
                .split(':')
                .next()
                .unwrap()
                .to_owned()
        };
        assert_eq!(
            code(request(json!([[1, 0]]), json!([1]), 2)),
            "BASELINE_FAILS"
        );
        assert_eq!(
            code(request(json!([[0, 2]]), json!([1]), 2)),
            "COLUMN_VALUE"
        );
        assert_eq!(
            code(request(json!([[0, 1, 1]]), json!([1]), 2)),
            "COLUMN_LENGTH"
        );
        assert_eq!(
            code(request(json!([[0, 1]]), json!([0]), 2)),
            "PRICE_NONPOSITIVE"
        );
        assert_eq!(
            code(request(json!([[0, 1]]), json!([1, 1]), 2)),
            "PRICE_ARITY"
        );
        let mut arity = request(json!([[0, 1]]), json!([1]), 2);
        arity["test_ids"] = json!(["a", "b"]);
        assert_eq!(code(arity), "COLUMN_ARITY");
    }
}

#[cfg(test)]
mod gcd_math_ownership {
    use super::*;

    #[test]
    fn ratio_spelling_keeps_zero_convention_and_full_native_range() {
        for (n, d, expected) in [
            (0, 0, "0"),
            (u64::MAX, 0, "0"),
            (0, u64::MAX, "0"),
            (u64::MAX, u64::MAX, "1"),
            (u64::MAX, u64::MAX / 3, "3"),
            (
                u64::MAX - 1,
                u64::MAX,
                "18446744073709551614/18446744073709551615",
            ),
            (6, 9, "2/3"),
            (4, 2, "2"),
        ] {
            assert_eq!(ratio(n, d), expected);
        }
    }

    #[test]
    fn analysis_json_keeps_large_price_and_empty_suite_ratios() {
        let request = json!({
            "schema": REQUEST_SCHEMA,
            "test_ids": ["t0", "t1"],
            "columns": [[0, 1], [0, 0]],
            "prices": [1, u64::MAX - 2],
            "n_points": 2,
        });
        let out = analyse(&request).unwrap();
        assert_eq!(out["mutation_score"], "1");
        assert_eq!(out["ease_ratio"], "1/18446744073709551614");
        assert_eq!(out["ease_cost"], 1);
        assert_eq!(out["ease_witness"], json!([0]));
        assert_eq!(out["status"], "VERIFIED_FINITE");
        assert_eq!(out["authority_effect"], "None");
        let empty = analyse(&json!({
            "schema": REQUEST_SCHEMA, "test_ids": [], "columns": [], "prices": [], "n_points": 1,
        }))
        .unwrap();
        assert_eq!(empty["mutation_score"], "0");
        assert_eq!(empty["ease_ratio"], "0");
        assert_eq!(empty["ease_cost"], 0);
        assert_eq!(empty["ease_witness"], json!([]));
    }
}

#[cfg(test)]
mod cover_math_ownership {
    use super::*;

    fn request(columns: Value, prices: Value, n: usize) -> Value {
        let ids: Vec<String> = (0..columns.as_array().unwrap().len())
            .map(|i| format!("t{i}"))
            .collect();
        json!({"schema": REQUEST_SCHEMA, "test_ids": ids, "columns": columns, "prices": prices, "n_points": n})
    }

    #[test]
    fn large_legal_price_and_stable_witness_reach_public_json() {
        let out = analyse(&request(json!([[0, 1]]), json!([u64::MAX - 1]), 2)).unwrap();
        assert_eq!(out["ease_cost"], json!(u64::MAX - 1));
        assert_eq!(out["ease_witness"], json!([0]));
        assert_eq!(out["ease_ratio"], "1");
        assert_eq!(out["mutation_score"], "1");
        assert_eq!(out["status"], "VERIFIED_FINITE");
        assert_eq!(out["authority_effect"], "None");
        let tie = analyse(&request(
            json!([[0, 1, 0], [0, 0, 1], [0, 1, 1]]),
            json!([1, 1, 2]),
            3,
        ))
        .unwrap();
        assert_eq!(tie["ease_cost"], 2);
        assert_eq!(tie["ease_witness"], json!([2]));
        assert_eq!(tie["ease_ratio"], "1/2");
    }

    #[test]
    fn price_and_capacity_refusals_keep_their_boundaries() {
        let overflow = "PRICE_OVERFLOW: the suite price exceeds u64";
        assert_eq!(
            analyse(&request(json!([[0, 1]]), json!([u64::MAX]), 2)),
            Err(overflow.into())
        );
        assert_eq!(
            analyse(&request(json!([[0, 1], [0, 0]]), json!([u64::MAX, 1]), 2)),
            Err(overflow.into())
        );
        let no_kills = analyse(&request(json!([[0, 0]]), json!([u64::MAX]), 2)).unwrap();
        assert_eq!(no_kills["ease_cost"], 0);
        assert_eq!(no_kills["ease_witness"], json!([]));
        assert_eq!(no_kills["ease_ratio"], "0");
        let mut column = vec![1u64; 22];
        column[0] = 0;
        assert_eq!(
            analyse(&request(json!([column]), json!([1]), 22)),
            Err("CAP_OUT_OF_BOUNDS: too many mutants for the exact cover".into())
        );
    }
}
