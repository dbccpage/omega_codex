//! Meron involutive cancellation normal form (MIC-NF) over exact rationals.
//! AuthorityEffect: None.
//!
//! Checks the involution law, fixed-point freedom, sign reversal, weight
//! preservation and non-negative survivors. A malformed declaration is a
//! refusal with the retired Python `ValueError` text.

use super::pyrepr::{str_repr, value_repr, value_str};
use super::{Outcome, Refusal};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MicnfResult {
    pub terminal: &'static str,
    pub pairs: Vec<(String, String)>,
    pub survivors: Vec<String>,
    pub signed_sum: BigRational,
    pub survivor_sum: BigRational,
}

fn invalid(message: String) -> Refusal {
    Refusal::new("MICNF_INVALID", message)
}

fn refused(terminal: &'static str) -> MicnfResult {
    MicnfResult {
        terminal,
        pairs: vec![],
        survivors: vec![],
        signed_sum: BigRational::zero(),
        survivor_sum: BigRational::zero(),
    }
}

/// Parse an exact rational: an integer, `p/q`, or a finite decimal string.
pub fn parse_rational(value: &Value) -> Option<BigRational> {
    if let Some(i) = value.as_i64() {
        return Some(BigRational::from_integer(BigInt::from(i)));
    }
    if value.is_number() {
        let text = value.to_string();
        if text.contains(['.', 'e', 'E']) {
            return None;
        }
        return text.parse::<BigInt>().ok().map(BigRational::from_integer);
    }
    let text = value.as_str()?.trim();
    if let Some((p, q)) = text.split_once('/') {
        let p: BigInt = p.trim().parse().ok()?;
        let q: BigInt = q.trim().parse().ok()?;
        return (!q.is_zero()).then(|| BigRational::new(p, q));
    }
    if let Some((whole, frac)) = text.split_once('.') {
        if frac.is_empty() || !frac.chars().all(|c| c.is_ascii_digit()) {
            return None;
        }
        let negative = whole.starts_with('-');
        let whole_digits = whole.trim_start_matches(['-', '+']);
        if !whole_digits.chars().all(|c| c.is_ascii_digit()) {
            return None;
        }
        let digits: BigInt = format!("{whole_digits}{frac}").parse().ok()?;
        let scale = num_traits::pow(BigInt::from(10), frac.len());
        let r = BigRational::new(digits, scale);
        return Some(if negative { -r } else { r });
    }
    text.parse::<BigInt>().ok().map(BigRational::from_integer)
}

/// `str(Fraction)`: `n` for integers, else `p/q`.
pub fn fraction_text(value: &BigRational) -> String {
    if value.is_integer() {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

pub fn verify_micnf(
    sectors: &[Value],
    cancellation_ids: &[String],
    involution: &BTreeMap<String, String>,
) -> Outcome<MicnfResult> {
    let mut order: Vec<String> = Vec::new();
    let mut parsed: BTreeMap<String, (BigRational, i64)> = BTreeMap::new();
    for sector in sectors {
        let field = |name: &str| {
            sector
                .get(name)
                .ok_or_else(|| Refusal::new("MICNF_MISSING_FIELD", str_repr(name)))
        };
        let path_id = value_str(field("path_id")?);
        let raw_weight = field("weight")?;
        // A Python float or complex weight arrives as `{"float": repr}`: JSON cannot carry it.
        if raw_weight.is_f64() || raw_weight.get("float").is_some() {
            return Err(invalid(format!(
                "FloatContaminationRefusal: weight for {path_id} must be rational"
            )));
        }
        let raw_sign = field("sign")?;
        let sign = raw_sign
            .as_i64()
            .or_else(|| raw_sign.as_str().and_then(|s| s.trim().parse().ok()))
            .ok_or_else(|| {
                invalid(format!(
                    "invalid literal for int() with base 10: {}",
                    value_repr(raw_sign)
                ))
            })?;
        if sign != -1 && sign != 1 {
            return Err(invalid(format!("Sign must be +1 or -1, got {sign}")));
        }
        let weight = parse_rational(raw_weight).ok_or_else(|| {
            invalid(format!(
                "Invalid literal for Fraction: {}",
                value_repr(raw_weight)
            ))
        })?;
        if !parsed.contains_key(&path_id) {
            order.push(path_id.clone());
        }
        parsed.insert(path_id, (weight, sign));
    }
    let c_set: BTreeSet<&String> = cancellation_ids.iter().collect();
    let mut pairs = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for x in cancellation_ids {
        if !parsed.contains_key(x) {
            return Err(invalid(format!(
                "Cancellation path {} not in declared sectors",
                str_repr(x)
            )));
        }
        let partner = involution.get(x);
        let Some(y) = partner.filter(|p| c_set.contains(p)) else {
            let shown = partner.cloned().unwrap_or_else(|| "None".to_owned());
            return Err(invalid(format!(
                "Involution map must map cancellation set into itself: {x} -> {shown}"
            )));
        };
        if x == y {
            return Ok(refused("FixedPointViolationRefusal"));
        }
        if involution.get(y) != Some(x) {
            let back = involution
                .get(y)
                .cloned()
                .unwrap_or_else(|| "None".to_owned());
            return Err(invalid(format!(
                "Involution property violated: Xi(Xi({x})) = {back} != {x}"
            )));
        }
        let (w, s) = &parsed[x];
        let (pw, ps) = &parsed[y];
        if *s != -ps {
            return Ok(refused("SignPreservingPairRefusal"));
        }
        if w != pw {
            return Ok(refused("WeightMismatchRefusal"));
        }
        if !seen.contains(x) && !seen.contains(y) {
            pairs.push((x.clone(), y.clone()));
            seen.insert(x.clone());
            seen.insert(y.clone());
        }
    }
    let mut survivors = Vec::new();
    let mut survivor_sum = BigRational::zero();
    let mut signed_sum = BigRational::zero();
    for id in &order {
        let (w, s) = &parsed[id];
        if !c_set.contains(id) {
            if *s != 1 {
                return Ok(refused("NegativeSurvivorRefusal"));
            }
            survivors.push(id.clone());
            survivor_sum += w;
        }
    }
    for id in &order {
        let (w, s) = &parsed[id];
        let signed = if *s == 1 { w.clone() } else { -w.clone() };
        signed_sum += signed;
    }
    if signed_sum != survivor_sum {
        return Err(invalid(format!(
            "Arithmetic contradiction: signed_sum ({}) != survivor_sum ({})",
            fraction_text(&signed_sum),
            fraction_text(&survivor_sum)
        )));
    }
    Ok(MicnfResult {
        terminal: "MeronExactCancellation",
        pairs,
        survivors,
        signed_sum,
        survivor_sum,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn map(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect()
    }

    #[test]
    fn exact_pair_cancels() {
        let sectors = vec![
            json!({"path_id": "s1", "weight": "1/2", "sign": 1}),
            json!({"path_id": "s2", "weight": "1/2", "sign": -1}),
            json!({"path_id": "s3", "weight": 2, "sign": 1}),
        ];
        let ids = vec!["s1".to_owned(), "s2".to_owned()];
        let res = verify_micnf(&sectors, &ids, &map(&[("s1", "s2"), ("s2", "s1")])).unwrap();
        assert_eq!(res.terminal, "MeronExactCancellation");
        assert_eq!(res.survivors, vec!["s3".to_owned()]);
        assert_eq!(fraction_text(&res.signed_sum), "2");
    }

    #[test]
    fn same_sign_pair_refuses() {
        let sectors = vec![
            json!({"path_id": "a", "weight": 1, "sign": 1}),
            json!({"path_id": "b", "weight": 1, "sign": 1}),
        ];
        let ids = vec!["a".to_owned(), "b".to_owned()];
        let res = verify_micnf(&sectors, &ids, &map(&[("a", "b"), ("b", "a")])).unwrap();
        assert_eq!(res.terminal, "SignPreservingPairRefusal");
    }

    #[test]
    fn decimal_weight_is_exact() {
        assert_eq!(
            parse_rational(&json!("0.25")).unwrap(),
            BigRational::new(1.into(), 4.into())
        );
        assert!(parse_rational(&json!("x")).is_none());
    }
}
