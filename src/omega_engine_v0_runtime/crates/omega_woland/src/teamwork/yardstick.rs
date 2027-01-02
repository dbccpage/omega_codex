//! The yardstick: how often an arm is right, and what each correct answer costs, exactly.
//!
//! Checker verdicts are counted, never scored for closeness. Every quantity is an exact
//! rational: costs and wall times are read from decimal text, and a float on the wire is
//! refused. A reported figure is rounded half-to-even from the exact value at the end. The
//! Wilson interval has irrational ends, so it is reported as a certified enclosure: the
//! lower end rounded down and the upper end rounded up, from exact integer square-root
//! bounds. Rated cost is a host estimate from a pinned price table, not a bill.
//! EPIC-OE-WOLAND-005 workstream Y2/Y4. AuthorityEffect: None.
use super::mt19937::Mt19937;
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use omega_symbol_game_runtime::refusal::Refusal;
use serde_json::{json, Map, Number, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

#[path = "seat_marginal.rs"]
mod seat_marginal;

/// The 95% normal quantile, read exactly as the decimal the Python yardstick used.
const Z95: &str = "1.959963984540054";
/// Decimal places of the reported Wilson enclosure ends.
const ENCLOSURE_PLACES: u32 = 12;
const UNIFORM_BITS: u32 = 64;

type Out = Result<Value, Refusal>;

fn refuse(code: &str, detail: impl std::fmt::Display) -> Refusal {
    let detail = detail.to_string();
    let message = if detail.is_empty() { code.to_string() } else { format!("{code}: {detail}") };
    Refusal::new(code, message)
}

/// Dispatch one yardstick operation; `None` when the operation is not the yardstick's.
pub fn execute(operation: &str, payload: &Value) -> Option<Out> {
    Some(match operation {
        "yardstick_summarize" => summarize_op(payload),
        "yardstick_render_arm" => render_arm_op(payload),
        "yardstick_wilson" => wilson_op(payload),
        "yardstick_mcnemar" => mcnemar_op(payload),
        "yardstick_distance" => distance_op(payload),
        "yardstick_pareto" => pareto_op(payload),
        "yardstick_seat_value" => seat_value_op(payload),
        "yardstick_seat_marginal" => seat_marginal::seat_marginal_op(payload),
        "yardstick_schedule_telemetry" => telemetry_op(payload),
        "yardstick_cross_family" => cross_family_op(payload),
        "yardstick_thompson" => thompson_op(payload),
        "yardstick_promote_operand" => promote_op(payload),
        "yardstick_operad_yield" => operad_yield_op(payload),
        "yardstick_operad_retirement" => retirement_op(payload),
        "yardstick_bundle_digest" => bundle_digest_op(payload),
        "yardstick_exact_rational" => exact_rational_op(payload),
        "yardstick_render_exact" => render_exact_op(payload),
        "yardstick_usd" => usd_op(payload),
        "yardstick_measure_loop" => measure_loop_op(payload),
        _ => return None,
    })
}

// ---- exact reading and rendering -------------------------------------------------------

fn q_int(n: impl Into<BigInt>) -> Q {
    Q::from_integer(n.into())
}

fn ten_pow(places: u32) -> BigInt {
    num_traits::pow(BigInt::from(10u32), places as usize)
}

/// Decimal text (`-1.25`, `3E-2`) or a Fraction's `p/q`; surrounding whitespace is allowed,
/// as `Decimal` allows it. Infinities and NaN are not numbers here.
fn parse_text(text: &str) -> Option<Q> {
    let text = text.trim();
    if let Some((num, den)) = text.split_once('/') {
        let num = BigInt::from_str(num.trim()).ok()?;
        let den = BigInt::from_str(den.trim()).ok()?;
        return (!den.is_zero()).then(|| Q::new(num, den));
    }
    let (mantissa, exponent) = match text.find(['e', 'E']) {
        Some(at) => (&text[..at], i64::from_str(&text[at + 1..]).ok()?),
        None => (text, 0),
    };
    let (sign, digits) = match mantissa.strip_prefix('-') {
        Some(rest) => (-1, rest),
        None => (1, mantissa.strip_prefix('+').unwrap_or(mantissa)),
    };
    let (whole, frac) = digits.split_once('.').unwrap_or((digits, ""));
    if (whole.is_empty() && frac.is_empty())
        || !whole.bytes().chain(frac.bytes()).all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let value = BigInt::from_str(&format!("{whole}{frac}0")).ok()? / BigInt::from(10u32);
    let shift = exponent - i64::try_from(frac.len()).ok()?;
    if shift.unsigned_abs() > 4096 {
        return None;
    }
    let scale = ten_pow(u32::try_from(shift.unsigned_abs()).ok()?);
    let magnitude = if shift >= 0 { q_int(value * scale) } else { Q::new(value, scale) };
    Some(if sign < 0 { -magnitude } else { magnitude })
}

/// A whole JSON number or exact text; a JSON number with a point or exponent is a float.
fn exact(value: &Value, name: &str) -> Result<Q, Refusal> {
    let not_exact = || refuse(&format!("{name}_NOT_EXACT"), value);
    match value {
        Value::Number(number) => {
            let text = number.to_string();
            if text.contains(['.', 'e', 'E']) {
                return Err(not_exact());
            }
            BigInt::from_str(&text).map(q_int).map_err(|_| not_exact())
        }
        Value::String(text) => parse_text(text).ok_or_else(not_exact),
        _ => Err(not_exact()),
    }
}

fn count(value: &Value, name: &str) -> Result<BigInt, Refusal> {
    match value {
        Value::Number(number) if !number.to_string().contains(['.', 'e', 'E']) => {
            BigInt::from_str(&number.to_string()).map_err(|_| refuse(name, value))
        }
        _ => Err(refuse(name, value)),
    }
}

fn field<'a>(value: &'a Value, key: &str) -> Result<&'a Value, Refusal> {
    value.get(key).ok_or_else(|| refuse("YARDSTICK_FIELD_MISSING", key))
}

fn string(value: &Value, key: &str) -> Result<String, Refusal> {
    field(value, key)?
        .as_str()
        .map(str::to_owned)
        .ok_or_else(|| refuse("YARDSTICK_FIELD_NOT_TEXT", key))
}

fn array<'a>(value: &'a Value, key: &str) -> Result<&'a Vec<Value>, Refusal> {
    field(value, key)?
        .as_array()
        .ok_or_else(|| refuse("YARDSTICK_FIELD_NOT_LIST", key))
}

/// `p/q`, or `p` for a whole number: what Python's `Fraction(text)` reads back.
fn wire_q(value: &Q) -> Value {
    Value::String(value.to_string())
}

#[cfg(test)]
fn floor_scaled(value: &Q, places: u32) -> BigInt {
    (value * q_int(ten_pow(places))).floor().to_integer()
}

fn half_even_scaled(value: &Q, places: u32) -> BigInt {
    let scaled = value * q_int(ten_pow(places));
    let floor = scaled.floor();
    let rest = &scaled - &floor;
    let half = Q::new(BigInt::one(), BigInt::from(2u32));
    let floor = floor.to_integer();
    if rest > half || (rest == half && floor.is_odd()) {
        floor + 1
    } else {
        floor
    }
}

/// `scaled / 10^places` as a decimal with no trailing zeros, keeping one digit after the
/// point, as Python prints a rounded float (`0.5`, `1.0`, `-0.0` for a negative zero).
fn decimal_text(scaled: &BigInt, places: u32, negative: bool) -> String {
    let digits = scaled.abs().to_string();
    let width = places as usize + 1;
    let digits = if digits.len() < width { format!("{digits:0>width$}") } else { digits };
    let (whole, frac) = digits.split_at(digits.len() - places as usize);
    let frac = frac.trim_end_matches('0');
    let sign = if negative { "-" } else { "" };
    format!("{sign}{whole}.{}", if frac.is_empty() { "0" } else { frac })
}

fn number(text: &str) -> Value {
    Number::from_str(text).map(Value::Number).unwrap_or(Value::Null)
}

#[cfg(test)]
/// Round half-to-even to `places` and report as a JSON number.
fn rounded(value: &Q, places: u32) -> Value {
    let scaled = half_even_scaled(value, places);
    number(&decimal_text(&scaled, places, value.is_negative()))
}

/// Dollars to the micro-dollar, half-to-even, always six places (`0.020000`).
fn usd(value: &Q) -> String {
    let scaled = half_even_scaled(value, 6);
    let digits = scaled.abs().to_string();
    let digits = if digits.len() < 7 { format!("{digits:0>7}") } else { digits };
    let (whole, frac) = digits.split_at(digits.len() - 6);
    let sign = if scaled.is_negative() { "-" } else { "" };
    format!("{sign}{whole}.{frac}")
}

/// A terminating rational as its exact decimal, otherwise `p/q`.
pub fn render_exact(value: &Q) -> String {
    let mut den = value.denom().clone();
    let (mut twos, mut fives) = (0u32, 0u32);
    let (two, five) = (BigInt::from(2u32), BigInt::from(5u32));
    while (&den % &two).is_zero() {
        den /= &two;
        twos += 1;
    }
    while (&den % &five).is_zero() {
        den /= &five;
        fives += 1;
    }
    if !den.is_one() {
        return value.to_string();
    }
    let places = twos.max(fives);
    if places == 0 {
        return value.numer().to_string();
    }
    let text = decimal_text(&(value * q_int(ten_pow(places))).to_integer(), places, value.is_negative());
    text.strip_suffix(".0").map(str::to_owned).unwrap_or(text)
}

fn exact_rational_op(payload: &Value) -> Out {
    let name = payload.get("name").and_then(Value::as_str).unwrap_or("VALUE");
    let value = field(payload, "value")?;
    Ok(wire_q(&exact(value, name)?))
}

fn render_exact_op(payload: &Value) -> Out {
    let value = exact(field(payload, "value")?, "RENDER_EXACT")?;
    Ok(Value::String(render_exact(&value)))
}

fn usd_op(payload: &Value) -> Out {
    let value = exact(field(payload, "value")?, "USD")?;
    Ok(Value::String(usd(&value)))
}

fn measure_loop_op(payload: &Value) -> Out {
    let outcome = field(payload, "outcome")?;
    let status = string(outcome, "status")?;
    let rounds = count(field(outcome, "rounds_executed")?, "LOOP_ROUNDS_INVALID")?;
    let initial = count(field(outcome, "initial_defects")?, "LOOP_INITIAL_DEFECTS_INVALID")?;
    let final_defects = count(field(outcome, "final_defects")?, "LOOP_FINAL_DEFECTS_INVALID")?;
    let reduction = count(field(outcome, "defect_reduction")?, "LOOP_DEFECT_REDUCTION_INVALID")?;
    let int = |v: &BigInt| number(&v.to_string());
    Ok(json!({
        "status": status,
        "loop_status": status,
        "rounds_executed": int(&rounds),
        "initial_defects": int(&initial),
        "final_defects": int(&final_defects),
        "defect_reduction": int(&reduction),
        "resolved_all": final_defects.is_zero(),
    }))
}

fn sum<'a>(values: impl Iterator<Item = &'a Q>) -> Q {
    values.fold(Q::zero(), |acc, v| acc + v)
}

fn median(values: &[Q]) -> Q {
    let mut sorted = values.to_vec();
    sorted.sort();
    let mid = sorted.len() / 2;
    if sorted.len() % 2 == 1 {
        sorted[mid].clone()
    } else {
        (&sorted[mid - 1] + &sorted[mid]) / q_int(2)
    }
}

// ---- Wilson interval and McNemar test ---------------------------------------------------

fn isqrt_floor(value: &Q) -> BigInt {
    let floor = value.floor().to_integer();
    match floor.to_biguint() {
        Some(n) => BigInt::from_biguint(Sign::Plus, n.sqrt()),
        None => BigInt::zero(),
    }
}

/// The largest `k` with `k <= a - sqrt(b)`, and the smallest `k` with `k >= a + sqrt(b)`.
fn root_bounds(a: &Q, b: &Q) -> (BigInt, BigInt) {
    let root = isqrt_floor(b);
    let below = |k: &BigInt| {
        let gap = a - q_int(k.clone());
        !gap.is_negative() && &gap * &gap >= *b
    };
    let above = |k: &BigInt| {
        let gap = q_int(k.clone()) - a;
        !gap.is_negative() && &gap * &gap >= *b
    };
    let mut low = (a - q_int(root.clone() + 1)).floor().to_integer();
    while below(&(&low + 1)) {
        low += 1;
    }
    let mut high = (a + q_int(root + 1)).ceil().to_integer();
    while above(&(&high - 1)) {
        high -= 1;
    }
    (low, high)
}

/// Exact enclosure of the Wilson score interval at `places` decimals, clamped to [0, 1].
fn wilson_with_z(successes: &BigInt, trials: &BigInt, z: &Q, places: u32) -> (Q, Q) {
    if trials.is_zero() {
        return (Q::zero(), Q::one());
    }
    let n = q_int(trials.clone());
    let p = q_int(successes.clone()) / &n;
    let z2 = z * z;
    let denominator = Q::one() + &z2 / &n;
    let centre = (&p + &z2 / (q_int(2) * &n)) / &denominator;
    let spread = (&p * (Q::one() - &p) / &n + &z2 / (q_int(4) * &n * &n)) / (&denominator * &denominator);
    let scale = q_int(ten_pow(places));
    let (low, high) = root_bounds(&(&centre * &scale), &(&z2 * spread * &scale * &scale));
    let unit = ten_pow(places);
    let low = if low.is_negative() { BigInt::zero() } else { low };
    let high = if high > unit { unit.clone() } else { high };
    (Q::new(low, unit.clone()), Q::new(high, unit))
}

fn wilson(successes: &BigInt, trials: &BigInt, places: u32) -> (Q, Q) {
    let z = parse_text(Z95).unwrap_or_else(Q::one);
    wilson_with_z(successes, trials, &z, places)
}

fn wilson_counts(successes: &Value, trials: &Value) -> Result<(BigInt, BigInt), Refusal> {
    let invalid = || refuse("WILSON_COUNTS_INVALID", "");
    let s = count(successes, "WILSON_COUNTS_INVALID").map_err(|_| invalid())?;
    let n = count(trials, "WILSON_COUNTS_INVALID").map_err(|_| invalid())?;
    if s.is_negative() || s > n {
        return Err(invalid());
    }
    Ok((s, n))
}

fn wilson_op(payload: &Value) -> Out {
    let (s, n) = wilson_counts(field(payload, "successes")?, field(payload, "trials")?)?;
    let z = match payload.get("z") {
        None | Some(Value::Null) => parse_text(Z95).unwrap_or_else(Q::one),
        Some(v) => {
            let parsed = exact(v, "WILSON_Z")?;
            if parsed.is_negative() {
                return Err(refuse("WILSON_Z_INVALID", ""));
            }
            parsed
        }
    };
    let (low, high) = wilson_with_z(&s, &n, &z, ENCLOSURE_PLACES);
    Ok(json!({"low": wire_q(&low), "high": wire_q(&high)}))
}

fn binomial(n: u64, k: u64) -> BigInt {
    (0..k).fold(BigInt::one(), |acc, i| acc * BigInt::from(n - i) / BigInt::from(i + 1))
}

/// Two-sided exact p-value for the discordant pairs under no difference.
fn mcnemar(only_left: u64, only_right: u64) -> Q {
    let n = only_left + only_right;
    if n == 0 {
        return Q::one();
    }
    let tail: BigInt = (0..=only_left.min(only_right)).map(|i| binomial(n, i)).sum();
    let p = Q::new(tail * 2, num_traits::pow(BigInt::from(2u32), n as usize));
    p.min(Q::one())
}

fn small(value: &Value, name: &str) -> Result<u64, Refusal> {
    value.as_u64().filter(|_| value.is_u64()).ok_or_else(|| refuse(name, value))
}

fn mcnemar_op(payload: &Value) -> Out {
    let left = small(field(payload, "only_left")?, "MCNEMAR_COUNTS_INVALID")?;
    let right = small(field(payload, "only_right")?, "MCNEMAR_COUNTS_INVALID")?;
    Ok(wire_q(&mcnemar(left, right)))
}

// ---- trials and arms ----------------------------------------------------------------------

struct Trial {
    arm: String,
    task: String,
    success: bool,
    cost: Q,
    wall: Q,
    tokens: BigInt,
    declared: BigInt,
    scheduled: BigInt,
    contributed: BigInt,
    reproduced: BigInt,
    false_alarms: BigInt,
    defect_reduction: BigInt,
    rounds: BigInt,
}

fn nonneg_exact(value: &Value, name: &str) -> Result<Q, Refusal> {
    let q = exact(value, name)?;
    if q.is_negative() {
        return Err(refuse(&format!("{name}_NEGATIVE"), value));
    }
    Ok(q)
}

fn nonneg_count(value: &Value, name: &str) -> Result<BigInt, Refusal> {
    let n = count(value, name)?;
    if n.is_negative() {
        return Err(refuse(name, value));
    }
    Ok(n)
}

fn optional_count(value: &Value, key: &str) -> Result<BigInt, Refusal> {
    match value.get(key) {
        None | Some(Value::Null) => Ok(BigInt::zero()),
        Some(v) => count(v, &format!("TRIAL_{}_INVALID", key.to_uppercase())),
    }
}

fn optional_nonneg_count(value: &Value, key: &str) -> Result<BigInt, Refusal> {
    match value.get(key) {
        None | Some(Value::Null) => Ok(BigInt::zero()),
        Some(v) => nonneg_count(v, &format!("TRIAL_{}_INVALID", key.to_uppercase())),
    }
}

fn trial(value: &Value) -> Result<Trial, Refusal> {
    Ok(Trial {
        arm: string(value, "arm")?,
        task: string(value, "task")?,
        success: field(value, "success")?
            .as_bool()
            .ok_or_else(|| refuse("TRIAL_SUCCESS_INVALID", ""))?,
        cost: nonneg_exact(field(value, "cost_usd")?, "TRIAL_COST_USD")?,
        wall: nonneg_exact(field(value, "wall_seconds")?, "TRIAL_WALL_SECONDS")?,
        tokens: nonneg_count(field(value, "tokens")?, "TRIAL_TOKENS_INVALID")?,
        declared: optional_nonneg_count(value, "declared")?,
        scheduled: optional_nonneg_count(value, "scheduled")?,
        contributed: optional_nonneg_count(value, "contributed")?,
        reproduced: optional_nonneg_count(value, "failures_reproduced")?,
        false_alarms: optional_nonneg_count(value, "false_alarms")?,
        defect_reduction: optional_count(value, "defect_reduction")?,
        rounds: optional_nonneg_count(value, "rounds_executed")?,
    })
}

fn trials(payload: &Value) -> Result<Vec<Trial>, Refusal> {
    array(payload, "trials")?.iter().map(trial).collect()
}

/// One arm's exact statistics.
struct Arm {
    name: String,
    trials: BigInt,
    successes: BigInt,
    rate: Q,
    rate_low: Q,
    rate_high: Q,
    mean_cost: Q,
    cost_per_success: Option<Q>,
    median_wall: Q,
    wall_per_success: Option<Q>,
    mean_tokens: Q,
    totals: [BigInt; 7],
}

const TOTAL_KEYS: [&str; 7] = [
    "declared",
    "scheduled",
    "contributed",
    "failures_reproduced",
    "false_alarms",
    "defect_reduction",
    "rounds_executed",
];

fn arm_stats(name: &str, rows: &[&Trial]) -> Arm {
    let n = BigInt::from(rows.len());
    let wins = BigInt::from(rows.iter().filter(|row| row.success).count());
    let (rate_low, rate_high) = wilson(&wins, &n, ENCLOSURE_PLACES);
    let total_cost = sum(rows.iter().map(|row| &row.cost));
    let walls: Vec<Q> = rows.iter().map(|row| row.wall.clone()).collect();
    let total_wall = sum(walls.iter());
    let per_win = |total: &Q| (!wins.is_zero()).then(|| total / q_int(wins.clone()));
    let pick = |i: usize| -> BigInt {
        rows.iter()
            .map(|row| match i {
                0 => &row.declared,
                1 => &row.scheduled,
                2 => &row.contributed,
                3 => &row.reproduced,
                4 => &row.false_alarms,
                5 => &row.defect_reduction,
                _ => &row.rounds,
            })
            .sum()
    };
    let qn = q_int(n.clone());
    Arm {
        name: name.to_owned(),
        rate: q_int(wins.clone()) / &qn,
        rate_low,
        rate_high,
        mean_cost: &total_cost / &qn,
        cost_per_success: per_win(&total_cost),
        median_wall: median(&walls),
        wall_per_success: per_win(&total_wall),
        mean_tokens: q_int(rows.iter().map(|row| &row.tokens).sum::<BigInt>()) / &qn,
        totals: [pick(0), pick(1), pick(2), pick(3), pick(4), pick(5), pick(6)],
        trials: n,
        successes: wins,
    }
}

/// Arms in the order they first appear, as the Python dictionary kept them.
fn summarize(rows: &[Trial]) -> Vec<Arm> {
    let mut order: Vec<&str> = Vec::new();
    let mut groups: BTreeMap<&str, Vec<&Trial>> = BTreeMap::new();
    for row in rows {
        if !groups.contains_key(row.arm.as_str()) {
            order.push(&row.arm);
        }
        groups.entry(&row.arm).or_default().push(row);
    }
    order.into_iter().map(|name| arm_stats(name, &groups[name])).collect()
}

fn optional_q(value: &Option<Q>) -> Value {
    value.as_ref().map(wire_q).unwrap_or(Value::Null)
}

fn arm_wire(arm: &Arm) -> Value {
    let mut out = Map::new();
    out.insert("arm".into(), json!(arm.name));
    out.insert("trials".into(), wire_q(&q_int(arm.trials.clone())));
    out.insert("successes".into(), wire_q(&q_int(arm.successes.clone())));
    for (key, value) in [
        ("rate", &arm.rate),
        ("rate_low", &arm.rate_low),
        ("rate_high", &arm.rate_high),
        ("mean_cost_usd", &arm.mean_cost),
        ("median_wall_seconds", &arm.median_wall),
        ("mean_tokens", &arm.mean_tokens),
    ] {
        out.insert(key.into(), wire_q(value));
    }
    out.insert("cost_per_success_usd".into(), optional_q(&arm.cost_per_success));
    out.insert("wall_per_success_seconds".into(), optional_q(&arm.wall_per_success));
    for (key, total) in TOTAL_KEYS.iter().zip(&arm.totals) {
        out.insert((*key).into(), wire_q(&q_int(total.clone())));
    }
    Value::Object(out)
}

fn summarize_op(payload: &Value) -> Out {
    Ok(Value::Array(summarize(&trials(payload)?).iter().map(arm_wire).collect()))
}

fn wire_arm(value: &Value) -> Result<Arm, Refusal> {
    let q = |key: &str| exact(field(value, key)?, &format!("ARM_{}", key.to_uppercase()));
    let maybe = |key: &str| match field(value, key)? {
        Value::Null => Ok(None),
        other => exact(other, &format!("ARM_{}", key.to_uppercase())).map(Some),
    };
    let whole = |key: &str| {
        let v = q(key)?;
        if v.is_integer() {
            Ok(v.to_integer())
        } else {
            Err(refuse(&format!("ARM_{}_NOT_WHOLE", key.to_uppercase()), ""))
        }
    };
    Ok(Arm {
        name: string(value, "arm")?,
        trials: whole("trials")?,
        successes: whole("successes")?,
        rate: q("rate")?,
        rate_low: q("rate_low")?,
        rate_high: q("rate_high")?,
        mean_cost: q("mean_cost_usd")?,
        cost_per_success: maybe("cost_per_success_usd")?,
        median_wall: q("median_wall_seconds")?,
        wall_per_success: maybe("wall_per_success_seconds")?,
        mean_tokens: q("mean_tokens")?,
        totals: [
            whole(TOTAL_KEYS[0])?,
            whole(TOTAL_KEYS[1])?,
            whole(TOTAL_KEYS[2])?,
            whole(TOTAL_KEYS[3])?,
            whole(TOTAL_KEYS[4])?,
            whole(TOTAL_KEYS[5])?,
            whole(TOTAL_KEYS[6])?,
        ],
    })
}

/// The report row for one arm; exact rationals rendered via `render_exact` and USD via `usd`.
fn render_arm(arm: &Arm) -> Value {
    let n = q_int(arm.trials.clone());
    let mean = |total: &BigInt| {
        if arm.trials.is_zero() { Q::zero() } else { q_int(total.clone()) / &n }
    };
    let [declared, scheduled, contributed, reproduced, alarms, reduction, rounds] = &arm.totals;
    let flagged = reproduced + alarms;
    let total_cost = &arm.mean_cost * &n;
    let mut out = Map::new();
    out.insert("arm".into(), json!(arm.name));
    out.insert("trials".into(), json!(arm.trials.to_string().parse::<Number>().ok()));
    out.insert("successes".into(), json!(arm.successes.to_string().parse::<Number>().ok()));
    out.insert("rate".into(), json!(render_exact(&arm.rate)));
    out.insert(
        "rate_95".into(),
        json!([render_exact(&arm.rate_low), render_exact(&arm.rate_high)]),
    );
    out.insert("mean_cost_usd".into(), json!(usd(&arm.mean_cost)));
    out.insert(
        "cost_per_success_usd".into(),
        arm.cost_per_success.as_ref().map(|v| json!(usd(v))).unwrap_or(Value::Null),
    );
    out.insert("median_wall_seconds".into(), json!(render_exact(&arm.median_wall)));
    out.insert(
        "wall_per_success_seconds".into(),
        arm.wall_per_success.as_ref().map(|v| json!(render_exact(v))).unwrap_or(Value::Null),
    );
    out.insert("mean_tokens".into(), json!(render_exact(&arm.mean_tokens)));
    let int = |v: &BigInt| number(&v.to_string());
    for (key, total) in TOTAL_KEYS[..5].iter().zip(&arm.totals[..5]) {
        out.insert((*key).into(), int(total));
        out.insert(format!("total_{key}"), int(total));
    }
    out.insert(
        "false_alarm_rate".into(),
        if flagged.is_positive() {
            json!(render_exact(&Q::new(alarms.clone(), flagged)))
        } else {
            json!("0")
        },
    );
    out.insert(
        "reproduced_failures_per_usd".into(),
        if total_cost.is_positive() {
            json!(render_exact(&(q_int(reproduced.clone()) / total_cost)))
        } else {
            Value::Null
        },
    );
    for (key, total) in [
        ("mean_declared", declared),
        ("mean_scheduled", scheduled),
        ("mean_contributed", contributed),
        ("mean_failures_reproduced", reproduced),
        ("mean_false_alarms", alarms),
        ("mean_defect_reduction", reduction),
        ("mean_rounds_executed", rounds),
    ] {
        out.insert(key.into(), json!(render_exact(&mean(total))));
    }
    out.insert("total_defect_reduction".into(), int(reduction));
    out.insert("total_rounds_executed".into(), int(rounds));
    Value::Object(out)
}

fn render_arm_op(payload: &Value) -> Out {
    Ok(render_arm(&wire_arm(field(payload, "arm")?)?))
}

/// Paired comparison on tasks both arms ran; the k-th repeat pairs with the k-th repeat.
fn distance(rows: &[Trial], arm: &str, reference: &str) -> Value {
    let by_task = |name: &str| {
        let mut verdicts: BTreeMap<&str, Vec<&Trial>> = BTreeMap::new();
        for row in rows.iter().filter(|row| row.arm == name) {
            verdicts.entry(&row.task).or_default().push(row);
        }
        verdicts
    };
    let (left, right) = (by_task(arm), by_task(reference));
    let shared: Vec<&str> = left.keys().filter(|task| right.contains_key(*task)).copied().collect();
    if shared.is_empty() {
        return json!({"arm": arm, "reference": reference, "shared_tasks": 0});
    }
    let pairs: Vec<(&Trial, &Trial)> = shared
        .iter()
        .flat_map(|task| left[task].iter().copied().zip(right[task].iter().copied()))
        .collect();
    let only_left = pairs.iter().filter(|(a, r)| a.success && !r.success).count() as u64;
    let only_right = pairs.iter().filter(|(a, r)| r.success && !a.success).count() as u64;
    let a = arm_stats(arm, &pairs.iter().map(|(a, _)| *a).collect::<Vec<_>>());
    let r = arm_stats(reference, &pairs.iter().map(|(_, r)| *r).collect::<Vec<_>>());
    let ratio = |x: &Q, y: &Q| if y.is_zero() { Value::Null } else { wire_q(&(x / y)) };
    json!({
        "arm": arm, "reference": reference, "shared_tasks": shared.len(), "pairs": pairs.len(),
        "rate_difference": wire_q(&(&a.rate - &r.rate)),
        "only_arm_correct": only_left, "only_reference_correct": only_right,
        "mcnemar_p": wire_q(&mcnemar(only_left, only_right)),
        "cost_ratio": ratio(&a.mean_cost, &r.mean_cost),
        "wall_ratio": ratio(&a.median_wall, &r.median_wall),
    })
}

fn distance_op(payload: &Value) -> Out {
    Ok(distance(&trials(payload)?, &string(payload, "arm")?, &string(payload, "reference")?))
}

/// Arms not dominated on higher rate, lower mean cost and lower median wall time.
fn pareto_op(payload: &Value) -> Out {
    let arms: Vec<(String, Q, Q, Q)> = array(payload, "arms")?
        .iter()
        .map(|arm| {
            Ok((
                string(arm, "arm")?,
                exact(field(arm, "rate")?, "ARM_RATE")?,
                exact(field(arm, "mean_cost_usd")?, "ARM_MEAN_COST_USD")?,
                exact(field(arm, "median_wall_seconds")?, "ARM_MEDIAN_WALL_SECONDS")?,
            ))
        })
        .collect::<Result<_, Refusal>>()?;
    let dominates = |x: &(String, Q, Q, Q), y: &(String, Q, Q, Q)| {
        x.1 >= y.1 && x.2 <= y.2 && x.3 <= y.3 && (x.1 > y.1 || x.2 < y.2 || x.3 < y.3)
    };
    let mut frontier: Vec<String> = arms
        .iter()
        .enumerate()
        .filter(|(i, item)| {
            !arms.iter().enumerate().any(|(j, other)| j != *i && other.0 != item.0 && dominates(other, item))
        })
        .map(|(_, item)| item.0.clone())
        .collect();
    frontier.sort();
    Ok(json!(frontier))
}

// ---- seats ----------------------------------------------------------------------------------

/// Python's `str.strip()` whitespace: Unicode White_Space plus the four separators U+001C..U+001F.
fn python_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

struct Contribution {
    role: String,
    findings: Vec<String>,
    cost: Q,
}

fn contribution(value: &Value) -> Result<Contribution, Refusal> {
    Ok(Contribution {
        role: string(value, "role_id")?,
        findings: array(value, "findings")?
            .iter()
            .map(|f| f.as_str().map(str::to_owned).ok_or_else(|| refuse("SEAT_FINDING_NOT_TEXT", f)))
            .collect::<Result<_, _>>()?,
        cost: nonneg_exact(field(value, "cost_usd")?, "SEAT_COST_USD")?,
    })
}

struct SeatRow {
    role: String,
    calls: u64,
    findings: u64,
    unique: u64,
    cost: Q,
    runs: u64,
}

/// Zero-cost credit per seat: a finding is unique when no other seat in the run raised it,
/// and counts once per seat per run. An upper bound on a seat's marginal value.
/// Reproduced findings are measured by `yardstick_seat_marginal`.
fn seat_value(runs: &[Vec<Contribution>]) -> Vec<Value> {
    let mut table: Vec<SeatRow> = Vec::new();
    let index = |table: &mut Vec<SeatRow>, role: &str| match table.iter().position(|r| r.role == role) {
        Some(at) => at,
        None => {
            table.push(SeatRow { role: role.into(), calls: 0, findings: 0, unique: 0, cost: Q::zero(), runs: 0 });
            table.len() - 1
        }
    };
    for run in runs {
        let mut raised: BTreeMap<String, BTreeSet<&str>> = BTreeMap::new();
        let mut own: Vec<(&str, BTreeSet<String>)> = Vec::new();
        for item in run {
            for finding in &item.findings {
                let key = finding.trim_matches(python_space).to_lowercase();
                raised.entry(key.clone()).or_default().insert(&item.role);
                match own.iter_mut().find(|(role, _)| *role == item.role) {
                    Some((_, keys)) => {
                        keys.insert(key);
                    }
                    None => own.push((&item.role, BTreeSet::from([key]))),
                }
            }
        }
        for item in run {
            let at = index(&mut table, &item.role);
            table[at].calls += 1;
            table[at].cost += &item.cost;
        }
        for (role, keys) in &own {
            let at = index(&mut table, role);
            table[at].findings += keys.len() as u64;
            table[at].unique += keys
                .iter()
                .filter(|key| raised[*key].len() == 1 && raised[*key].contains(role))
                .count() as u64;
        }
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        for item in run {
            if seen.insert(&item.role) {
                let at = index(&mut table, &item.role);
                table[at].runs += 1;
            }
        }
    }
    table.sort_by(|a, b| b.unique.cmp(&a.unique).then_with(|| a.cost.cmp(&b.cost)));
    table
        .iter()
        .map(|row| {
            let per = (row.unique > 0).then(|| usd(&(&row.cost / q_int(row.unique))));
            json!({"role_id": row.role, "calls": row.calls, "findings": row.findings,
                "unique_findings": row.unique, "cost_usd": usd(&row.cost), "runs": row.runs,
                "cost_per_unique_finding_usd": per})
        })
        .collect()
}

fn contributions(value: &Value) -> Result<Vec<Contribution>, Refusal> {
    value
        .as_array()
        .ok_or_else(|| refuse("SEAT_RUN_NOT_LIST", ""))?
        .iter()
        .map(contribution)
        .collect()
}

fn seat_value_op(payload: &Value) -> Out {
    let runs = array(payload, "runs")?.iter().map(contributions).collect::<Result<Vec<_>, _>>()?;
    Ok(Value::Array(seat_value(&runs)))
}

fn telemetry_op(payload: &Value) -> Out {
    let run = contributions(field(payload, "contributions")?)?;
    let total = sum(run.iter().map(|c| &c.cost));
    Ok(json!({
        "run_id": string(payload, "run_id")?,
        "schedule": string(payload, "schedule")?,
        "total_cost_usd": usd(&total),
        "seat_value": seat_value(std::slice::from_ref(&run)),
        "resolved_obstructions": field(payload, "resolved_obstructions")?.clone(),
    }))
}

/// Within-family against cross-family reproduction of falsifier claims.
fn cross_family_op(payload: &Value) -> Out {
    let mut tally = [[0u64; 2]; 2];
    for ev in array(payload, "evaluations")? {
        let same = field(ev, "origin_model_family")? == field(ev, "falsifier_model_family")?;
        let reproduced = field(ev, "reproduced_by_host")?
            .as_bool()
            .ok_or_else(|| refuse("CROSS_FAMILY_REPRODUCED_INVALID", ""))?;
        let row = &mut tally[usize::from(!same)];
        row[0] += 1;
        row[1] += u64::from(reproduced);
    }
    let rate = |row: [u64; 2]| if row[0] == 0 { Q::zero() } else { Q::new(row[1].into(), row[0].into()) };
    let (within, cross) = (rate(tally[0]), rate(tally[1]));
    Ok(json!({
        "within_family_claims": tally[0][0], "within_family_reproduced": tally[0][1],
        "within_family_rate": render_exact(&within),
        "cross_family_claims": tally[1][0], "cross_family_reproduced": tally[1][1],
        "cross_family_rate": render_exact(&cross),
        "cross_family_divergence": render_exact(&(within - cross).abs()),
    }))
}

// ---- schedule selection and operands ---------------------------------------------------

/// Beta(alpha, beta) for whole parameters: the alpha-th smallest of alpha+beta-1 exact
/// dyadic uniforms k / 2^64 from the seeded generator.
fn beta_sample(rng: &mut Mt19937, alpha: usize, beta: usize) -> Q {
    let unit = BigInt::one() << UNIFORM_BITS;
    let mut draws: Vec<u64> = (0..alpha + beta - 1).map(|_| rng.getrandbits64()).collect();
    draws.sort_unstable();
    Q::new(BigInt::from(draws[alpha - 1]), unit)
}

const MAX_BETA_DRAWS: usize = 1 << 20;

fn history_count(stats: &Value, key: &str) -> Result<usize, Refusal> {
    let value = match stats.get(key) {
        None => return Ok(1),
        Some(v) => v,
    };
    let parsed = match value {
        Value::String(text) => BigInt::from_str(text.trim()).ok(),
        other => count(other, "").ok(),
    }
    .ok_or_else(|| refuse("SCHEDULE_HISTORY_COUNT_INVALID", value))?;
    let floored = if parsed < BigInt::one() { BigInt::one() } else { parsed };
    usize::try_from(floored)
        .ok()
        .filter(|n| *n <= MAX_BETA_DRAWS)
        .ok_or_else(|| refuse("SCHEDULE_HISTORY_COUNT_TOO_LARGE", value))
}

/// Thompson sampling over measured correctness per unit cost; ties go to the earlier schedule.
fn thompson_op(payload: &Value) -> Out {
    let schedules = array(payload, "schedules")?;
    if schedules.is_empty() {
        return Err(refuse("SCHEDULE_CANDIDATES_EMPTY", ""));
    }
    let seed = count(field(payload, "random_seed")?, "SCHEDULE_SEED_INVALID")?;
    let mut rng = Mt19937::from_seed(seed.magnitude());
    let history = field(payload, "arm_history")?;
    let default = json!({"successes": 1, "failures": 1});
    let mut best: Option<(&str, Q)> = None;
    for schedule in schedules {
        let name = schedule.as_str().ok_or_else(|| refuse("SCHEDULE_NAME_NOT_TEXT", schedule))?;
        let stats = history.get(name).unwrap_or(&default);
        let alpha = history_count(stats, "successes")?;
        let beta = history_count(stats, "failures")?;
        let cost = match stats.get("mean_cost_usd") {
            None => Q::one(),
            Some(v) => exact(v, "SCHEDULE_MEAN_COST")?,
        };
        if !cost.is_positive() {
            return Err(refuse("SCHEDULE_MEAN_COST_NONPOSITIVE", name));
        }
        let score = beta_sample(&mut rng, alpha, beta) / cost;
        if best.as_ref().is_none_or(|(_, top)| score > *top) {
            best = Some((name, score));
        }
    }
    Ok(json!(best.map(|(name, _)| name)))
}

/// Promote a recurring seat composition when the exact yield gain meets the threshold.
fn promote_op(payload: &Value) -> Out {
    let candidate = field(payload, "candidate")?;
    if candidate.get("operand_id").is_none() || candidate.get("composition").is_none() {
        return Err(refuse("OPERAND_CANDIDATE_INVALID", ""));
    }
    let baseline = exact(field(payload, "baseline_yield")?, "OPERAND_BASELINE_YIELD")?;
    let trial = exact(field(payload, "trial_yield")?, "OPERAND_TRIAL_YIELD")?;
    let threshold = exact(field(payload, "threshold_delta")?, "OPERAND_THRESHOLD_DELTA")?;
    let delta = &trial - &baseline;
    let promoted = delta >= threshold;
    Ok(json!({
        "operand_id": string(candidate, "operand_id")?,
        "composition": field(candidate, "composition")?.clone(),
        "baseline_yield": render_exact(&baseline), "trial_yield": render_exact(&trial),
        "yield_delta": render_exact(&delta), "threshold_delta": render_exact(&threshold),
        "promoted": promoted,
        "disposition": if promoted { "ADMITTED_OPERAND" } else { "RETAINED_CANDIDATE" },
    }))
}

/// Unique failures found per rated dollar, exactly; zero when nothing was spent.
fn operad_yield_op(payload: &Value) -> Out {
    let found = count(field(payload, "unique_failures_found")?, "OPERAD_YIELD_COUNTS_INVALID")?;
    if found.is_negative() {
        return Err(refuse("OPERAD_YIELD_COUNTS_INVALID", ""));
    }
    let cost = exact(field(payload, "cost_usd")?, "OPERAD_COST_USD")?;
    Ok(wire_q(&if cost.is_positive() { q_int(found) / cost } else { Q::zero() }))
}

/// Retire an operad measured over enough runs with no positive yield.
fn retirement_op(payload: &Value) -> Out {
    let floor = count(field(payload, "min_evaluation_runs")?, "OPERAD_MIN_RUNS_INVALID")?;
    let (mut active, mut retired) = (Vec::new(), Vec::new());
    for op in array(payload, "operads")? {
        let id = string(op, "operad_id")?;
        let runs = optional_count(op, "eval_runs")?;
        let yield_value = match op.get("yield_per_dollar") {
            None => Q::zero(),
            Some(v) => exact(v, "OPERAD_YIELD")?,
        };
        if runs >= floor && !yield_value.is_positive() {
            retired.push(id);
        } else {
            active.push(id);
        }
    }
    Ok(json!({"active": active, "retired": retired}))
}

// ---- bundle digest ---------------------------------------------------------------------------

/// A string as Python's `json.dumps(..., ensure_ascii=True)` writes it.
fn ascii_json_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(c),
            _ => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
    out
}

/// sha256 of the sorted, compact, ASCII JSON of preset, prompt family versions and sorted checkers.
fn bundle_digest_op(payload: &Value) -> Out {
    let preset = string(payload, "preset")?;
    let versions = field(payload, "prompt_family_versions")?
        .as_object()
        .ok_or_else(|| refuse("YARDSTICK_FIELD_NOT_MAPPING", "prompt_family_versions"))?;
    let mut checkers: Vec<String> = array(payload, "checker_ids")?
        .iter()
        .map(|c| c.as_str().map(str::to_owned).ok_or_else(|| refuse("BUNDLE_CHECKER_NOT_TEXT", c)))
        .collect::<Result<_, _>>()?;
    checkers.sort();
    let mut families = Vec::new();
    for (key, value) in versions {
        let version = value.as_str().ok_or_else(|| refuse("BUNDLE_VERSION_NOT_TEXT", key))?;
        families.push(format!("{}:{}", ascii_json_string(key), ascii_json_string(version)));
    }
    let checkers: Vec<String> = checkers.iter().map(|c| ascii_json_string(c)).collect();
    let canonical = format!(
        "{{\"checker_ids\":[{}],\"preset\":{},\"prompt_family_versions\":{{{}}}}}",
        checkers.join(","),
        ascii_json_string(&preset),
        families.join(",")
    );
    Ok(json!(hex::encode(Sha256::digest(canonical.as_bytes()))))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(text: &str) -> Q {
        parse_text(text).unwrap_or_else(Q::zero)
    }

    #[test]
    fn wilson_enclosure_contains_the_published_values() {
        for (wins, n, low, high) in [(0, 10, "0", "0.2775"), (10, 10, "0.7225", "1"), (5, 10, "0.2366", "0.7634")] {
            let (lo, hi) = wilson(&BigInt::from(wins), &BigInt::from(n), ENCLOSURE_PLACES);
            assert!((&lo - q(low)).abs() < q("0.0001") && lo <= hi, "{wins}/{n}");
            assert!((&hi - q(high)).abs() < q("0.0001"), "{wins}/{n}");
        }
        assert_eq!(wilson(&BigInt::zero(), &BigInt::zero(), 4), (Q::zero(), Q::one()));
    }

    #[test]
    fn mcnemar_and_rounding_are_exact() {
        assert_eq!(mcnemar(0, 5), q("0.0625"));
        assert_eq!(mcnemar(1, 9), Q::new(BigInt::from(22), BigInt::from(1024)));
        assert_eq!(rounded(&q("2/3"), 4), number("0.6667"));
        assert_eq!(rounded(&q("0.125"), 2), number("0.12"));
        assert_eq!(rounded(&Q::one(), 4), number("1.0"));
        assert_eq!(usd(&q("0.02")), "0.020000");
        assert_eq!(render_exact(&q("1/3")), "1/3");
        assert_eq!(render_exact(&q("0.050")), "0.05");
        assert_eq!(render_exact(&q("-2")), "-2");
    }

    #[test]
    fn floats_on_the_wire_are_refused() {
        assert!(exact(&number("0.1"), "X").is_err());
        assert!(exact(&json!(true), "X").is_err());
        assert_eq!(exact(&json!("1E-2"), "X").ok(), Some(q("0.01")));
        assert_eq!(exact(&json!(" 3/4 "), "X").ok(), Some(q("0.75")));
    }

    #[test]
    fn wol_01_trial_refuses_string_boolean_success() {
        for bad_success in [json!("false"), json!("true"), json!(1), json!(0), Value::Null] {
            let bad = json!({
                "arm": "solo",
                "task": "t1",
                "success": bad_success,
                "cost_usd": "0.01",
                "wall_seconds": "1",
                "tokens": 10
            });
            let err = trial(&bad).err().expect("non-boolean success must be refused");
            assert_eq!(err.code, "TRIAL_SUCCESS_INVALID");
        }
        for bad_tokens in [json!(true), json!(false), number("1.5"), json!("10"), json!(-1)] {
            let bad = json!({
                "arm": "solo",
                "task": "t1",
                "success": true,
                "cost_usd": "0.01",
                "wall_seconds": "1",
                "tokens": bad_tokens
            });
            let err = trial(&bad).err().expect("invalid tokens must be refused");
            assert_eq!(err.code, "TRIAL_TOKENS_INVALID");
        }
        let neg_cost = json!({
            "arm": "solo",
            "task": "t1",
            "success": true,
            "cost_usd": "-0.01",
            "wall_seconds": "1",
            "tokens": 10
        });
        assert_eq!(trial(&neg_cost).err().unwrap().code, "TRIAL_COST_USD_NEGATIVE");
        let neg_wall = json!({
            "arm": "solo",
            "task": "t1",
            "success": true,
            "cost_usd": "0.01",
            "wall_seconds": "-1",
            "tokens": 10
        });
        assert_eq!(trial(&neg_wall).err().unwrap().code, "TRIAL_WALL_SECONDS_NEGATIVE");
    }

    #[test]
    fn wol_02_render_exact_preserves_30_place_terminating_decimal() {
        let numer = BigInt::from_str("100000000000000000000000000001").unwrap();
        let denom = ten_pow(30);
        let x = Q::new(numer, denom);
        let rendered = render_exact(&x);
        assert_eq!(rendered, "0.100000000000000000000000000001");
        assert_eq!(parse_text(&rendered), Some(x));
    }

    #[test]
    fn rounds_executed_and_loop_measurement_are_exact() {
        let payload = json!({
            "trials": [
                {"arm": "a", "task": "t1", "success": true, "cost_usd": "0.01", "wall_seconds": "1", "tokens": 10, "defect_reduction": 4, "rounds_executed": 3},
                {"arm": "a", "task": "t2", "success": true, "cost_usd": "0.01", "wall_seconds": "1", "tokens": 10, "defect_reduction": 2, "rounds_executed": 2}
            ]
        });
        let summary = summarize_op(&payload).unwrap();
        let arm = &summary.as_array().unwrap()[0];
        let rendered = render_arm_op(&json!({"arm": arm})).unwrap();
        assert_eq!(rendered["total_defect_reduction"], json!(6));
        assert_eq!(rendered["total_rounds_executed"], json!(5));
        assert_eq!(rendered["mean_defect_reduction"], json!("3"));
        assert_eq!(rendered["mean_rounds_executed"], json!("2.5"));

        let loop_res = measure_loop_op(&json!({
            "outcome": {
                "status": "CLEAN_PASS",
                "rounds_executed": 3,
                "initial_defects": 4,
                "final_defects": 0,
                "defect_reduction": 4
            }
        }))
        .unwrap();
        assert_eq!(loop_res["loop_status"], json!("CLEAN_PASS"));
        assert_eq!(loop_res["rounds_executed"], json!(3));
        assert_eq!(loop_res["defect_reduction"], json!(4));
        assert_eq!(loop_res["resolved_all"], json!(true));
    }

    fn marginal(payload: Value) -> Value {
        execute("yardstick_seat_marginal", &payload).expect("op is dispatched").expect("payload admitted")
    }

    /// `claim` is one character; its digest stand-in is that character repeated 64 times (the op checks shape, not content).
    fn finding(scope: &str, claim: char, status: &str) -> Value {
        json!({"claim_sha256": claim.to_string().repeat(64), "scope": {"kind": "file", "path": scope},
               "candidate_sha256": "c1", "adjudication": {"status": status}})
    }

    fn seat(role: &str, communication: &str, findings: Vec<Value>) -> Value {
        json!({"role_id": role, "communication": communication, "worker": "w", "model": "m", "findings": findings})
    }

    #[test]
    fn seat_marginal_is_the_reproduced_keys_only_that_seat_raised() {
        let run = json!({"run_id": "r1", "contributions": [
            seat("azazello", "pfp", vec![finding("a.rs", 'a', "REPRODUCED"), finding("b.rs", 'b', "REPRODUCED")]),
            seat("koroviev", "pfp", vec![finding("b.rs", 'b', "REPRODUCED"), finding("c.rs", 'c', "REFUTED")]),
            seat("hella", "deterministic", vec![finding("d.rs", 'd', "REPRODUCED")]),
        ]});
        let out = marginal(json!({"min_settled_runs": 1, "runs": [run]}));
        let row = |role: &str| out["seats"].as_array().unwrap().iter().find(|r| r["role_id"] == role).cloned().unwrap();
        assert_eq!((row("azazello")["marginal_reproduced"].as_u64(), row("azazello")["status"].as_str()), (Some(1), Some("MEASURED")));
        assert_eq!((row("koroviev")["marginal_reproduced"].as_u64(), row("koroviev")["refuted_raised"].as_u64()), (Some(0), Some(1)));
        assert_eq!(out["seats"].as_array().unwrap().len(), 2);
        assert_eq!((out["excluded_non_model_contributions"].as_u64(), out["counterfactual"].as_str()), (Some(1), Some("ACCOUNTING_ONLY")));
    }

    #[test]
    fn an_open_finding_unsettles_the_run_and_the_floor_decides_measured() {
        let open = json!({"run_id": "r2", "contributions": [seat("azazello", "pfp", vec![finding("a.rs", 'a', "OPEN")])]});
        let settled = json!({"run_id": "r3", "contributions": [seat("azazello", "pfp", vec![finding("a.rs", 'a', "REPRODUCED")])]});
        let out = marginal(json!({"min_settled_runs": 2, "runs": [open, settled]}));
        let row = &out["seats"][0];
        assert_eq!((row["runs_present"].as_u64(), row["settled_runs"].as_u64(), row["open_raised"].as_u64()), (Some(2), Some(1), Some(1)));
        assert_eq!((row["marginal_per_settled_run"].as_str(), row["status"].as_str()), (Some("1"), Some("INSUFFICIENT_EVIDENCE")));
    }

    #[test]
    fn seat_marginal_refuses_floats_unknown_statuses_conflicts_and_a_missing_floor() {
        let ok = json!({"run_id": "r", "contributions": [seat("azazello", "pfp", vec![finding("a.rs", 'a', "REPRODUCED")])]});
        let refused = |payload: Value| execute("yardstick_seat_marginal", &payload).unwrap().unwrap_err().code;
        assert_eq!(refused(json!({"runs": [ok.clone()]})), "SEAT_MARGINAL_FLOOR_REQUIRED");
        assert_eq!(refused(json!({"min_settled_runs": number("1.0"), "runs": [ok.clone()]})), "SEAT_MARGINAL_FLOOR_REQUIRED");
        let unknown = json!({"run_id": "r", "contributions": [seat("azazello", "pfp", vec![finding("a.rs", 'a', "CONFIRMED")])]});
        assert_eq!(refused(json!({"min_settled_runs": 1, "runs": [unknown]})), "SEAT_ADJUDICATION_UNKNOWN");
        let conflict = json!({"run_id": "r", "contributions": [
            seat("azazello", "pfp", vec![finding("a.rs", 'a', "REPRODUCED")]),
            seat("koroviev", "pfp", vec![finding("a.rs", 'a', "REFUTED")])]});
        assert_eq!(refused(json!({"min_settled_runs": 1, "runs": [conflict]})), "SEAT_ADJUDICATION_CONFLICT");
        let mut anonymous = finding("a.rs", 'a', "REPRODUCED");
        anonymous.as_object_mut().unwrap().remove("claim_sha256");
        let no_id = json!({"run_id": "r", "contributions": [seat("azazello", "pfp", vec![anonymous])]});
        assert_eq!(refused(json!({"min_settled_runs": 1, "runs": [no_id]})), "SEAT_FINDING_IDENTITY_REQUIRED");
    }

    #[test]
    fn seat_marginal_counts_a_finding_once_and_distinct_claims_at_one_location_separately() {
        // Review of 6ed9208be, P2b: identity is the claim; scope and candidate are only where it was raised.
        let run = json!({"run_id": "r1", "contributions": [
            seat("azazello", "pfp", vec![finding("a.rs", 'a', "REPRODUCED"), finding("a.rs", 'a', "REPRODUCED"), finding("a.rs", 'b', "REPRODUCED")]),
        ]});
        let row = &marginal(json!({"min_settled_runs": 1, "runs": [run]}))["seats"][0];
        assert_eq!((row["reproduced_raised"].as_u64(), row["marginal_reproduced"].as_u64()), (Some(2), Some(2)));
    }

    #[test]
    fn seat_marginal_does_not_conflict_a_reproduced_and_a_refuted_claim_at_one_location() {
        let run = json!({"run_id": "r1", "contributions": [
            seat("azazello", "pfp", vec![finding("a.rs", 'a', "REPRODUCED")]),
            seat("koroviev", "pfp", vec![finding("a.rs", 'b', "REFUTED")]),
        ]});
        let out = marginal(json!({"min_settled_runs": 1, "runs": [run]}));
        let row = |role: &str| out["seats"].as_array().unwrap().iter().find(|r| r["role_id"] == role).cloned().unwrap();
        assert_eq!((row("azazello")["marginal_reproduced"].as_u64(), row("koroviev")["refuted_raised"].as_u64()), (Some(1), Some(1)));
    }
}
