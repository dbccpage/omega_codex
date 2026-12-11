use crate::exact;
use num_bigint::BigInt;
use num_rational::BigRational;
use serde_json::{json, Number, Value};
use std::str::FromStr;

fn integer(value: &Value) -> Result<BigInt, String> {
    let number = value.as_number().ok_or("INTEGER_REQUIRED")?;
    BigInt::from_str(number.as_str()).map_err(|_| "INTEGER_REQUIRED".into())
}

pub(super) fn parse(value: &Value) -> Result<BigRational, String> {
    if let Some(map) = value.as_object() {
        exact(map, &["n", "d"])?;
        let numerator = integer(&map["n"])?;
        let denominator = integer(&map["d"])?;
        if denominator == BigInt::from(0) {
            return Err("ZERO_DENOMINATOR".into());
        }
        Ok(BigRational::new(numerator, denominator))
    } else {
        Ok(BigRational::from_integer(integer(value)?))
    }
}

fn json_integer(number: &BigInt) -> Result<Number, String> {
    Number::from_str(&number.to_string()).map_err(|error| error.to_string())
}

pub(super) fn encode(value: &BigRational, rational: bool) -> Result<Value, String> {
    let n = json_integer(value.numer())?;
    if rational {
        Ok(json!({"n":n, "d":json_integer(value.denom())?}))
    } else {
        Ok(Value::Number(n))
    }
}
