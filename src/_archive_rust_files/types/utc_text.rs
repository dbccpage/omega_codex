//! One text form for a UTC instant: `YYYY-MM-DDTHH:MM:SS.ffffffZ`, always
//! 27 bytes, always UTC, always six fractional digits.
//!
//! The fixed width makes byte order equal time order, so a sorted column or
//! a `>= start AND < end` range over this text is a range over time. Every
//! other spelling is refused by [`check`]: a space for the `T`, `" UTC"`, an
//! offset (even `+00:00`), a lower-case `z`, fewer or more fractional digits,
//! a seconds-only `Z` form, and impossible dates. A reader that wants an
//! instant gets integer Unix microseconds, never a float.
//!
//! Writers with a `chrono` clock format with [`CHRONO_FORMAT`]; writers with
//! an integer clock call [`from_unix_micros`]. AuthorityEffect: None.

/// The byte length of every canonical UTC text.
pub const UTC_TEXT_LEN: usize = 27;

/// The `chrono` format string that writes the canonical form from a
/// `DateTime<Utc>`.
pub const CHRONO_FORMAT: &str = "%Y-%m-%dT%H:%M:%S%.6fZ";

const MICROS_PER_SECOND: u64 = 1_000_000;
const SECONDS_PER_DAY: u64 = 86_400;
/// 9999-12-31T23:59:59.999999Z, the last instant four year digits hold.
pub const MAX_UNIX_MICROS: u64 = 253_402_300_799_999_999;

/// Why a text is not a canonical UTC instant.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum UtcTextError {
    /// The text is not 27 bytes long. Only the length is kept, so a refusal
    /// never copies an input of attacker-chosen size.
    #[error("UTC_TEXT_SHAPE: {0} bytes, not the 27 of YYYY-MM-DDTHH:MM:SS.ffffffZ")]
    Length(usize),
    #[error("UTC_TEXT_SHAPE: {0:?} is not YYYY-MM-DDTHH:MM:SS.ffffffZ")]
    Shape(String),
    #[error("UTC_TEXT_INVALID: {0:?} names no instant")]
    Invalid(String),
    #[error("UTC_TEXT_BEFORE_EPOCH: {0:?} is before 1970-01-01")]
    BeforeEpoch(String),
    #[error("UTC_TEXT_OUT_OF_RANGE: {0} microseconds is past year 9999")]
    OutOfRange(u64),
}

impl UtcTextError {
    /// The stable refusal code.
    pub fn code(&self) -> &'static str {
        match self {
            Self::Length(_) | Self::Shape(_) => "UTC_TEXT_SHAPE",
            Self::Invalid(_) => "UTC_TEXT_INVALID",
            Self::BeforeEpoch(_) => "UTC_TEXT_BEFORE_EPOCH",
            Self::OutOfRange(_) => "UTC_TEXT_OUT_OF_RANGE",
        }
    }
}

fn digits(bytes: &[u8]) -> Option<u64> {
    bytes.iter().try_fold(0u64, |n, b| {
        b.is_ascii_digit().then(|| n * 10 + u64::from(b - b'0'))
    })
}

fn is_leap(year: u64) -> bool {
    (year % 4 == 0 && year % 100 != 0) || year % 400 == 0
}

fn month_days(year: u64, month: u64) -> u64 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if is_leap(year) => 29,
        2 => 28,
        _ => 0,
    }
}

/// Days from 1970-01-01 to a proleptic Gregorian date, for year >= 1970.
fn days_from_civil(year: u64, month: u64, day: u64) -> u64 {
    let (y, m) = if month <= 2 {
        (year - 1, month + 9)
    } else {
        (year, month - 3)
    };
    let era = y / 400;
    let yoe = y - era * 400;
    let doy = (153 * m + 2) / 5 + day - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

/// Read a canonical UTC text as integer Unix microseconds. Anything that is
/// not exactly the canonical form is refused; nothing is normalised.
pub fn check(text: &str) -> Result<u64, UtcTextError> {
    let b = text.as_bytes();
    if b.len() != UTC_TEXT_LEN {
        return Err(UtcTextError::Length(b.len()));
    }
    let shape = b[4] == b'-'
        && b[7] == b'-'
        && b[10] == b'T'
        && b[13] == b':'
        && b[16] == b':'
        && b[19] == b'.'
        && b[26] == b'Z';
    let shape_err = || UtcTextError::Shape(text.to_owned());
    if !shape {
        return Err(shape_err());
    }
    let field = |from: usize, to: usize| digits(&b[from..to]).ok_or_else(shape_err);
    let (year, month, day) = (field(0, 4)?, field(5, 7)?, field(8, 10)?);
    let (hour, minute, second, micros) = (
        field(11, 13)?,
        field(14, 16)?,
        field(17, 19)?,
        field(20, 26)?,
    );
    let valid = year >= 1
        && (1..=month_days(year, month)).contains(&day)
        && hour < 24
        && minute < 60
        && second < 60;
    if !valid {
        return Err(UtcTextError::Invalid(text.to_owned()));
    }
    if year < 1970 {
        return Err(UtcTextError::BeforeEpoch(text.to_owned()));
    }
    let seconds =
        days_from_civil(year, month, day) * SECONDS_PER_DAY + hour * 3600 + minute * 60 + second;
    Ok(seconds * MICROS_PER_SECOND + micros)
}

/// Write integer Unix microseconds in the canonical form.
pub fn from_unix_micros(micros: u64) -> Result<String, UtcTextError> {
    if micros > MAX_UNIX_MICROS {
        return Err(UtcTextError::OutOfRange(micros));
    }
    let (seconds, fraction) = (micros / MICROS_PER_SECOND, micros % MICROS_PER_SECOND);
    let (days, rem) = (seconds / SECONDS_PER_DAY, seconds % SECONDS_PER_DAY);
    let z = days + 719_468;
    let era = z / 146_097;
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + u64::from(month <= 2);
    Ok(format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}.{fraction:06}Z",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    ))
}

/// Write integer Unix seconds in the canonical form (fraction `.000000`).
pub fn from_unix_seconds(seconds: u64) -> Result<String, UtcTextError> {
    seconds
        .checked_mul(MICROS_PER_SECOND)
        .ok_or(UtcTextError::OutOfRange(u64::MAX))
        .and_then(from_unix_micros)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_instants_round_trip() {
        for (micros, text) in [
            (0, "1970-01-01T00:00:00.000000Z"),
            (1_700_000_000_000_000, "2023-11-14T22:13:20.000000Z"),
            (951_782_400_000_001, "2000-02-29T00:00:00.000001Z"),
            (MAX_UNIX_MICROS, "9999-12-31T23:59:59.999999Z"),
        ] {
            assert_eq!(from_unix_micros(micros).unwrap(), text);
            assert_eq!(check(text).unwrap(), micros, "{text}");
        }
        assert_eq!(
            from_unix_micros(MAX_UNIX_MICROS + 1).unwrap_err().code(),
            "UTC_TEXT_OUT_OF_RANGE"
        );
    }

    #[test]
    fn every_other_spelling_is_refused() {
        for bad in [
            "2026-10-04 12:00:00 UTC",
            "2026-10-04T12:00:00Z",
            "2026-10-04T12:00:00.000000+00:00",
            "2026-10-04T12:00:00.000000z",
            "2026-10-04T12:00:00.000Z",
            "2026-10-04T12:00:00.0000000Z",
            "2026-10-04 12:00:00.000000Z",
            "20261004T120000Z",
            "2026-1-04T12:00:00.000000Z",
            "+2026-10-04T12:00:00.00000Z",
            "",
        ] {
            assert_eq!(check(bad).unwrap_err().code(), "UTC_TEXT_SHAPE", "{bad}");
        }
        for bad in [
            "2023-02-29T00:00:00.000000Z",
            "2026-13-01T00:00:00.000000Z",
            "0000-01-01T00:00:00.000000Z",
            "2026-01-01T24:00:00.000000Z",
            "2026-01-01T00:00:60.000000Z",
            "2026-04-31T00:00:00.000000Z",
        ] {
            assert_eq!(check(bad).unwrap_err().code(), "UTC_TEXT_INVALID", "{bad}");
        }
        assert_eq!(
            check("1969-12-31T23:59:59.999999Z").unwrap_err().code(),
            "UTC_TEXT_BEFORE_EPOCH"
        );
    }

    #[test]
    fn a_wrong_length_keeps_only_the_length() {
        let huge = "9".repeat(4 * 1024 * 1024);
        assert_eq!(check(&huge).unwrap_err(), UtcTextError::Length(huge.len()));
        assert!(check(&huge).unwrap_err().to_string().len() < 80);
    }

    #[test]
    fn byte_order_is_time_order() {
        let instants = [
            0,
            1,
            999_999,
            1_000_000,
            86_399_999_999,
            86_400_000_000,
            1_700_000_000_000_000,
        ];
        let texts: Vec<String> = instants
            .iter()
            .map(|m| from_unix_micros(*m).unwrap())
            .collect();
        let mut sorted = texts.clone();
        sorted.sort();
        assert_eq!(texts, sorted);
    }

    #[test]
    fn every_day_from_1970_to_2100_round_trips() {
        let end =
            check("2100-12-31T00:00:00.000000Z").unwrap() / MICROS_PER_SECOND / SECONDS_PER_DAY;
        for day in 0..=end {
            let micros = day * SECONDS_PER_DAY * MICROS_PER_SECOND + 43_200_123_456;
            assert_eq!(check(&from_unix_micros(micros).unwrap()).unwrap(), micros);
        }
    }
}
