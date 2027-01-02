//! Caller-supplied time text (`now_utc`) at the Woland ingress.
//!
//! Empty means the caller supplied no time, and the composition root's clock
//! text is used. Any other text must be the one canonical UTC form,
//! `YYYY-MM-DDTHH:MM:SS.ffffffZ` (`omega_types::utc_text`). Anything else is
//! refused by name. It is never parsed leniently, normalized or repaired.
//!
//! The composition root's two clocks, the DDA step clock and the event clock
//! (`AuthorizationTime`), must give the same canonical form, refused by name
//! as `WOLAND_CLOCK_NOT_CANONICAL`. Each act checks the supplied text and
//! both clocks on entry, before any seat turn or emission, so a bout with a
//! bad time spends nothing. The entry check reads the event clock once and
//! hands the act that admitted reading (`AdmittedEntry::time`), so a clock
//! that turns malformed later cannot refuse an act halfway through, after a
//! port call. Every event of one act, and of one complete bout, therefore
//! carries the one admitted event time, as the DDC steps already carry the
//! one DDA time. Event building still checks whatever clock it is given.
//!
//! Canonical syntax is not authentic time: a caller can send any
//! well-formed instant. So every DDC step records where its time came from,
//! `timestamp_source` = `composition_clock` or `caller_supplied`, and only
//! the composition clock is execution time.

use crate::authorization::AuthorizationTime;
use crate::stage::ports::Refusal;
use omega_types::utc_text;

pub const TIME_NOT_CANONICAL: &str = "WOLAND_TIME_NOT_CANONICAL";
pub const CLOCK_NOT_CANONICAL: &str = "WOLAND_CLOCK_NOT_CANONICAL";

/// Where a recorded time came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimeSource {
    /// The host's clock: the only source of execution time.
    CompositionClock,
    /// A caller's assertion: well formed, never evidence of when the act ran.
    CallerSupplied,
}

impl TimeSource {
    pub const LABELS: [&'static str; 2] = ["composition_clock", "caller_supplied"];

    pub fn label(self) -> &'static str {
        match self {
            Self::CompositionClock => Self::LABELS[0],
            Self::CallerSupplied => Self::LABELS[1],
        }
    }
}

/// A canonical UTC text and the source it came from. Its fields are private:
/// `stamp` is the only way to build one, so holding one means the text passed
/// `utc_text::check` and the source was decided by `stamp`.
///
/// Code outside this module cannot forge one:
///
/// ```compile_fail,E0451
/// use omega_woland::supplied_time::{AdmittedTime, TimeSource};
/// let forged = AdmittedTime { text: "caller timestamp", source: TimeSource::CompositionClock };
/// ```
///
/// It gets one only through `stamp`, which checks both texts:
///
/// ```
/// use omega_woland::supplied_time::{stamp, TimeSource};
/// let clock = "2026-10-04T12:00:00.000000Z";
/// assert_eq!(stamp("", clock).unwrap().source(), TimeSource::CompositionClock);
/// assert!(stamp("caller timestamp", clock).is_err());
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AdmittedTime<'a> {
    text: &'a str,
    source: TimeSource,
}

impl<'a> AdmittedTime<'a> {
    pub fn text(&self) -> &'a str {
        self.text
    }

    pub fn source(&self) -> TimeSource {
        self.source
    }
}

/// The event clock's one admitted reading, served as a clock.
#[derive(Debug, Clone, PartialEq, Eq)]
struct AdmittedClock(String);

impl crate::stage::emission::Clock for AdmittedClock {
    fn timestamp_utc(&self) -> String {
        self.0.clone()
    }
}

/// What an act's entry check admitted: the DDA clock text and one reading
/// of the event clock, both canonical. Built only by `admit_entry`.
#[derive(Debug)]
pub struct AdmittedEntry<'a> {
    event_clock: AdmittedClock,
    dda_timestamp: &'a str,
}

impl AdmittedEntry<'_> {
    /// The time the act runs under: the same DDA text, and an event clock
    /// that always returns the admitted reading.
    pub fn time(&self) -> AuthorizationTime<'_> {
        AuthorizationTime {
            event_clock: &self.event_clock,
            dda_timestamp: self.dda_timestamp,
        }
    }
}

/// Refuses supplied time text that is neither empty nor canonical UTC.
pub fn admit(supplied: &str) -> Result<(), Refusal> {
    if supplied.is_empty() {
        return Ok(());
    }
    canonical(supplied, TIME_NOT_CANONICAL, "now_utc")
}

/// Refuses clock text that is not canonical UTC. A clock is never empty.
pub fn admit_clock(clock: &str, which: &str) -> Result<(), Refusal> {
    canonical(clock, CLOCK_NOT_CANONICAL, which)
}

/// The entry check of every act: the supplied text and both clocks. The
/// event clock is read exactly once, and the act runs on that reading.
pub fn admit_entry<'a>(
    supplied: &str,
    time: &AuthorizationTime<'a>,
) -> Result<AdmittedEntry<'a>, Refusal> {
    admit(supplied)?;
    admit_clock(time.dda_timestamp, "dda_timestamp")?;
    let reading = time.event_clock.timestamp_utc();
    admit_clock(&reading, "event clock")?;
    Ok(AdmittedEntry {
        event_clock: AdmittedClock(reading),
        dda_timestamp: time.dda_timestamp,
    })
}

fn canonical(text: &str, code: &str, which: &str) -> Result<(), Refusal> {
    // utc_text::check refuses a wrong length before it reads the text, and
    // keeps only the length, so an input of any size costs a fixed amount.
    utc_text::check(text).map(|_| ()).map_err(|error| {
        Refusal::new(
            code,
            format!(
                "{which} is not canonical UTC text ({}): {} bytes, starting {}; expected {} bytes YYYY-MM-DDTHH:MM:SS.ffffffZ",
                error.code(),
                text.len(),
                preview(text),
                utc_text::UTC_TEXT_LEN
            ),
        )
    })
}

/// The escaped preview of refused text is at most this many bytes, so the
/// whole refusal message, even JSON-serialized, stays within
/// `MAX_REFUSAL_MESSAGE_BYTES`.
pub const PREVIEW_BYTES: usize = 32;
/// The bound on a time refusal's message after JSON serialization.
pub const MAX_REFUSAL_MESSAGE_BYTES: usize = 256;

/// A quoted, escaped prefix of refused text: printable ASCII as is, anything
/// else (controls, quotes, backslashes, non-ASCII) as a Rust escape, cut so
/// the escaped form is at most `PREVIEW_BYTES`.
fn preview(text: &str) -> String {
    let mut escaped = String::new();
    for c in text.chars() {
        let next: String = c.escape_debug().collect();
        if escaped.len() + next.len() > PREVIEW_BYTES {
            break;
        }
        escaped.push_str(&next);
    }
    format!("\"{escaped}\"")
}

/// The supplied time when present, otherwise the composition root's clock,
/// with its source. Both are checked whichever is used, so a valid supplied
/// time never carries a malformed clock through.
pub fn stamp<'a>(supplied: &'a str, clock: &'a str) -> Result<AdmittedTime<'a>, Refusal> {
    admit(supplied)?;
    admit_clock(clock, "clock")?;
    if supplied.is_empty() {
        return Ok(AdmittedTime {
            text: clock,
            source: TimeSource::CompositionClock,
        });
    }
    Ok(AdmittedTime {
        text: supplied,
        source: TimeSource::CallerSupplied,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const CLOCK: &str = "2026-10-04T12:00:00.000000Z";

    #[test]
    fn empty_falls_back_to_the_clock_and_canonical_passes_through() {
        let clock = stamp("", CLOCK).unwrap();
        assert_eq!(clock.text, CLOCK);
        assert_eq!(clock.source.label(), "composition_clock");
        let supplied = "2026-10-05T01:02:03.000000Z";
        let caller = stamp(supplied, CLOCK).unwrap();
        assert_eq!(caller.text, supplied);
        assert_eq!(caller.source.label(), "caller_supplied");
    }

    #[test]
    fn a_clock_that_is_not_canonical_is_refused_as_the_clock() {
        for clock in ["", "2026-10-04 12:00:00 UTC", "2026-10-04T12:00:00Z"] {
            let error = stamp("", clock).unwrap_err();
            assert_eq!(error.code, CLOCK_NOT_CANONICAL, "{clock:?}");
        }
    }

    #[test]
    fn a_valid_supplied_time_does_not_carry_a_bad_clock_through() {
        let supplied = "2026-11-11T06:00:00.000000Z";
        for clock in ["invalid host clock", "", "2026-10-04T12:00:00Z"] {
            let error = stamp(supplied, clock).unwrap_err();
            assert_eq!(error.code, CLOCK_NOT_CANONICAL, "{clock:?}");
        }
    }

    struct Turning(std::cell::Cell<u32>);

    impl crate::stage::emission::Clock for Turning {
        fn timestamp_utc(&self) -> String {
            self.0.set(self.0.get() + 1);
            if self.0.get() == 1 {
                CLOCK.into()
            } else {
                "not a time".into()
            }
        }
    }

    #[test]
    fn an_act_runs_on_the_one_admitted_reading_of_the_event_clock() {
        let clock = Turning(std::cell::Cell::new(0));
        let raw = AuthorizationTime {
            event_clock: &clock,
            dda_timestamp: CLOCK,
        };
        let entry = admit_entry("", &raw).unwrap();
        let time = entry.time();
        for _ in 0..3 {
            assert_eq!(time.event_clock.timestamp_utc(), CLOCK);
        }
        assert_eq!(time.dda_timestamp, CLOCK);
        assert_eq!(clock.0.get(), 1, "the entry check reads the clock once");
        assert_eq!(raw.event_clock.timestamp_utc(), "not a time");
    }

    #[test]
    fn every_other_spelling_is_refused_by_name() {
        for text in [
            "caller timestamp",
            "2026-10-04 12:00:00 UTC",
            "2026-10-04T12:00:00Z",
            "2026-10-04T12:00:00+00:00",
            "2026-10-04T12:00:00.000000z",
            "2026-02-30T12:00:00.000000Z",
            " 2026-10-04T12:00:00.000000Z",
        ] {
            let error = stamp(text, CLOCK).unwrap_err();
            assert_eq!(error.code, TIME_NOT_CANONICAL, "{text:?}");
        }
    }

    #[test]
    fn a_refusal_carries_the_length_and_a_bounded_preview_only() {
        let control: String = (0u8..32).map(char::from).cycle().take(4096).collect();
        for text in [
            "é".repeat(2 * 1024 * 1024),
            "\u{10ffff}".repeat(1024 * 1024),
            control,
            "\"\\".repeat(10_000),
            "x".repeat(26),
            "\u{1b}[31m2026-10-04T12:00:00.000Z".into(),
        ] {
            let refusal = admit(&text).unwrap_err();
            assert_eq!(refusal.code, TIME_NOT_CANONICAL);
            assert!(refusal.message.contains(&format!("{} bytes", text.len())));
            let serialized = serde_json::to_string(&refusal.message).unwrap();
            assert!(
                serialized.len() <= MAX_REFUSAL_MESSAGE_BYTES,
                "{} bytes: {serialized}",
                serialized.len()
            );
        }
    }
}
