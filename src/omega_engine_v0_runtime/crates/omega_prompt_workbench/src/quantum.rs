//! The quantum-information view of a prompt (Gate A, readings R1, R2, R4, R5).
//!
//! AuthorityEffect: None. Pure functions: no HTTP, no clock, no environment, no
//! provider, no file access. This file contains no floating-point token and no
//! float literal (the f64 contract gate must stay clean): the floating-point
//! diagnostics come out of the already-sealed
//! `omega_engines::quantum::prompt_density` (`observe`, `compare`) and are passed
//! through and serialised without naming the float type; every tolerance is
//! decided in integer arithmetic on the IEEE bits; every exact reading is
//! computed over the rationals from the integer twin `observe_counts`.
//!
//! # Dependency lines this file needs in `Cargo.toml`
//!
//! ```toml
//! [dependencies]
//! omega_engines = { path = "../../omega_engine/crates_rs/omega_engines" }
//! omega_number_theory = { path = "../../omega_engine/crates_rs/omega_number_theory" }
//! num-bigint = "0.4"
//! num-traits = "0.2"
//! serde = { version = "1", features = ["derive"] }
//! serde_json = { version = "1" }
//! [dev-dependencies]
//! omega_quantum_physics = { path = "../../omega_engine/crates_rs/omega_quantum_physics" }
//! omega_finite_probability = { path = "../../omega_engine/crates_rs/omega_finite_probability" }
//! ```
//!
//! # Public API
//!
//! * [`read`] `(seed, edited_seed, system_prompt, user_prompt) -> QuantumReading`:
//!   the whole view, serde-serialisable (schema [`SCHEMA`]). Never fails and never
//!   panics on caller text: a reading that cannot be made is returned with
//!   `status: "NOT_APPLICABLE"` or `"UNAVAILABLE"` and a `reason`.
//! * [`seed_density`] (R1), [`edit_displacement`] (R2), [`section_separation`]
//!   (R4), [`exact_purity`] and [`exact_overlap`] (R5): the parts of [`read`].
//! * [`exact`]: [`exact::ExactState`] (purity, Hilbert-Schmidt overlap and distance,
//!   fidelity when both states are pure), [`exact::log2_enclosure`] (a certified
//!   rational interval for a base-2 logarithm), the rational and decimal
//!   renderings ([`exact::rational_text`], [`exact::decimal_text`]).
//! * [`bits_below_pow10`], [`float_text`], [`rational_of_bits`]: integer-only
//!   handling of the sealed floating-point values.
//!
//! Every [`Reading`] carries `id`, `title`, `numeric_kind` (floating-point
//! diagnostic or exact rational), `status`, `reason`, `carrier`, `label`,
//! `what_this_is_not`, `tolerance_note` and `data`. The user interface shows these
//! texts as they are and draws only the values in `data`.
//!
//! Not offered, and said so in [`QuantumReading::not_offered`]: partial trace,
//! entanglement, MUB, POVM and Bloch readings (the 128 coordinates are SHA-256
//! buckets, so there is no tensor split and no measurement basis). R3, a
//! floating-point fidelity, is not computed: it would need a larger float seal.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use omega_engines::quantum::prompt_density::{
    compare, observe, observe_counts, ObservationStatus, PromptDensityReport, DEFAULT_DIM,
};
use omega_number_theory::Rational;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

pub const SCHEMA: &str = "omega.pfp.workbench-quantum.v1";
/// The role and field label every reading observes under (same as the engine's
/// `density::observe_text`), so the profiles are always compatible.
pub const FIELD: &str = "text";
pub const NUMERIC_FLOAT: &str = "floating-point diagnostic (f64), not a certified value";
pub const NUMERIC_EXACT: &str = "exact rational arithmetic";
/// QJSD below 10^-QJSD_ZERO_POW10 bits is shown as zero within tolerance.
pub const QJSD_ZERO_POW10: u32 = 8;
/// Eigenvalues at or below 10^-SPECTRUM_ZERO_POW10 count as zero (`spectrum_tolerance`).
pub const SPECTRUM_ZERO_POW10: u32 = 10;
/// Fractional bits of the certified Renyi-2 interval.
pub const RENYI_FRACTION_BITS: u32 = 40;
/// Decimal places of the truncated decimal renderings of exact values.
pub const DECIMAL_PLACES: u32 = 12;
/// A floating-point purity that differs from the exact one by more than this
/// (1e-12) is reported as a disagreement.
pub const PURITY_AGREEMENT_POW10: u32 = 12;

const ZERO_WITHIN_TOLERANCE_QJSD: &str = "0 within tolerance (< 1e-8 bits)";
const ZERO_WITHIN_TOLERANCE_EIGEN: &str = "0 within tolerance (< 1e-10)";

pub const CARRIER: &str = "A real symmetric 128 x 128 matrix rho of trace 1 and rank at most 16 \
(entropy at most 4 bits), built from the text's whitespace-delimited words: up to 16 consecutive \
slices, each slice an integer count vector over 128 SHA-256 buckets of the features field, word, \
word position and adjacent word pair, normalised to unit length; rho is their mixture weighted by \
each slice's share of the words (profile ordered-sha256-density-v1). Every reading is about this \
byte/word representation, not about the text's meaning.";

const TOLERANCE_FLOAT: &str =
    "Floating-point diagnostic (f64); not a certified value. Eigenvalues \
at or below 1e-10 are counted as zero (numerical_rank). Divergences under 1e-8 bits are \
floating-point noise and are shown as \"0 within tolerance\", never as a bare exact 0.";
const TOLERANCE_EXACT: &str =
    "Exact rational arithmetic over the integer feature counts; there is \
no tolerance. Decimals are truncated by integer long division (a trailing ellipsis means more \
digits follow), never rounded. An interval is certified: the true value lies between its ends.";

const R1_LABEL: &str = "Byte-feature density of your text (a representation, not its meaning). \
Spectrum: eigenvalues of rho, which sum to 1. Purity Tr rho^2: 1 when every slice hashes to the \
same direction, lower when slices differ. Entropy (bits, at most 4): how different the slices' \
feature vectors are from one another. Effective rank 2^entropy: the number of equally weighted, \
mutually orthogonal slices with the same entropy.";
const R1_NOT: &str = "Not the meaning of the text and not uncertainty about its meaning: byte \
entropy is not semantic uncertainty. A pure state does not mean the prompt has one unambiguous \
meaning. Says nothing about truth, quality, safety or agreement. Hash collisions are possible.";

const R2_LABEL: &str = "How far this edit moved the byte-feature density (QJSD, 0-1 bits). It is \
0 only when the two density operators are equal (on this hashed-token representation, where hash \
collisions can make different texts equal); equal eigenvalues are not enough. It is 1 when their \
supports are orthogonal. It is position-sensitive: inserting words near the start moves it more \
than the same words at the end.";
const R2_NOT: &str = "Not a measure of changed meaning and not a quality score: it measures \
change in token structure and position. A small early insertion can move it a lot.";

const R4_LABEL: &str = "Section separation (bits): how distinguishable the system prompt's and \
the user prompt's byte-feature densities are, as two equally weighted sections. It is the Holevo \
quantity of the label-and-feature state and equals the QJSD of the two densities.";
const R4_NOT: &str = "Not entanglement and not a split of meaning: the 128 coordinates are hash \
buckets, so there is no tensor split of the carrier; the only bipartite object is a section \
label next to the feature space. It does not say which section is better.";

const R5_PURITY_LABEL: &str = "Exact purity Tr rho^2 of each text's density, computed from the \
integer feature counts as a rational number, with a certified interval for the Renyi-2 entropy \
-log2 Tr rho^2. Shown beside, and checked against, the floating-point purity.";
const R5_OVERLAP_LABEL: &str = "Exact Hilbert-Schmidt overlap Tr(rho sigma) of two densities and \
the exact squared distance Tr rho^2 + Tr sigma^2 - 2 Tr(rho sigma), which is 0 exactly when the \
two density operators are equal. The fidelity is given exactly when both states are pure (then it \
equals the overlap); otherwise the overlap is a lower bound and the fidelity is not computed.";
const R5_NOT: &str = "Exact for this integer-count model of the representation only; it is not \
a measure of meaning, truth or quality, and hash collisions still make different texts equal. It \
does not replace the floating-point reading; it is a check on it.";

pub const NOT_OFFERED: &str = "Not offered: partial trace, entanglement, mutually unbiased bases, \
POVM and Bloch readings. The 128 coordinates are SHA-256 buckets, so there is no meaningful tensor \
split of the carrier and no operational measurement basis; such a reading would be an artefact of \
the hashing. \"Superposition of meanings\" and \"branches\" are not implemented constructions here.";
pub const R3_NOT_COMPUTED: &str =
    "R3, a floating-point fidelity between the seed and the edit, is \
not computed: it would need a larger floating-point seal. The exact overlap (R5) is a lower bound \
on it.";

/// One reading, in one uniform shape the page can render.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Reading {
    /// `R1`, `R2`, `R4`, `R5a` or `R5b`.
    pub id: String,
    pub title: String,
    /// [`NUMERIC_FLOAT`] or [`NUMERIC_EXACT`].
    pub numeric_kind: String,
    /// `OBSERVED`, `NOT_APPLICABLE` or `UNAVAILABLE`.
    pub status: String,
    pub reason: Option<String>,
    pub carrier: String,
    pub label: String,
    pub what_this_is_not: String,
    pub tolerance_note: String,
    /// The values. Floats appear only where they were returned by the sealed
    /// density module; exact values are `{exact, decimal}` strings.
    pub data: Value,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct QuantumReading {
    pub schema: String,
    pub authority_effect: String,
    pub carrier: String,
    /// R1: the seed's byte-feature density.
    pub seed_density: Reading,
    /// R2: seed versus the operation-applied copy (`NOT_APPLICABLE` without an edit).
    pub edit_displacement: Reading,
    /// R4: system prompt versus user prompt.
    pub section_separation: Reading,
    /// R5a: exact purity of each text present.
    pub exact_purity: Reading,
    /// R5b: exact overlap, distance and fidelity of the seed/edit and system/user pairs.
    pub exact_overlap: Reading,
    pub not_offered: String,
    pub not_computed: Vec<String>,
}

// ---------------------------------------------------------------------------
// Integer handling of the sealed floating-point values (no float token).
// ---------------------------------------------------------------------------

/// True when the IEEE-754 double with these bits is below `10^-k` (`k <= 18`),
/// decided in integer arithmetic. Sign is ignored; infinities and NaN are not
/// below any tolerance.
pub fn bits_below_pow10(bits: u64, k: u32) -> bool {
    let exponent_field = ((bits >> 52) & 0x7ff) as i32;
    if exponent_field == 0x7ff {
        return false;
    }
    let fraction = bits & ((1u64 << 52) - 1);
    let (mantissa, exponent) = if exponent_field == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1u64 << 52), exponent_field - 1075)
    };
    if mantissa == 0 {
        return true;
    }
    if exponent >= 0 || k > 18 {
        return false;
    }
    let shift = exponent.unsigned_abs();
    shift >= 128 || u128::from(mantissa) * 10u128.pow(k) < (1u128 << shift)
}

/// The exact value of a finite IEEE-754 double given by its bits.
pub fn rational_of_bits(bits: u64) -> Option<Rational> {
    let exponent_field = ((bits >> 52) & 0x7ff) as i32;
    if exponent_field == 0x7ff {
        return None;
    }
    let fraction = bits & ((1u64 << 52) - 1);
    let (mantissa, exponent) = if exponent_field == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1u64 << 52), exponent_field - 1075)
    };
    let m = BigInt::from(mantissa);
    let q = if exponent >= 0 {
        Rational::from_integer(m << exponent.unsigned_abs() as usize)
    } else {
        Rational::new(m, BigInt::one() << exponent.unsigned_abs() as usize)
    };
    Some(if bits >> 63 == 1 { -q } else { q })
}

/// A short display text of a floating-point value given by its bits: four
/// significant digits (rounded), or `"0"` for zero. Not for tolerance decisions.
pub fn float_text(bits: u64) -> String {
    match rational_of_bits(bits) {
        Some(q) => exact::significant_text(&q, 4),
        None => "not finite".to_owned(),
    }
}

/// A floating-point entry of a density report shown with its tolerance rule.
pub(crate) fn tolerant_text(bits: u64, pow10: u32, zero_text: &str) -> String {
    if bits_below_pow10(bits, pow10) {
        zero_text.to_owned()
    } else {
        float_text(bits)
    }
}

// ---------------------------------------------------------------------------
// Exact tier.
// ---------------------------------------------------------------------------

pub mod exact {
    //! Exact readings over the rationals. A state is an ensemble of nonzero
    //! integer vectors `v_i` with weights `w_i` summing to 1, and
    //! `rho = sum_i w_i v_i v_i^T / (v_i . v_i)`.
    //!
    //! * `Tr rho^2 = sum_ij D_i D_j (v_i . v_j)^2`, `D_i = w_i / (v_i . v_i)`.
    //! * `Tr(rho sigma) = sum_ij D_i E_j (v_i . u_j)^2`.
    //! * `|rho - sigma|_HS^2 = Tr rho^2 + Tr sigma^2 - 2 Tr(rho sigma)`, zero
    //!   exactly when `rho = sigma`.
    //! * Pure states (`Tr rho^2 = 1`): fidelity `F = Tr(rho sigma)`. In general
    //!   `F >= Tr(rho sigma)`, because `(sum sqrt l)^2 >= sum l`.

    use super::*;

    /// Reduced decimal-free text: `13/24`, or `3` for an integer.
    pub fn rational_text(q: &Rational) -> String {
        if q.denom().is_one() {
            q.numer().to_string()
        } else {
            format!("{}/{}", q.numer(), q.denom())
        }
    }

    /// Decimal rendering by integer long division, truncated toward zero after
    /// `places` fractional digits; a trailing `…` marks that digits were cut.
    pub fn decimal_text(q: &Rational, places: u32) -> String {
        let negative = q.is_negative();
        let n = q.numer().abs().to_biguint().unwrap_or_default();
        let d = q.denom().to_biguint().unwrap_or_else(BigUint::one);
        let mut text = (&n / &d).to_string();
        let mut remainder = &n % &d;
        if !remainder.is_zero() {
            text.push('.');
            for _ in 0..places {
                remainder *= 10u32;
                text.push_str(&(&remainder / &d).to_string());
                remainder = &remainder % &d;
                if remainder.is_zero() {
                    break;
                }
            }
            if !remainder.is_zero() {
                text.push('…');
            }
        }
        if negative && !(n.is_zero()) {
            format!("-{text}")
        } else {
            text
        }
    }

    fn pow10(k: i64) -> BigUint {
        BigUint::from(10u32).pow(u32::try_from(k.max(0)).unwrap_or(0))
    }

    /// `q` rounded to `sig` significant digits (half up), positional for decimal
    /// exponents -5..=9 and scientific otherwise. `"0"` for zero.
    pub fn significant_text(q: &Rational, sig: u32) -> String {
        if q.is_zero() {
            return "0".to_owned();
        }
        let negative = q.is_negative();
        let n = q.numer().abs().to_biguint().unwrap_or_default();
        let d = q.denom().to_biguint().unwrap_or_else(BigUint::one);
        let mut e = n.to_string().len() as i64 - d.to_string().len() as i64;
        let below = if e >= 0 {
            n < &d * pow10(e)
        } else {
            &n * pow10(-e) < d
        };
        if below {
            e -= 1;
        }
        let s = i64::from(sig) - 1 - e;
        let (num, den) = if s >= 0 {
            (&n * pow10(s), d.clone())
        } else {
            (n.clone(), &d * pow10(-s))
        };
        let mut r = (&num * 2u32 + &den) / (&den * 2u32);
        if r >= pow10(i64::from(sig)) {
            r /= 10u32;
            e += 1;
        }
        let digits = r.to_string();
        let trimmed = digits.trim_end_matches('0');
        let body = if (-5..=9).contains(&e) {
            if e >= 0 {
                let int_len = (e + 1) as usize;
                let padded = format!("{:0<width$}", trimmed, width = int_len);
                let (int_part, frac) = padded.split_at(int_len);
                if frac.is_empty() {
                    int_part.to_owned()
                } else {
                    format!("{int_part}.{frac}")
                }
            } else {
                format!("0.{}{}", "0".repeat((-e - 1) as usize), trimmed)
            }
        } else if trimmed.len() <= 1 {
            format!("{trimmed}e{e}")
        } else {
            format!("{}.{}e{e}", &trimmed[..1], &trimmed[1..])
        };
        if negative {
            format!("-{body}")
        } else {
            body
        }
    }

    /// `{exact, decimal}` for a rational.
    pub fn value(q: &Rational) -> Value {
        json!({"exact": rational_text(q), "decimal": decimal_text(q, DECIMAL_PLACES)})
    }

    /// `2^k <= n/d`?
    fn ge_pow2(n: &BigUint, d: &BigUint, k: i64) -> bool {
        if k >= 0 {
            *n >= (d << k as usize)
        } else {
            (n << (-k) as usize) >= *d
        }
    }

    /// A certified rational interval `[lo, hi]` with `lo <= log2 x <= hi` and
    /// `hi - lo` about `2^-frac_bits` (a little more: the working precision is 128
    /// bits). `None` for `x <= 0`. Every step rounds outward, so the interval is
    /// valid, not approximate.
    pub fn log2_enclosure(x: &Rational, frac_bits: u32) -> Option<(Rational, Rational)> {
        const P: i64 = 128;
        if !x.is_positive() {
            return None;
        }
        let n = x.numer().to_biguint()?;
        let d = x.denom().to_biguint()?;
        let mut k = n.bits() as i64 - d.bits() as i64;
        if !ge_pow2(&n, &d, k) {
            k -= 1;
        }
        let shift = P - k;
        let (num, den) = if shift >= 0 {
            (&n << shift as usize, d)
        } else {
            (n, &d << (-shift) as usize)
        };
        let s = BigUint::one() << P as usize;
        let two_s = &s << 1usize;
        let two_s_squared = &two_s << P as usize;
        let mut z_low = &num / &den;
        let mut z_up = (&num + &den - 1u32) / &den;
        let mut f_low = BigUint::zero();
        let mut f_up = BigUint::zero();
        for i in 1..=frac_bits {
            let place = (frac_bits - i) as usize;
            // Lower: round down; the bit is set only when the rounded square is >= 2.
            let y = &z_low * &z_low;
            if y >= two_s_squared {
                f_low += BigUint::one() << place;
                z_low = y >> (P as usize + 1);
            } else {
                z_low = y >> P as usize;
            }
            // Upper: round up.
            let y = &z_up * &z_up;
            let rounded = (&y + &s - 1u32) >> P as usize;
            if rounded >= two_s {
                f_up += BigUint::one() << place;
                z_up = (&y + &two_s - 1u32) >> (P as usize + 1);
            } else {
                z_up = rounded;
            }
        }
        let scale = BigInt::one() << frac_bits as usize;
        let k = BigInt::from(k);
        let lo = Rational::new(&k * &scale + BigInt::from(f_low), scale.clone());
        let hi = Rational::new(&k * &scale + BigInt::from(f_up) + BigInt::one(), scale);
        Some((lo, hi))
    }

    /// An exact density operator given as an ensemble of nonzero integer vectors.
    #[derive(Debug, Clone, PartialEq)]
    pub struct ExactState {
        vectors: Vec<Vec<u32>>,
        /// `D_i = w_i / (v_i . v_i)`.
        factors: Vec<Rational>,
    }

    fn dot(a: &[u32], b: &[u32]) -> u128 {
        a.iter()
            .zip(b)
            .map(|(x, y)| u128::from(*x) * u128::from(*y))
            .sum()
    }

    fn squared(v: u128) -> BigInt {
        let b = BigInt::from(v);
        &b * &b
    }

    impl ExactState {
        /// From the integer twin of the sealed module: counts and token count per
        /// slice, weight = token share. `None` when empty or inconsistent.
        pub fn from_counts(counts: &[(Vec<u32>, usize)]) -> Option<Self> {
            let total: usize = counts.iter().map(|(_, t)| *t).sum();
            if total == 0 {
                return None;
            }
            Self::from_weighted(
                counts
                    .iter()
                    .map(|(v, t)| {
                        (
                            Rational::new(BigInt::from(*t), BigInt::from(total)),
                            v.clone(),
                        )
                    })
                    .collect(),
            )
        }

        /// From weighted nonzero vectors of one dimension. Refuses (`None`) a
        /// zero vector, a negative weight, a dimension mismatch, or weights
        /// that do not sum to exactly 1.
        pub fn from_weighted(parts: Vec<(Rational, Vec<u32>)>) -> Option<Self> {
            let dim = parts.first()?.1.len();
            let mut sum = Rational::zero();
            let mut vectors = Vec::new();
            let mut factors = Vec::new();
            for (w, v) in parts {
                let norm_sq = dot(&v, &v);
                if v.len() != dim || norm_sq == 0 || w.is_negative() {
                    return None;
                }
                sum += &w;
                factors.push(w / Rational::from_integer(BigInt::from(norm_sq)));
                vectors.push(v);
            }
            (sum.is_one() && dim > 0).then_some(Self { vectors, factors })
        }

        pub fn dim(&self) -> usize {
            self.vectors.first().map_or(0, Vec::len)
        }

        /// `sum_ij a_i b_j (x_i . y_j)^2`.
        fn bilinear(xs: &[Vec<u32>], a: &[Rational], ys: &[Vec<u32>], b: &[Rational]) -> Rational {
            let mut total = Rational::zero();
            for (x, ai) in xs.iter().zip(a) {
                for (y, bj) in ys.iter().zip(b) {
                    let g = Rational::from_integer(squared(dot(x, y)));
                    total += ai * bj * g;
                }
            }
            total
        }

        /// `Tr rho^2`.
        pub fn purity(&self) -> Rational {
            Self::bilinear(&self.vectors, &self.factors, &self.vectors, &self.factors)
        }

        /// `Tr(rho sigma)`; `None` for different dimensions.
        pub fn overlap(&self, other: &Self) -> Option<Rational> {
            (self.dim() == other.dim()).then(|| {
                Self::bilinear(&self.vectors, &self.factors, &other.vectors, &other.factors)
            })
        }

        /// `|rho - sigma|_HS^2`, zero exactly when the operators are equal.
        pub fn hs_distance_sq(&self, other: &Self) -> Option<Rational> {
            let overlap = self.overlap(other)?;
            Some(self.purity() + other.purity() - overlap.clone() - overlap)
        }

        pub fn is_pure(&self) -> bool {
            self.purity().is_one()
        }

        /// The fidelity `(Tr sqrt(sqrt(rho) sigma sqrt(rho)))^2`, exactly, when
        /// both states are pure (then it equals `Tr(rho sigma)`); `None` otherwise.
        pub fn fidelity(&self, other: &Self) -> Option<Rational> {
            if self.is_pure() && other.is_pure() {
                self.overlap(other)
            } else {
                None
            }
        }
    }
}

use exact::ExactState;

// ---------------------------------------------------------------------------
// Readings.
// ---------------------------------------------------------------------------

pub(crate) fn observe_text(text: &str) -> PromptDensityReport {
    observe(text.as_bytes(), DEFAULT_DIM, FIELD, FIELD, "untrusted")
}

fn status_name(s: &ObservationStatus) -> String {
    serde_json::to_value(s)
        .ok()
        .and_then(|v| v.as_str().map(str::to_owned))
        .unwrap_or_default()
}

fn reading(
    id: &str,
    title: &str,
    numeric_kind: &str,
    label: &str,
    what_this_is_not: &str,
    tolerance_note: &str,
) -> Reading {
    Reading {
        id: id.to_owned(),
        title: title.to_owned(),
        numeric_kind: numeric_kind.to_owned(),
        status: "OBSERVED".to_owned(),
        reason: None,
        carrier: CARRIER.to_owned(),
        label: label.to_owned(),
        what_this_is_not: what_this_is_not.to_owned(),
        tolerance_note: tolerance_note.to_owned(),
        data: Value::Null,
    }
}

fn withheld(mut r: Reading, status: &str, why: &str) -> Reading {
    r.status = status.to_owned();
    r.reason = Some(why.to_owned());
    r
}

/// The observation as JSON without its factor vectors, with display texts.
fn report_value(report: &PromptDensityReport) -> Value {
    let mut v = serde_json::to_value(report).unwrap_or(Value::Null);
    if let Some(obj) = v.as_object_mut() {
        obj.remove("factors");
        let texts: Vec<String> = report
            .spectrum
            .iter()
            .map(|x| {
                tolerant_text(
                    x.to_bits(),
                    SPECTRUM_ZERO_POW10,
                    ZERO_WITHIN_TOLERANCE_EIGEN,
                )
            })
            .collect();
        obj.insert("spectrum_text".into(), json!(texts));
        for (key, value) in [
            ("purity_text", report.purity),
            ("entropy_bits_text", report.entropy_bits),
            ("effective_rank_text", report.effective_rank),
        ] {
            obj.insert(
                key.into(),
                value.map_or(Value::Null, |x| json!(float_text(x.to_bits()))),
            );
        }
    }
    v
}

/// The QJSD of two observations as JSON, with the zero-within-tolerance rule.
pub(crate) fn comparison_value(left: &PromptDensityReport, right: &PromptDensityReport) -> Value {
    let result = compare(left, right);
    let bits = result.quantum_jensen_shannon_bits.map(|x| x.to_bits());
    let mut v = serde_json::to_value(result).unwrap_or(Value::Null);
    if let Some(obj) = v.as_object_mut() {
        obj.insert(
            "zero_within_tolerance".into(),
            bits.map_or(Value::Null, |b| json!(bits_below_pow10(b, QJSD_ZERO_POW10))),
        );
        obj.insert(
            "qjsd_bits_text".into(),
            bits.map_or(Value::Null, |b| {
                json!(tolerant_text(
                    b,
                    QJSD_ZERO_POW10,
                    ZERO_WITHIN_TOLERANCE_QJSD
                ))
            }),
        );
    }
    v
}

pub(crate) fn observed(r: &PromptDensityReport) -> bool {
    r.status == ObservationStatus::Observed
}

fn refusal_reason(name: &str, r: &PromptDensityReport) -> String {
    format!(
        "{name} text cannot be observed: {} ({})",
        status_name(&r.status),
        r.reason.as_deref().unwrap_or("no reason given")
    )
}

/// R1: the byte-feature density of the seed.
pub fn seed_density(seed: &str) -> Reading {
    let r = reading(
        "R1",
        "Byte-feature density of your text (a representation, not its meaning)",
        NUMERIC_FLOAT,
        R1_LABEL,
        R1_NOT,
        TOLERANCE_FLOAT,
    );
    let report = observe_text(seed);
    if !observed(&report) {
        return withheld(r, "UNAVAILABLE", &refusal_reason("seed", &report));
    }
    Reading {
        data: report_value(&report),
        ..r
    }
}

/// R2: QJSD between the seed and its operation-applied copy.
pub fn edit_displacement(seed: &str, edited: Option<&str>) -> Reading {
    let r = reading(
        "R2",
        "How far this edit moved the byte-feature density",
        NUMERIC_FLOAT,
        R2_LABEL,
        R2_NOT,
        TOLERANCE_FLOAT,
    );
    let Some(edited) = edited else {
        return withheld(
            r,
            "NOT_APPLICABLE",
            "this run has no edited copy of the seed",
        );
    };
    let (a, b) = (observe_text(seed), observe_text(edited));
    for (name, rep) in [("seed", &a), ("edited seed", &b)] {
        if !observed(rep) {
            return withheld(r, "UNAVAILABLE", &refusal_reason(name, rep));
        }
    }
    let data = json!({
        "comparison": comparison_value(&a, &b),
        "seed_sha256": a.source_sha256,
        "edited_sha256": b.source_sha256,
        "same_bytes": a.source_sha256 == b.source_sha256,
    });
    Reading { data, ..r }
}

/// R4: system versus user prompt as two equally weighted sections; the Holevo
/// quantity of the label-and-feature state equals their QJSD.
pub fn section_separation(system: &str, user: &str) -> Reading {
    let r = reading(
        "R4",
        "Section separation of the system and user prompts",
        NUMERIC_FLOAT,
        R4_LABEL,
        R4_NOT,
        TOLERANCE_FLOAT,
    );
    let (a, b) = (observe_text(system), observe_text(user));
    for (name, rep) in [("system", &a), ("user", &b)] {
        if !observed(rep) {
            return withheld(r, "UNAVAILABLE", &refusal_reason(name, rep));
        }
    }
    let comparison = comparison_value(&a, &b);
    let data = json!({
        "holevo_chi_bits": comparison["quantum_jensen_shannon_bits"].clone(),
        "holevo_chi_bits_text": comparison["qjsd_bits_text"].clone(),
        "section_weights": ["1/2", "1/2"],
        "comparison": comparison,
        "sections": [
            {"name": "system", "reading": report_value(&a)},
            {"name": "user", "reading": report_value(&b)},
        ],
    });
    Reading { data, ..r }
}

pub(crate) fn exact_state(text: &str) -> Option<ExactState> {
    ExactState::from_counts(&observe_counts(text.as_bytes(), DEFAULT_DIM, FIELD))
}

/// How the floating-point purity compares with the exact one.
fn purity_agreement(report: &PromptDensityReport, exact: &Rational) -> Value {
    let Some(bits) = report.purity.map(|x| x.to_bits()) else {
        return Value::Null;
    };
    let Some(f) = rational_of_bits(bits) else {
        return Value::Null;
    };
    let difference = (&f - exact).abs();
    let limit = Rational::new(
        BigInt::one(),
        BigInt::from(10u32).pow(PURITY_AGREEMENT_POW10),
    );
    json!({
        "f64_purity_decimal": float_text(bits),
        "difference_abs": exact::significant_text(&difference, 3),
        "agrees_within_1e-12": difference <= limit,
    })
}

fn interval_value(lo: &Rational, hi: &Rational, frac_bits: u32) -> Value {
    json!({
        "lower": exact::value(lo),
        "upper": exact::value(hi),
        "certified": true,
        "fraction_bits": frac_bits,
    })
}

/// R5a: exact purity (and a certified Renyi-2 interval) of each text present.
pub fn exact_purity(seed: &str, edited: Option<&str>, system: &str, user: &str) -> Reading {
    let r = reading(
        "R5a",
        "Exact purity of each text's density",
        NUMERIC_EXACT,
        R5_PURITY_LABEL,
        R5_NOT,
        TOLERANCE_EXACT,
    );
    let mut entries = Vec::new();
    let mut texts: Vec<(&str, &str)> = vec![("seed", seed)];
    if let Some(e) = edited {
        texts.push(("edited_seed", e));
    }
    texts.push(("system", system));
    texts.push(("user", user));
    for (name, text) in texts {
        let report = observe_text(text);
        let entry = match exact_state(text).filter(|_| observed(&report)) {
            None => json!({"name": name, "status": "UNAVAILABLE",
                "reason": refusal_reason(name, &report)}),
            Some(state) => {
                let purity = state.purity();
                let renyi = purity.is_positive().then(|| {
                    exact::log2_enclosure(&purity, RENYI_FRACTION_BITS)
                        .map(|(lo, hi)| interval_value(&-hi, &-lo, RENYI_FRACTION_BITS))
                });
                json!({
                    "name": name,
                    "status": "OBSERVED",
                    "source_sha256": report.source_sha256,
                    "purity": exact::value(&purity),
                    "is_pure": state.is_pure(),
                    "renyi2_bits_interval": renyi.flatten(),
                    "f64_check": purity_agreement(&report, &purity),
                })
            }
        };
        entries.push(entry);
    }
    Reading {
        data: json!({"texts": entries}),
        ..r
    }
}

fn pair_entry(
    names: [&str; 2],
    left: &str,
    right: &str,
    reports: [&PromptDensityReport; 2],
) -> Value {
    let label = json!(names);
    let (Some(a), Some(b)) = (exact_state(left), exact_state(right)) else {
        return json!({"pair": label, "status": "UNAVAILABLE",
            "reason": "one of the texts cannot be observed"});
    };
    let (Some(overlap), Some(distance)) = (a.overlap(&b), a.hs_distance_sq(&b)) else {
        return json!({"pair": label, "status": "UNAVAILABLE", "reason": "dimensions differ"});
    };
    let equal = distance.is_zero();
    let qjsd_zero = compare(reports[0], reports[1])
        .quantum_jensen_shannon_bits
        .map(|x| bits_below_pow10(x.to_bits(), QJSD_ZERO_POW10));
    let (fidelity, fidelity_note) = match a.fidelity(&b) {
        Some(f) => (
            exact::value(&f),
            "exact: both states are pure, so the fidelity equals the overlap".to_owned(),
        ),
        None => (
            Value::Null,
            "not computed: a mixed state needs a matrix square root; the overlap is a lower bound \
             on the fidelity, which is at most 1"
                .to_owned(),
        ),
    };
    json!({
        "pair": label,
        "status": "OBSERVED",
        "hs_overlap": exact::value(&overlap),
        "hs_distance_squared": exact::value(&distance),
        "equal_operators": equal,
        "same_bytes": reports[0].source_sha256 == reports[1].source_sha256,
        "fidelity": fidelity,
        "fidelity_lower_bound": exact::value(&overlap),
        "fidelity_note": fidelity_note,
        "f64_qjsd_zero_within_tolerance": qjsd_zero,
    })
}

/// R5b: exact overlap, squared Hilbert-Schmidt distance and fidelity (when both
/// states are pure) for seed/edit and system/user.
pub fn exact_overlap(seed: &str, edited: Option<&str>, system: &str, user: &str) -> Reading {
    let r = reading(
        "R5b",
        "Exact overlap and distance of two densities",
        NUMERIC_EXACT,
        R5_OVERLAP_LABEL,
        R5_NOT,
        TOLERANCE_EXACT,
    );
    let mut pairs = Vec::new();
    if let Some(e) = edited {
        let (a, b) = (observe_text(seed), observe_text(e));
        pairs.push(pair_entry(["seed", "edited_seed"], seed, e, [&a, &b]));
    }
    let (a, b) = (observe_text(system), observe_text(user));
    pairs.push(pair_entry(["system", "user"], system, user, [&a, &b]));
    Reading {
        data: json!({"pairs": pairs}),
        ..r
    }
}

/// The whole view. `edited` is the operation-applied copy of the seed, if any.
pub fn read(seed: &str, edited: Option<&str>, system: &str, user: &str) -> QuantumReading {
    QuantumReading {
        schema: SCHEMA.to_owned(),
        authority_effect: "None".to_owned(),
        carrier: CARRIER.to_owned(),
        seed_density: seed_density(seed),
        edit_displacement: edit_displacement(seed, edited),
        section_separation: section_separation(system, user),
        exact_purity: exact_purity(seed, edited, system, user),
        exact_overlap: exact_overlap(seed, edited, system, user),
        not_offered: NOT_OFFERED.to_owned(),
        not_computed: vec![R3_NOT_COMPUTED.to_owned()],
    }
}

#[cfg(test)]
mod tests {
    // No floating-point token or literal appears below. Floats are returned by
    // sealed functions and compared with `==`, `>`, `Some(Default::default())`
    // or through exact rationals.
    use super::exact::*;
    use super::*;
    use num_traits::ToPrimitive;
    use omega_engines::quantum::density_matrix::{CVector, C64};
    use omega_engines::quantum::semantic_geometry_engine::FactorizedDensity;
    use omega_finite_probability::log_form::LogForm;
    use omega_quantum_physics::{
        density_matrix::ExactDensityMatrix, entropy::Entropy, purification::Purification,
        quantum_state::RayVector,
    };

    fn q(n: i64, d: i64) -> Rational {
        Rational::new(BigInt::from(n), BigInt::from(d))
    }
    fn dec(s: &str) -> Rational {
        // "0.123" -> exact rational, from a string (no float).
        let (int, frac) = s.split_once('.').unwrap_or((s, ""));
        let scale = BigInt::from(10u32).pow(frac.len() as u32);
        let n: BigInt = format!("{int}{frac}").parse().unwrap();
        Rational::new(n, scale)
    }
    fn text_of(r: &Reading, ptr: &str) -> String {
        r.data
            .pointer(ptr)
            .and_then(Value::as_str)
            .unwrap()
            .to_owned()
    }
    const BASE: &str = "Recommend the best supplier for 100 laptops. Keep the answer short and don't make up missing details.";

    // ---------------- integer handling of floats ----------------

    #[test]
    fn rational_of_bits_is_the_exact_value() {
        assert_eq!(rational_of_bits(0x3fe0_0000_0000_0000), Some(q(1, 2)));
        assert_eq!(rational_of_bits(0x3ff8_0000_0000_0000), Some(q(3, 2)));
        assert_eq!(rational_of_bits(0xbff0_0000_0000_0000), Some(q(-1, 1)));
        assert_eq!(rational_of_bits(0), Some(Rational::zero()));
        assert_eq!(rational_of_bits(0x7ff0_0000_0000_0000), None);
        assert_eq!(rational_of_bits(0x7ff8_0000_0000_0000), None);
        // smallest subnormal = 2^-1074
        assert_eq!(
            rational_of_bits(1),
            Some(Rational::new(BigInt::one(), BigInt::one() << 1074usize))
        );
    }

    #[test]
    fn tolerance_rule_is_exact_integer_arithmetic() {
        for bits in [
            0u64,
            1,
            0x3cf7_de7b_e5bf_5210,
            0x3e11_2e0b_e826_d695,
            0x3e45_4295_227c_dcbe,
        ] {
            assert!(bits_below_pow10(bits, 8), "{bits:#x}");
        }
        for bits in [
            0x3e47_9f50_5f35_670c,
            0x3e7a_d7f2_9abc_af48,
            0x3fe0_0000_0000_0000,
            0x7ff0_0000_0000_0000,
        ] {
            assert!(!bits_below_pow10(bits, 8), "{bits:#x}");
        }
        // Agreement with the exact rational for a spread of bit patterns.
        let limit = |k: u32| Rational::new(BigInt::one(), BigInt::from(10u32).pow(k));
        let mut x = 0x1234_5678_9abc_def0u64;
        for _ in 0..2000 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let bits = (x >> 12) | (((x >> 52) % 80 + 0x3c0) << 52 & 0x7ff0_0000_0000_0000);
            for k in [8u32, 10, 12] {
                let exact = rational_of_bits(bits).unwrap().abs() < limit(k);
                assert_eq!(bits_below_pow10(bits, k), exact, "{bits:#x} k={k}");
            }
        }
    }

    #[test]
    fn float_text_has_four_significant_digits() {
        assert_eq!(float_text(0), "0");
        assert_eq!(float_text(0x3fe0_0000_0000_0000), "0.5");
        assert_eq!(float_text(0x3ff0_0000_0000_0000), "1");
        // 0.9182958340544893 -> 0.9183
        assert_eq!(float_text(0x3fed_62ad_f1ea_257a), "0.9183");
        assert_eq!(float_text(0x3cf7_de7b_e5bf_5210), "5.3e-15");
        assert_eq!(float_text(0x7ff8_0000_0000_0000), "not finite");
    }

    #[test]
    fn significant_and_decimal_text() {
        assert_eq!(significant_text(&q(13, 24), 4), "0.5417");
        assert_eq!(significant_text(&q(99999, 100000), 4), "1");
        assert_eq!(significant_text(&q(12345, 1), 4), "12350");
        assert_eq!(significant_text(&q(1, 3_000_000), 3), "3.33e-7");
        assert_eq!(significant_text(&q(-1, 8), 4), "-0.125");
        assert_eq!(decimal_text(&q(13, 24), 12), "0.541666666666…");
        assert_eq!(decimal_text(&q(1, 4), 12), "0.25");
        assert_eq!(decimal_text(&q(7, 1), 12), "7");
        assert_eq!(decimal_text(&q(-1, 3), 3), "-0.333…");
        assert_eq!(rational_text(&q(26, 48)), "13/24");
        assert_eq!(rational_text(&q(4, 2)), "2");
    }

    // ---------------- exact tier: R5 ----------------

    fn counts(text: &str) -> ExactState {
        super::exact_state(text).unwrap()
    }

    #[test]
    fn exact_purity_of_known_texts() {
        // gate_a_quantum R5: "alpha" is pure; "alpha beta" is 13/24.
        assert_eq!(counts("alpha").purity(), q(1, 1));
        assert!(counts("alpha").is_pure());
        assert_eq!(counts("alpha beta").purity(), q(13, 24));
        assert_eq!(counts("beta alpha").purity(), q(13, 24));
        assert!(!counts("alpha beta").is_pure());
    }

    #[test]
    fn exact_fidelity_of_pure_single_token_texts_is_one_ninth() {
        let (a, b) = (counts("alpha"), counts("beta"));
        assert_eq!(a.fidelity(&b), Some(q(1, 9)));
        assert_eq!(a.overlap(&b), Some(q(1, 9)));
        assert_eq!(a.fidelity(&a), Some(q(1, 1)));
        // squared distance: 1 + 1 - 2/9
        assert_eq!(a.hs_distance_sq(&b), Some(q(16, 9)));
        assert_eq!(a.hs_distance_sq(&a), Some(Rational::zero()));
        // A mixed state has no exact fidelity.
        assert_eq!(counts("alpha beta").fidelity(&a), None);
    }

    #[test]
    fn isospectral_texts_have_positive_exact_distance() {
        // Equal spectra, different operators: the exact distance is positive.
        let (a, b) = (counts("alpha beta"), counts("beta alpha"));
        assert_eq!(a.purity(), b.purity());
        assert!(a.hs_distance_sq(&b).unwrap().is_positive());
        let (x, y) = (counts("alpha"), counts("beta"));
        assert_eq!(x.purity(), y.purity());
        assert!(x.hs_distance_sq(&y).unwrap().is_positive());
        // Falsifier of the zero test: it does return zero for equal operators.
        assert!(a.hs_distance_sq(&a).unwrap().is_zero());
    }

    #[test]
    fn exact_purity_matches_the_floating_point_purity_within_1e12() {
        for text in [
            "alpha",
            "alpha beta",
            BASE,
            "a b c d e f g h i j k l m n o p q r s t u v w x y z",
            "one two three one two three one two three one two three one two three one two three",
        ] {
            let report = observe_text(text);
            let exact = counts(text).purity();
            let check = purity_agreement(&report, &exact);
            assert_eq!(check["agrees_within_1e-12"], true, "{text}");
        }
        // Falsifier: a wrong exact value is flagged.
        let report = observe_text("alpha beta");
        assert_eq!(
            purity_agreement(&report, &q(1, 2))["agrees_within_1e-12"],
            false
        );
        assert_eq!(
            purity_agreement(&report, &q(13, 24))["agrees_within_1e-12"],
            true
        );
    }

    fn support(states: &[&[(Vec<u32>, usize)]]) -> Vec<usize> {
        let dim = states[0][0].0.len();
        (0..dim)
            .filter(|&k| states.iter().any(|s| s.iter().any(|(v, _)| v[k] > 0)))
            .collect()
    }

    /// The same density as an `ExactDensityMatrix` (library tier), restricted to
    /// `support` coordinates: a mixture of pure states.
    fn library_density(counts: &[(Vec<u32>, usize)], support: &[usize]) -> ExactDensityMatrix {
        let total: usize = counts.iter().map(|(_, t)| *t).sum();
        let pures: Vec<(Rational, ExactDensityMatrix)> = counts
            .iter()
            .map(|(v, t)| {
                let entries: Vec<(i64, i64)> =
                    support.iter().map(|&k| (i64::from(v[k]), 0)).collect();
                let ray = RayVector::from_ints(&entries).unwrap();
                (
                    q(*t as i64, total as i64),
                    ExactDensityMatrix::pure(&ray).unwrap(),
                )
            })
            .collect();
        let parts: Vec<(Rational, &ExactDensityMatrix)> =
            pures.iter().map(|(w, s)| (w.clone(), s)).collect();
        ExactDensityMatrix::mixture(&parts).unwrap()
    }

    fn raw(text: &str) -> Vec<(Vec<u32>, usize)> {
        observe_counts(text.as_bytes(), DEFAULT_DIM, FIELD)
    }

    #[test]
    fn exact_formulas_agree_with_the_library_density_matrix() {
        // Independent route: build the matrix and ask the library for its purity.
        for (x, y) in [
            ("alpha", "beta"),
            ("alpha beta", "beta alpha"),
            ("one two three", "three two one"),
        ] {
            let (cx, cy) = (raw(x), raw(y));
            let sup = support(&[&cx, &cy]);
            let (rho, sigma) = (library_density(&cx, &sup), library_density(&cy, &sup));
            let (a, b) = (counts(x), counts(y));
            assert_eq!(a.purity(), rho.purity(), "{x}");
            assert_eq!(b.purity(), sigma.purity(), "{y}");
            // Hilbert-Schmidt distance squared from the entries of rho - sigma.
            let diff = rho.as_operator().sub(sigma.as_operator()).unwrap();
            let hs: Rational = diff
                .as_matrix()
                .as_slice()
                .iter()
                .map(|z| z.norm_sq())
                .sum();
            assert_eq!(a.hs_distance_sq(&b).unwrap(), hs, "{x} / {y}");
        }
    }

    // ---------------- exact-tier fixtures (gate_a_quantum section 3) ----------------

    fn diag_state(entries: &[(i64, i64)]) -> ExactDensityMatrix {
        // sum_i w_i |e_k><e_k| built as a mixture of basis rays on 3 coordinates.
        let pures: Vec<(Rational, ExactDensityMatrix)> = entries
            .iter()
            .map(|&(k, _)| {
                let ray = RayVector::basis(3, k as usize).unwrap();
                (
                    q(1, entries.len() as i64),
                    ExactDensityMatrix::pure(&ray).unwrap(),
                )
            })
            .collect();
        let parts: Vec<(Rational, &ExactDensityMatrix)> =
            pures.iter().map(|(w, s)| (w.clone(), s)).collect();
        ExactDensityMatrix::mixture(&parts).unwrap()
    }

    fn ensemble(vs: &[&[u32]]) -> ExactState {
        let w = q(1, vs.len() as i64);
        ExactState::from_weighted(vs.iter().map(|v| (w.clone(), v.to_vec())).collect()).unwrap()
    }

    #[test]
    fn fixture_diag_half_half_zero_versus_diag_half_zero_half() {
        let rho_lib = diag_state(&[(0, 0), (1, 0)]);
        let sigma_lib = diag_state(&[(0, 0), (2, 0)]);
        let rho = ensemble(&[&[1, 0, 0], &[0, 1, 0]]);
        let sigma = ensemble(&[&[1, 0, 0], &[0, 0, 1]]);
        // Equal spectra, different operators; both purities exactly 1/2.
        assert_eq!(rho.purity(), q(1, 2));
        assert_eq!(sigma.purity(), q(1, 2));
        assert_eq!(rho.purity(), rho_lib.purity());
        assert_ne!(rho_lib, sigma_lib);
        // Overlap 1/4 = the library's exact fidelity (they commute); distance 1/2.
        assert_eq!(rho.overlap(&sigma), Some(q(1, 4)));
        assert_eq!(
            Purification::fidelity_exact(&rho_lib, &sigma_lib, 4096).unwrap(),
            q(1, 4)
        );
        assert_eq!(rho.hs_distance_sq(&sigma), Some(q(1, 2)));
        assert_eq!(rho.fidelity(&sigma), None); // mixed: not computed
                                                // QJSD = (1/2) ln 2 exactly, as a LogForm.
        let mix =
            ExactDensityMatrix::mixture(&[(q(1, 2), &rho_lib), (q(1, 2), &sigma_lib)]).unwrap();
        let s = |d: &ExactDensityMatrix| Entropy::von_neumann_exact(d).unwrap();
        let qjsd = s(&mix)
            .sub(&s(&rho_lib).scale(&q(1, 2)))
            .sub(&s(&sigma_lib).scale(&q(1, 2)));
        let half_ln2 = LogForm::ln_of_prime(2).unwrap().scale(&q(1, 2));
        assert_eq!(qjsd, half_ln2);
        // Falsifier: it is not zero, so equal spectra did not make it zero.
        assert!(!qjsd.is_zero());
    }

    #[test]
    fn fixture_ket0_versus_ket_plus() {
        // |+> given as the ray (1,1); entries of the projector are 1/2.
        let (a, b) = (ensemble(&[&[1, 0]]), ensemble(&[&[1, 1]]));
        assert_eq!(a.purity(), q(1, 1));
        assert_eq!(b.purity(), q(1, 1));
        assert_eq!(a.fidelity(&b), Some(q(1, 2)));
        assert_eq!(a.hs_distance_sq(&b), Some(q(1, 1)));
        let lib =
            |v: &[(i64, i64)]| ExactDensityMatrix::pure(&RayVector::from_ints(v).unwrap()).unwrap();
        let (r0, rp) = (lib(&[(1, 0), (0, 0)]), lib(&[(1, 0), (1, 0)]));
        assert_eq!(
            Purification::fidelity_exact(&r0, &rp, 4096).unwrap(),
            q(1, 2)
        );
        // The mixture has an irrational spectrum: the exact entropy refuses.
        let mix = ExactDensityMatrix::mixture(&[(q(1, 2), &r0), (q(1, 2), &rp)]).unwrap();
        assert!(Entropy::von_neumann_exact(&mix).is_err());
        // The certified enclosure of QJSD (nats) / ln 2 contains the known value
        // 0.6008760367 bits (and excludes a nearby wrong one).
        let nats = Entropy::von_neumann_enclosure(&mix, 40).unwrap();
        let ln2 = LogForm::ln_of_prime(2).unwrap().enclosure(40).unwrap();
        let bits = nats.try_divide(&ln2).unwrap();
        // The true value is 0.600876036692856...
        assert!(*bits.lo() < dec("0.6008760367") && dec("0.60087603669") < *bits.hi());
        assert!(!bits.contains(&dec("0.61")));
    }

    // ---------------- the sealed f64 path against the exact tier ----------------

    fn lift<T: From<u8>>(n: u8) -> T {
        T::from(n)
    }

    /// QJSD in bits from the library's exact tier, as a certified rational
    /// interval: (S(mix) - S(rho)/2 - S(sigma)/2) / ln 2 from enclosures at 40 bits.
    fn exact_qjsd_bits(x: &str, y: &str) -> (Rational, Rational) {
        let (cx, cy) = (raw(x), raw(y));
        let sup = support(&[&cx, &cy]);
        let (rho, sigma) = (library_density(&cx, &sup), library_density(&cy, &sup));
        let mix = ExactDensityMatrix::mixture(&[(q(1, 2), &rho), (q(1, 2), &sigma)]).unwrap();
        let enc = |d: &ExactDensityMatrix| Entropy::von_neumann_enclosure(d, 40).unwrap();
        let nats = enc(&mix)
            .sub(&enc(&rho).mul_scalar(&q(1, 2)))
            .sub(&enc(&sigma).mul_scalar(&q(1, 2)));
        let ln2 = LogForm::ln_of_prime(2).unwrap().enclosure(40).unwrap();
        let bits = nats.try_divide(&ln2).unwrap();
        (bits.lo().clone(), bits.hi().clone())
    }

    fn within_slack(value: &Rational, (lo, hi): &(Rational, Rational)) -> bool {
        let slack = q(1, 1_000_000_000);
        &(lo - &slack) <= value && value <= &(hi + &slack)
    }

    fn f64_bits_of(v: &Value) -> Rational {
        rational_of_bits(v.as_f64().unwrap().to_bits()).unwrap()
    }

    #[test]
    fn sealed_qjsd_lies_inside_the_exact_enclosure() {
        for (x, y) in [("alpha", "beta"), ("alpha beta", "beta alpha")] {
            let interval = exact_qjsd_bits(x, y);
            let got = f64_bits_of(
                &comparison_value(&observe_text(x), &observe_text(y))
                    ["quantum_jensen_shannon_bits"],
            );
            assert!(within_slack(&got, &interval), "{x} / {y}");
            // Falsifier: a different pair's interval rejects this value.
            let elsewhere = (
                interval.0.clone() + q(1, 100),
                interval.1.clone() + q(1, 100),
            );
            assert!(!within_slack(&got, &elsewhere));
        }
    }

    #[test]
    fn exact_qjsd_of_alpha_beta_is_log2_3_minus_two_thirds() {
        let (cx, cy) = (raw("alpha"), raw("beta"));
        let sup = support(&[&cx, &cy]);
        let (rho, sigma) = (library_density(&cx, &sup), library_density(&cy, &sup));
        let mix = ExactDensityMatrix::mixture(&[(q(1, 2), &rho), (q(1, 2), &sigma)]).unwrap();
        let nats = Entropy::von_neumann_exact(&mix).unwrap();
        let expected = LogForm::ln_of_prime(3)
            .unwrap()
            .sub(&LogForm::ln_of_prime(2).unwrap().scale(&q(2, 3)));
        assert_eq!(nats, expected);
        // Equal spectra: both pure, so each entropy is zero and the QJSD is S(mix).
        assert!(Entropy::von_neumann_exact(&rho).unwrap().is_zero());
        assert!(Entropy::von_neumann_exact(&sigma).unwrap().is_zero());
    }

    #[test]
    fn sealed_factorized_qjsd_lies_inside_the_exact_enclosure_for_ket0_ket_plus() {
        let v = |a: u8, b: u8| {
            CVector::from_iterator(
                2,
                [lift(a), lift(b)]
                    .into_iter()
                    .map(|x| C64::new(x, Default::default())),
            )
        };
        let (a, b) = (
            FactorizedDensity::new(vec![v(1, 0)], None).unwrap(),
            FactorizedDensity::new(vec![v(1, 1)], None).unwrap(),
        );
        let nats = a.quantum_jensen_shannon_divergence(&b).unwrap();
        let got = rational_of_bits(nats.to_bits()).unwrap();
        let lib =
            |p: &[(i64, i64)]| ExactDensityMatrix::pure(&RayVector::from_ints(p).unwrap()).unwrap();
        let mix = ExactDensityMatrix::mixture(&[
            (q(1, 2), &lib(&[(1, 0), (0, 0)])),
            (q(1, 2), &lib(&[(1, 0), (1, 0)])),
        ])
        .unwrap();
        let enclosure = Entropy::von_neumann_enclosure(&mix, 40).unwrap();
        let interval = (enclosure.lo().clone(), enclosure.hi().clone());
        assert!(within_slack(&got, &interval));
        let shifted = (interval.0 + q(1, 50), interval.1 + q(1, 50));
        assert!(!within_slack(&got, &shifted));
    }

    // ---------------- certified log2 interval ----------------

    #[test]
    fn log2_enclosure_brackets_known_values() {
        let (lo, hi) = log2_enclosure(&q(13, 24), RENYI_FRACTION_BITS).unwrap();
        // log2(13/24) = -0.884522782580064...; the interval is about 1e-12 wide.
        assert!(lo < dec("-0.88452278258") && dec("-0.88452278259") < hi);
        assert!(dec("-0.8845227826") < lo && hi < dec("-0.8845227825"));
        assert!(&hi - &lo <= q(3, 1) / Rational::from_integer(BigInt::one() << 40usize));
        // Exact powers of two.
        for (x, k) in [
            (q(1, 1), 0),
            (q(2, 1), 1),
            (q(1, 2), -1),
            (q(1, 1024), -10),
            (q(8, 1), 3),
        ] {
            let (lo, hi) = log2_enclosure(&x, 40).unwrap();
            assert!(lo <= q(k, 1) && q(k, 1) <= hi, "{x}");
            assert!(&hi - &lo <= q(2, 1) / Rational::from_integer(BigInt::one() << 40usize));
        }
        assert_eq!(log2_enclosure(&Rational::zero(), 8), None);
        assert_eq!(log2_enclosure(&q(-1, 2), 8), None);
    }

    #[test]
    fn log2_enclosure_is_certified_by_exponentiation() {
        // With 8 fraction bits, lo = a/256 and hi = b/256 are valid exactly when
        // 2^a <= x^256 <= 2^b: checkable in integers, independent of the algorithm.
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed >> 24
        };
        for _ in 0..40 {
            let n = BigInt::from(next() % 1_000_000_007 + 1) * BigInt::from(next() % 99_991 + 1);
            let d = BigInt::from(next() % 1_000_003 + 1) * BigInt::from(next() % 7 + 1);
            let x = Rational::new(n, d);
            let (lo, hi) = log2_enclosure(&x, 8).unwrap();
            let a = (lo.clone() * Rational::from_integer(BigInt::from(256))).to_integer();
            let b = (hi.clone() * Rational::from_integer(BigInt::from(256))).to_integer();
            assert_eq!(lo, Rational::new(a.clone(), BigInt::from(256)));
            let power = |e: &BigInt| {
                if *e >= BigInt::zero() {
                    Rational::from_integer(BigInt::one() << e.to_usize().unwrap())
                } else {
                    Rational::new(BigInt::one(), BigInt::one() << (-e).to_usize().unwrap())
                }
            };
            let x256 = (0..8).fold(x.clone(), |acc, _| &acc * &acc);
            assert!(power(&a) <= x256, "lower bound invalid for {x}");
            assert!(x256 <= power(&b), "upper bound invalid for {x}");
            assert!(&b - &a <= BigInt::from(2), "interval too wide for {x}");
        }
    }

    #[test]
    fn log2_enclosure_agrees_with_the_library_logform() {
        for x in [
            q(13, 24),
            q(1, 3),
            q(3, 4),
            q(5, 7),
            q(100, 3),
            q(1, 1000),
            q(2, 3),
        ] {
            let (lo, hi) = log2_enclosure(&x, 40).unwrap();
            let ln = LogForm::ln_of_positive_rational(&x, 10_000)
                .unwrap()
                .enclosure(40)
                .unwrap();
            let ln2 = LogForm::ln_of_prime(2).unwrap().enclosure(40).unwrap();
            let theirs = ln.try_divide(&ln2).unwrap();
            assert!(!(lo.clone()..=hi.clone()).is_empty());
            assert!(
                lo <= *theirs.hi() && *theirs.lo() <= hi,
                "{x}: intervals are disjoint"
            );
        }
    }

    // ---------------- ensembles ----------------

    #[test]
    fn exact_state_is_scale_order_and_split_invariant() {
        let base = ensemble(&[&[1, 0], &[0, 1]]);
        let scaled = ensemble(&[&[7, 0], &[0, 3]]);
        let swapped = ensemble(&[&[0, 1], &[1, 0]]);
        let split = ensemble(&[&[1, 0], &[1, 0], &[0, 1], &[0, 1]]);
        for other in [&scaled, &swapped, &split] {
            assert!(base.hs_distance_sq(other).unwrap().is_zero());
            assert_eq!(base.purity(), other.purity());
        }
        // Falsifier: a genuinely different operator is not zero apart.
        let skew =
            ExactState::from_weighted(vec![(q(1, 3), vec![1, 0]), (q(2, 3), vec![0, 1])]).unwrap();
        assert!(base.hs_distance_sq(&skew).unwrap().is_positive());
    }

    #[test]
    fn exact_state_refuses_bad_ensembles() {
        assert!(ExactState::from_weighted(vec![]).is_none());
        assert!(ExactState::from_weighted(vec![(q(1, 1), vec![0, 0])]).is_none());
        assert!(ExactState::from_weighted(vec![(q(1, 2), vec![1, 0])]).is_none());
        assert!(
            ExactState::from_weighted(vec![(q(1, 2), vec![1, 0]), (q(1, 2), vec![1])]).is_none()
        );
        assert!(ExactState::from_weighted(vec![(q(3, 2), vec![1]), (q(-1, 2), vec![1])]).is_none());
        assert!(ExactState::from_counts(&[]).is_none());
        let a = ensemble(&[&[1, 0]]);
        let b = ensemble(&[&[1, 0, 0]]);
        assert_eq!(a.overlap(&b), None);
        assert_eq!(a.hs_distance_sq(&b), None);
    }

    // ---------------- readings ----------------

    fn json_text(r: &QuantumReading) -> String {
        serde_json::to_string(r).unwrap()
    }

    #[test]
    fn r1_one_token_text_is_pure_and_bars_come_from_returned_values() {
        let r = seed_density("alpha");
        assert_eq!(r.id, "R1");
        assert_eq!(r.status, "OBSERVED");
        assert_eq!(r.numeric_kind, NUMERIC_FLOAT);
        assert!(r.data.get("factors").is_none());
        let spectrum = r.data["spectrum"].as_array().unwrap();
        assert_eq!(spectrum.len(), 1);
        assert_eq!(r.data["spectrum_text"], json!(["1"]));
        assert_eq!(r.data["purity_text"], "1");
        assert_eq!(r.data["entropy_bits_text"], "0");
        assert_eq!(r.data["numerical_rank"], 1);
    }

    #[test]
    fn r1_values_are_exactly_the_sealed_modules_output() {
        for text in [
            "alpha beta",
            BASE,
            "w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17",
        ] {
            let report = observe_text(text);
            let r = seed_density(text);
            let shown: Vec<_> = r.data["spectrum"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_f64().unwrap())
                .collect();
            assert_eq!(shown, report.spectrum, "{text}");
            assert_eq!(r.data["purity"].as_f64(), report.purity);
            assert_eq!(r.data["entropy_bits"].as_f64(), report.entropy_bits);
            let texts = r.data["spectrum_text"].as_array().unwrap();
            assert_eq!(texts.len(), report.spectrum.len());
            // Every nonzero eigenvalue is displayed as a number, never floored to a bar.
            for (v, t) in report.spectrum.iter().zip(texts) {
                let zero = bits_below_pow10(v.to_bits(), SPECTRUM_ZERO_POW10);
                assert_eq!(t == ZERO_WITHIN_TOLERANCE_EIGEN, zero);
            }
        }
    }

    #[test]
    fn r1_tolerance_rendering_and_the_report_tolerance_agree() {
        let report = observe_text("alpha");
        let tol = rational_of_bits(report.spectrum_tolerance.to_bits()).unwrap();
        let ten_pow = Rational::new(BigInt::one(), BigInt::from(10u32).pow(SPECTRUM_ZERO_POW10));
        assert!((tol - ten_pow).abs() < Rational::new(BigInt::one(), BigInt::from(10u32).pow(25)));
        // 1e-12 is shown as zero within tolerance; 1e-9 is shown as a number.
        assert_eq!(
            tolerant_text(
                0x3d71_9799_812d_ea11,
                SPECTRUM_ZERO_POW10,
                ZERO_WITHIN_TOLERANCE_EIGEN
            ),
            ZERO_WITHIN_TOLERANCE_EIGEN
        );
        assert_eq!(
            tolerant_text(
                0x3e11_2e0b_e826_d695,
                SPECTRUM_ZERO_POW10,
                ZERO_WITHIN_TOLERANCE_EIGEN
            ),
            "1e-9"
        );
    }

    #[test]
    fn r1_refuses_text_it_cannot_observe() {
        for text in ["", "   \n\t"] {
            let r = seed_density(text);
            assert_eq!(r.status, "UNAVAILABLE");
            assert!(r.reason.unwrap().contains("EMPTY"));
            assert_eq!(r.data, Value::Null);
        }
    }

    #[test]
    fn r2_needs_an_edit_and_reports_identity_as_zero_within_tolerance() {
        let none = edit_displacement(BASE, None);
        assert_eq!(
            (none.id.as_str(), none.status.as_str()),
            ("R2", "NOT_APPLICABLE")
        );
        assert!(none.reason.unwrap().contains("no edited copy"));
        let same = edit_displacement(BASE, Some(BASE));
        assert_eq!(same.status, "OBSERVED");
        assert_eq!(same.data["comparison"]["zero_within_tolerance"], true);
        assert_eq!(
            same.data["comparison"]["qjsd_bits_text"],
            ZERO_WITHIN_TOLERANCE_QJSD
        );
        assert_eq!(same.data["same_bytes"], true);
    }

    #[test]
    fn r2_isospectral_reorder_is_positive_not_zero() {
        for (x, y) in [
            ("alpha beta", "beta alpha"),
            ("alpha", "beta"),
            ("one two three", "three two one"),
        ] {
            let (a, b) = (observe_text(x), observe_text(y));
            assert_eq!(a.spectrum.len(), b.spectrum.len());
            assert!(a
                .spectrum
                .iter()
                .zip(&b.spectrum)
                .all(|(s, t)| (*s - *t).abs() <= a.spectrum_tolerance));
            let r = edit_displacement(x, Some(y));
            assert_eq!(
                r.data["comparison"]["zero_within_tolerance"], false,
                "{x} / {y}"
            );
            assert_ne!(
                r.data["comparison"]["qjsd_bits_text"],
                ZERO_WITHIN_TOLERANCE_QJSD
            );
            assert_eq!(r.data["same_bytes"], false);
            // exact companion agrees: the operators are not equal.
            assert!(counts(x).hs_distance_sq(&counts(y)).unwrap().is_positive());
        }
    }

    #[test]
    fn r2_passes_the_sealed_comparison_through_and_is_position_sensitive() {
        let prepend = format!("Please {BASE}");
        let append = format!("{BASE} Please");
        let value = |edit: &str| {
            let r = edit_displacement(BASE, Some(edit));
            r.data["comparison"]["quantum_jensen_shannon_bits"].as_f64()
        };
        assert_eq!(
            value(&prepend),
            compare(&observe_text(BASE), &observe_text(&prepend)).quantum_jensen_shannon_bits
        );
        assert!(value(&prepend) > value(&append));
        assert!(value(&append) > value(BASE));
    }

    #[test]
    fn r2_refuses_an_unobservable_edit() {
        let r = edit_displacement(BASE, Some("  "));
        assert_eq!(r.status, "UNAVAILABLE");
        assert!(r.reason.unwrap().contains("edited seed"));
    }

    #[test]
    fn r4_is_the_qjsd_of_the_two_sections() {
        let r = section_separation("You are a careful assistant.", "Compare the two quotes.");
        assert_eq!(r.id, "R4");
        assert_eq!(r.status, "OBSERVED");
        assert_eq!(
            r.data["holevo_chi_bits"],
            r.data["comparison"]["quantum_jensen_shannon_bits"]
        );
        assert_eq!(r.data["section_weights"], json!(["1/2", "1/2"]));
        let names: Vec<_> = r.data["sections"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["name"].clone())
            .collect();
        assert_eq!(names, vec![json!("system"), json!("user")]);
        assert!(r.data["sections"][0]["reading"].get("factors").is_none());
        assert!(r.what_this_is_not.contains("Not entanglement"));
        assert!(r.label.contains("equals the QJSD"));
    }

    #[test]
    fn r4_identical_sections_have_zero_separation_within_tolerance() {
        let r = section_separation(BASE, BASE);
        assert_eq!(r.data["comparison"]["zero_within_tolerance"], true);
        assert_eq!(r.data["holevo_chi_bits_text"], ZERO_WITHIN_TOLERANCE_QJSD);
        // Falsifier: different sections are not zero.
        let r = section_separation("alpha", "beta");
        assert_eq!(r.data["comparison"]["zero_within_tolerance"], false);
    }

    #[test]
    fn r4_equals_the_exact_tier_holevo_quantity_for_alpha_and_beta() {
        // Two equally weighted pure sections: chi = S(mix) = log2 3 - 2/3 bits.
        let r = section_separation("alpha", "beta");
        let got = f64_bits_of(&r.data["holevo_chi_bits"]);
        assert!(within_slack(&got, &exact_qjsd_bits("alpha", "beta")));
        let log2_3 = log2_enclosure(&q(3, 1), 40).unwrap();
        let target = (log2_3.0 - q(2, 3), log2_3.1 - q(2, 3));
        assert!(within_slack(&got, &target));
    }

    #[test]
    fn r4_is_symmetric_in_the_sections() {
        let (x, y) = ("alpha beta gamma", "gamma beta delta");
        let a = f64_bits_of(&section_separation(x, y).data["holevo_chi_bits"]);
        let b = f64_bits_of(&section_separation(y, x).data["holevo_chi_bits"]);
        assert!((a - b).abs() < q(1, 1_000_000_000_000));
    }

    #[test]
    fn r4_refuses_a_missing_section() {
        let r = section_separation("system text", "");
        assert_eq!(r.status, "UNAVAILABLE");
        assert!(r.reason.unwrap().contains("user text"));
    }

    #[test]
    fn r5a_reports_exact_purity_beside_the_float() {
        let r = exact_purity("alpha beta", None, "alpha", "beta alpha");
        assert_eq!(r.numeric_kind, NUMERIC_EXACT);
        let texts = r.data["texts"].as_array().unwrap();
        assert_eq!(texts.len(), 3);
        assert_eq!(texts[0]["name"], "seed");
        assert_eq!(texts[0]["purity"]["exact"], "13/24");
        assert_eq!(texts[0]["purity"]["decimal"], "0.541666666666…");
        assert_eq!(texts[0]["is_pure"], false);
        assert_eq!(texts[0]["f64_check"]["agrees_within_1e-12"], true);
        assert_eq!(texts[1]["purity"]["exact"], "1");
        assert_eq!(texts[1]["is_pure"], true);
        assert_eq!(texts[2]["purity"]["exact"], "13/24");
        // Renyi-2 = -log2(13/24) = 0.8845227825800640...: certified interval.
        let lo = dec(&text_of(&r, "/texts/0/renyi2_bits_interval/lower/decimal").replace('…', ""));
        let hi = dec(&text_of(&r, "/texts/0/renyi2_bits_interval/upper/decimal").replace('…', ""));
        assert!(
            lo < dec("0.88452278258007") && dec("0.88452278258006") < hi + q(1, 1_000_000_000_000)
        );
        assert_eq!(
            r.data["texts"][0]["renyi2_bits_interval"]["certified"],
            true
        );
        // A pure state has Renyi-2 entropy exactly 0, inside its interval.
        let zero_lo = &texts[1]["renyi2_bits_interval"]["lower"]["exact"];
        assert!(zero_lo.as_str().unwrap().starts_with('-') || zero_lo == "0");
    }

    #[test]
    fn r5a_lists_the_edit_only_when_there_is_one() {
        let without = exact_purity("a b", None, "s", "u");
        assert_eq!(without.data["texts"].as_array().unwrap().len(), 3);
        let with = exact_purity("a b", Some("b a"), "s", "u");
        let names: Vec<_> = with.data["texts"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| t["name"].as_str().unwrap().to_owned())
            .collect();
        assert_eq!(names, ["seed", "edited_seed", "system", "user"]);
        let bad = exact_purity("a b", None, "", "u");
        assert_eq!(bad.data["texts"][1]["status"], "UNAVAILABLE");
    }

    #[test]
    fn r5b_decides_equality_exactly_where_the_float_can_only_approximate() {
        let r = exact_overlap("alpha", Some("beta"), "alpha beta", "beta alpha");
        let pairs = r.data["pairs"].as_array().unwrap();
        assert_eq!(pairs.len(), 2);
        assert_eq!(pairs[0]["pair"], json!(["seed", "edited_seed"]));
        assert_eq!(pairs[0]["fidelity"]["exact"], "1/9");
        assert_eq!(pairs[0]["hs_distance_squared"]["exact"], "16/9");
        assert_eq!(pairs[0]["equal_operators"], false);
        assert_eq!(pairs[0]["f64_qjsd_zero_within_tolerance"], false);
        // Isospectral pair: mixed states, so no exact fidelity; overlap is a lower bound.
        assert_eq!(pairs[1]["equal_operators"], false);
        assert_eq!(pairs[1]["fidelity"], Value::Null);
        assert!(pairs[1]["fidelity_note"]
            .as_str()
            .unwrap()
            .contains("not computed"));
        assert_eq!(pairs[1]["fidelity_lower_bound"], pairs[1]["hs_overlap"]);
        // Identity: exactly equal, exact distance 0, fidelity 1.
        let same = exact_overlap("alpha beta", Some("alpha beta"), "x", "x");
        for pair in same.data["pairs"].as_array().unwrap() {
            assert_eq!(pair["equal_operators"], true);
            assert_eq!(pair["hs_distance_squared"]["exact"], "0");
            assert_eq!(pair["f64_qjsd_zero_within_tolerance"], true);
        }
        assert_eq!(same.data["pairs"][0]["same_bytes"], true);
    }

    #[test]
    fn r5b_reports_unobservable_pairs() {
        let r = exact_overlap("a", None, "", "u");
        assert_eq!(r.data["pairs"].as_array().unwrap().len(), 1);
        assert_eq!(r.data["pairs"][0]["status"], "UNAVAILABLE");
    }

    // ---------------- the whole view ----------------

    #[test]
    fn read_has_every_reading_and_the_honest_notes() {
        let full = read(
            "alpha beta",
            Some("beta alpha"),
            "system words",
            "user words",
        );
        assert_eq!(full.schema, SCHEMA);
        assert_eq!(full.authority_effect, "None");
        let ids: Vec<_> = [
            &full.seed_density,
            &full.edit_displacement,
            &full.section_separation,
            &full.exact_purity,
            &full.exact_overlap,
        ]
        .iter()
        .map(|r| r.id.as_str())
        .collect();
        assert_eq!(ids, ["R1", "R2", "R4", "R5a", "R5b"]);
        for r in [
            &full.seed_density,
            &full.edit_displacement,
            &full.section_separation,
            &full.exact_purity,
            &full.exact_overlap,
        ] {
            assert_eq!(r.status, "OBSERVED", "{}", r.id);
            for text in [&r.carrier, &r.label, &r.what_this_is_not, &r.tolerance_note] {
                assert!(!text.is_empty(), "{}", r.id);
                for banned in ["verified", "proven", "all good", "guarantee"] {
                    assert!(
                        !text.to_lowercase().contains(banned),
                        "{} says {banned}",
                        r.id
                    );
                }
            }
        }
        assert!(full.not_offered.contains("partial trace"));
        assert!(full.not_offered.contains("no meaningful tensor split"));
        assert!(full.not_computed[0].contains("R3"));
        assert_eq!(full.seed_density.numeric_kind, NUMERIC_FLOAT);
        assert_eq!(full.exact_purity.numeric_kind, NUMERIC_EXACT);
        assert!(full
            .seed_density
            .what_this_is_not
            .contains("not semantic uncertainty"));
        assert!(full
            .edit_displacement
            .label
            .contains("equal eigenvalues are not enough"));
        assert!(full
            .edit_displacement
            .what_this_is_not
            .contains("Not a measure of changed meaning"));
    }

    #[test]
    fn read_without_an_edit_marks_r2_not_applicable() {
        let v = read("alpha beta", None, "s", "u");
        assert_eq!(v.edit_displacement.status, "NOT_APPLICABLE");
        assert_eq!(v.exact_overlap.data["pairs"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn read_serialises_and_round_trips_with_no_factor_vectors() {
        let v = read("alpha beta", Some("beta alpha"), "sys", "usr");
        let text = json_text(&v);
        assert!(!text.contains("\"factors\""));
        assert!(!text.contains("NaN") && !text.contains("Infinity"));
        let back: QuantumReading = serde_json::from_str(&text).unwrap();
        assert_eq!(back, v);
        assert_eq!(read("alpha beta", Some("beta alpha"), "sys", "usr"), v); // deterministic
    }

    #[test]
    fn read_never_panics_on_odd_text() {
        let long = "word ".repeat(5000);
        for text in ["", "\u{0}", "é ü 日本語 \u{1F600}", long.as_str()] {
            let _ = read(text, Some(text), text, text);
        }
    }
}
