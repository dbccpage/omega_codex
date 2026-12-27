//! Pure-Rust exact rational arithmetic (`ExactRational`, `BigInt`, `BigRational`,
//! and `CheckedExactField`) with zero external numeric crate dependencies.
//!
//! Invariants:
//! - Canonical `gcd` reduction (`gcd(|num|, den) == 1`).
//! - Strictly positive denominator (`den > 0`); zero is uniquely `0/1`.
//! - Checked division-by-zero (`AlephError::DivisionByZero`) and checked
//!   integer bounds (`AlephError::ArithmeticOverflow`).
//! - Zero floating-point types or operations; zero panics in library code.

use crate::error::AlephError;
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Canonical reduced exact rational `num / den` over `i64`.
///
/// Always satisfies `den > 0`, `gcd(|num|, den) == 1`, and `num == 0 => den == 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ExactRational {
    num: i64,
    den: i64,
}

impl ExactRational {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    pub const fn from_i64(num: i64) -> Self {
        Self { num, den: 1 }
    }

    pub fn try_new(num: i64, den: i64) -> Result<Self, AlephError> {
        if den == 0 {
            return Err(AlephError::DivisionByZero(
                "exact rational denominator cannot be zero".to_string(),
            ));
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let n128 = num as i128;
        let d128 = den as i128;
        Self::from_i128_pair(n128, d128)
    }

    fn from_i128_pair(num: i128, den: i128) -> Result<Self, AlephError> {
        if den == 0 {
            return Err(AlephError::DivisionByZero(
                "exact rational denominator cannot be zero".to_string(),
            ));
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let negative = (num < 0) ^ (den < 0);
        let mag_n = num.unsigned_abs();
        let mag_d = den.unsigned_abs();
        let g = gcd_u128(mag_n, mag_d);
        let rn = mag_n / g;
        let rd = mag_d / g;

        let signed_n = if negative {
            let abs_n = i128::try_from(rn)
                .map_err(|_| AlephError::ArithmeticOverflow("exact rational numerator overflow".to_string()))?;
            let neg_n = abs_n
                .checked_neg()
                .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational numerator overflow".to_string()))?;
            i64::try_from(neg_n)
                .map_err(|_| AlephError::ArithmeticOverflow("exact rational numerator overflow".to_string()))?
        } else {
            i64::try_from(rn)
                .map_err(|_| AlephError::ArithmeticOverflow("exact rational numerator overflow".to_string()))?
        };
        let pos_d = i64::try_from(rd)
            .map_err(|_| AlephError::ArithmeticOverflow("exact rational denominator overflow".to_string()))?;

        Ok(Self {
            num: signed_n,
            den: pos_d,
        })
    }

    pub const fn num(self) -> i64 {
        self.num
    }

    pub const fn den(self) -> i64 {
        self.den
    }

    pub const fn is_zero(self) -> bool {
        self.num == 0
    }

    pub const fn is_one(self) -> bool {
        self.num == 1 && self.den == 1
    }

    pub fn checked_neg(self) -> Result<Self, AlephError> {
        let neg = self
            .num
            .checked_neg()
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational negation overflow".to_string()))?;
        Ok(Self {
            num: neg,
            den: self.den,
        })
    }

    pub fn checked_abs(self) -> Result<Self, AlephError> {
        if self.num < 0 {
            self.checked_neg()
        } else {
            Ok(self)
        }
    }

    pub fn recip(self) -> Result<Self, AlephError> {
        if self.num == 0 {
            return Err(AlephError::DivisionByZero(
                "cannot invert zero ExactRational".to_string(),
            ));
        }
        Self::from_i128_pair(self.den as i128, self.num as i128)
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, AlephError> {
        let left = (self.num as i128)
            .checked_mul(rhs.den as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational add overflow".to_string()))?;
        let right = (rhs.num as i128)
            .checked_mul(self.den as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational add overflow".to_string()))?;
        let num = left
            .checked_add(right)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational add overflow".to_string()))?;
        let den = (self.den as i128)
            .checked_mul(rhs.den as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational add denominator overflow".to_string()))?;
        Self::from_i128_pair(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, AlephError> {
        let left = (self.num as i128)
            .checked_mul(rhs.den as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational sub overflow".to_string()))?;
        let right = (rhs.num as i128)
            .checked_mul(self.den as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational sub overflow".to_string()))?;
        let num = left
            .checked_sub(right)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational sub overflow".to_string()))?;
        let den = (self.den as i128)
            .checked_mul(rhs.den as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational sub denominator overflow".to_string()))?;
        Self::from_i128_pair(num, den)
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, AlephError> {
        let num = (self.num as i128)
            .checked_mul(rhs.num as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational mul overflow".to_string()))?;
        let den = (self.den as i128)
            .checked_mul(rhs.den as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational mul denominator overflow".to_string()))?;
        Self::from_i128_pair(num, den)
    }

    pub fn checked_div(self, rhs: Self) -> Result<Self, AlephError> {
        if rhs.num == 0 {
            return Err(AlephError::DivisionByZero(
                "division by zero ExactRational".to_string(),
            ));
        }
        let num = (self.num as i128)
            .checked_mul(rhs.den as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational div overflow".to_string()))?;
        let den = (self.den as i128)
            .checked_mul(rhs.num as i128)
            .ok_or_else(|| AlephError::ArithmeticOverflow("exact rational div denominator overflow".to_string()))?;
        Self::from_i128_pair(num, den)
    }
}

impl Ord for ExactRational {
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = (self.num as i128) * (other.den as i128);
        let rhs = (other.num as i128) * (self.den as i128);
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for ExactRational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for ExactRational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

// ============================================================================
// Pure-Rust Signed-Magnitude BigInt (base 2^32 limbs, little-endian)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct BigInt {
    negative: bool,
    limbs: Vec<u32>,
}

fn trim_limbs(limbs: &mut Vec<u32>) {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
}

fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ordering::Equal
}

fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let max_len = a.len().max(b.len());
    let mut out = Vec::with_capacity(max_len + 1);
    let mut carry: u64 = 0;
    for i in 0..max_len {
        let av = a.get(i).copied().unwrap_or(0) as u64;
        let bv = b.get(i).copied().unwrap_or(0) as u64;
        let sum = av + bv + carry;
        out.push(sum as u32);
        carry = sum >> 32;
    }
    if carry > 0 {
        out.push(carry as u32);
    }
    trim_limbs(&mut out);
    out
}

/// Precondition: `cmp_mag(a, b) != Ordering::Less`.
fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow: i64 = 0;
    for (i, &ai) in a.iter().enumerate() {
        let av = ai as i64;
        let bv = b.get(i).copied().unwrap_or(0) as i64;
        let mut diff = av - bv - borrow;
        if diff < 0 {
            diff += 1_i64 << 32;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out.push(diff as u32);
    }
    trim_limbs(&mut out);
    out
}

fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u32; a.len() + b.len()];
    for (i, &av) in a.iter().enumerate() {
        let mut carry: u64 = 0;
        for (j, &bv) in b.iter().enumerate() {
            let prod = (av as u64) * (bv as u64) + (out[i + j] as u64) + carry;
            out[i + j] = prod as u32;
            carry = prod >> 32;
        }
        out[i + b.len()] = (out[i + b.len()] as u64 + carry) as u32;
    }
    trim_limbs(&mut out);
    out
}

fn shl1_add_bit_mag(limbs: &mut Vec<u32>, bit: u32) {
    let mut carry = bit & 1;
    for limb in limbs.iter_mut() {
        let next_carry = *limb >> 31;
        *limb = (*limb << 1) | carry;
        carry = next_carry;
    }
    if carry != 0 {
        limbs.push(carry);
    }
    trim_limbs(limbs);
}

fn div_rem_mag(a: &[u32], b: &[u32]) -> Result<(Vec<u32>, Vec<u32>), AlephError> {
    if b.is_empty() {
        return Err(AlephError::DivisionByZero(
            "BigInt division by zero".to_string(),
        ));
    }
    if a.is_empty() || cmp_mag(a, b) == Ordering::Less {
        return Ok((Vec::new(), a.to_vec()));
    }
    if b.len() == 1 && b[0] == 1 {
        return Ok((a.to_vec(), Vec::new()));
    }

    let total_bits = a.len() * 32;
    let mut q = vec![0u32; a.len()];
    let mut r: Vec<u32> = Vec::new();

    for bit_idx in (0..total_bits).rev() {
        let limb_idx = bit_idx / 32;
        let bit_pos = bit_idx % 32;
        let bit = (a[limb_idx] >> bit_pos) & 1;
        shl1_add_bit_mag(&mut r, bit);
        if cmp_mag(&r, b) != Ordering::Less {
            r = sub_mag(&r, b);
            q[limb_idx] |= 1u32 << bit_pos;
        }
    }
    trim_limbs(&mut q);
    trim_limbs(&mut r);
    Ok((q, r))
}

fn div_rem_u32_mag(a: &[u32], d: u32) -> Result<(Vec<u32>, u32), AlephError> {
    if d == 0 {
        return Err(AlephError::DivisionByZero(
            "BigInt u32 division by zero".to_string(),
        ));
    }
    let mut q = vec![0u32; a.len()];
    let mut rem: u64 = 0;
    let divisor = d as u64;
    for i in (0..a.len()).rev() {
        let cur = (rem << 32) | (a[i] as u64);
        q[i] = (cur / divisor) as u32;
        rem = cur % divisor;
    }
    trim_limbs(&mut q);
    Ok((q, rem as u32))
}

impl BigInt {
    pub fn zero() -> Self {
        Self {
            negative: false,
            limbs: Vec::new(),
        }
    }

    pub fn one() -> Self {
        Self {
            negative: false,
            limbs: vec![1],
        }
    }

    fn normalized(negative: bool, mut limbs: Vec<u32>) -> Self {
        trim_limbs(&mut limbs);
        if limbs.is_empty() {
            Self::zero()
        } else {
            Self { negative, limbs }
        }
    }

    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let lo = v as u32;
        let hi = (v >> 32) as u32;
        let limbs = if hi == 0 { vec![lo] } else { vec![lo, hi] };
        Self::normalized(false, limbs)
    }

    pub fn from_u128(v: u128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let mut limbs = Vec::new();
        let mut rem = v;
        while rem > 0 {
            limbs.push(rem as u32);
            rem >>= 32;
        }
        Self::normalized(false, limbs)
    }

    pub fn from_i64(v: i64) -> Self {
        let neg = v < 0;
        let mag = v.unsigned_abs();
        Self::normalized(neg, Self::from_u64(mag).limbs)
    }

    pub fn from_i128(v: i128) -> Self {
        let neg = v < 0;
        let mag = v.unsigned_abs();
        Self::normalized(neg, Self::from_u128(mag).limbs)
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_one(&self) -> bool {
        !self.negative && self.limbs == [1]
    }

    pub fn is_negative(&self) -> bool {
        self.negative && !self.limbs.is_empty()
    }

    pub fn abs(&self) -> Self {
        Self::normalized(false, self.limbs.clone())
    }

    pub fn neg_val(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                negative: !self.negative,
                limbs: self.limbs.clone(),
            }
        }
    }

    pub fn add_ref(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if self.negative == other.negative {
            Self::normalized(self.negative, add_mag(&self.limbs, &other.limbs))
        } else {
            match cmp_mag(&self.limbs, &other.limbs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    Self::normalized(self.negative, sub_mag(&self.limbs, &other.limbs))
                }
                Ordering::Less => {
                    Self::normalized(other.negative, sub_mag(&other.limbs, &self.limbs))
                }
            }
        }
    }

    pub fn sub_ref(&self, other: &Self) -> Self {
        self.add_ref(&other.neg_val())
    }

    pub fn mul_ref(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        Self::normalized(
            self.negative ^ other.negative,
            mul_mag(&self.limbs, &other.limbs),
        )
    }

    pub fn div_rem(&self, other: &Self) -> Result<(Self, Self), AlephError> {
        let (q_mag, r_mag) = div_rem_mag(&self.limbs, &other.limbs)?;
        let q = Self::normalized(self.negative ^ other.negative, q_mag);
        let r = Self::normalized(self.negative, r_mag);
        Ok((q, r))
    }

    pub fn gcd(&self, other: &Self) -> Self {
        let mut a = self.limbs.clone();
        let mut b = other.limbs.clone();
        while !b.is_empty() {
            if let Ok((_, r)) = div_rem_mag(&a, &b) {
                a = b;
                b = r;
            } else {
                break;
            }
        }
        Self::normalized(false, a)
    }
}

impl From<i32> for BigInt {
    fn from(v: i32) -> Self {
        Self::from_i64(v as i64)
    }
}

impl From<i64> for BigInt {
    fn from(v: i64) -> Self {
        Self::from_i64(v)
    }
}

impl From<i128> for BigInt {
    fn from(v: i128) -> Self {
        Self::from_i128(v)
    }
}

impl From<u64> for BigInt {
    fn from(v: u64) -> Self {
        Self::from_u64(v)
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_negative(), other.is_negative()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => cmp_mag(&self.limbs, &other.limbs),
            (true, true) => cmp_mag(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        if self.negative {
            write!(f, "-")?;
        }
        let mut cur = self.limbs.clone();
        let mut chunks: Vec<u32> = Vec::new();
        while !cur.is_empty() {
            let (q, rem) = div_rem_u32_mag(&cur, 1_000_000_000).map_err(|_| fmt::Error)?;
            chunks.push(rem);
            cur = q;
        }
        if let Some((last, rest)) = chunks.split_last() {
            write!(f, "{last}")?;
            for &chunk in rest.iter().rev() {
                write!(f, "{chunk:09}")?;
            }
        }
        Ok(())
    }
}

// ============================================================================
// Pure-Rust Arbitrary-Precision BigRational
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct BigRational {
    num: BigInt,
    den: BigInt,
}

impl BigRational {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigInt::one(),
        }
    }

    pub fn from_integer(num: BigInt) -> Self {
        if num.is_zero() {
            Self::zero()
        } else {
            Self {
                num,
                den: BigInt::one(),
            }
        }
    }

    pub fn from_i64(num: i64) -> Self {
        Self::from_integer(BigInt::from_i64(num))
    }

    pub fn try_new(num: BigInt, den: BigInt) -> Result<Self, AlephError> {
        if den.is_zero() {
            return Err(AlephError::DivisionByZero(
                "BigRational denominator cannot be zero".to_string(),
            ));
        }
        if num.is_zero() {
            return Ok(Self::zero());
        }
        let negative = num.is_negative() ^ den.is_negative();
        let abs_n = num.abs();
        let abs_d = den.abs();
        let g = abs_n.gcd(&abs_d);
        let (rn, _) = abs_n.div_rem(&g)?;
        let (rd, _) = abs_d.div_rem(&g)?;
        let signed_n = if negative { rn.neg_val() } else { rn };
        Ok(Self { num: signed_n, den: rd })
    }

    pub fn num(&self) -> &BigInt {
        &self.num
    }

    pub fn den(&self) -> &BigInt {
        &self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_one(&self) -> bool {
        self.num.is_one() && self.den.is_one()
    }

    pub fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    pub fn neg_val(&self) -> Self {
        Self {
            num: self.num.neg_val(),
            den: self.den.clone(),
        }
    }

    pub fn recip(&self) -> Result<Self, AlephError> {
        if self.num.is_zero() {
            return Err(AlephError::DivisionByZero(
                "cannot invert zero BigRational".to_string(),
            ));
        }
        Self::try_new(self.den.clone(), self.num.clone())
    }

    pub fn checked_add(&self, rhs: &Self) -> Result<Self, AlephError> {
        let num = self
            .num
            .mul_ref(&rhs.den)
            .add_ref(&rhs.num.mul_ref(&self.den));
        let den = self.den.mul_ref(&rhs.den);
        Self::try_new(num, den)
    }

    pub fn checked_sub(&self, rhs: &Self) -> Result<Self, AlephError> {
        let num = self
            .num
            .mul_ref(&rhs.den)
            .sub_ref(&rhs.num.mul_ref(&self.den));
        let den = self.den.mul_ref(&rhs.den);
        Self::try_new(num, den)
    }

    pub fn checked_mul(&self, rhs: &Self) -> Result<Self, AlephError> {
        let num = self.num.mul_ref(&rhs.num);
        let den = self.den.mul_ref(&rhs.den);
        Self::try_new(num, den)
    }

    pub fn checked_div(&self, rhs: &Self) -> Result<Self, AlephError> {
        if rhs.num.is_zero() {
            return Err(AlephError::DivisionByZero(
                "division by zero BigRational".to_string(),
            ));
        }
        let num = self.num.mul_ref(&rhs.den);
        let den = self.den.mul_ref(&rhs.num);
        Self::try_new(num, den)
    }

    pub fn checked_neg(&self) -> Result<Self, AlephError> {
        Ok(self.neg_val())
    }
}

impl Ord for BigRational {
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = self.num.mul_ref(&other.den);
        let rhs = other.num.mul_ref(&self.den);
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for BigRational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigRational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl Add for &BigRational {
    type Output = BigRational;
    fn add(self, rhs: Self) -> BigRational {
        let num = self
            .num
            .mul_ref(&rhs.den)
            .add_ref(&rhs.num.mul_ref(&self.den));
        let den = self.den.mul_ref(&rhs.den);
        if let Ok(r) = BigRational::try_new(num, den) {
            r
        } else {
            BigRational::zero()
        }
    }
}

impl Add for BigRational {
    type Output = BigRational;
    fn add(self, rhs: Self) -> BigRational {
        (&self).add(&rhs)
    }
}

impl Add<&BigRational> for BigRational {
    type Output = BigRational;
    fn add(self, rhs: &BigRational) -> BigRational {
        (&self).add(rhs)
    }
}

impl AddAssign for BigRational {
    fn add_assign(&mut self, rhs: Self) {
        *self = (&*self).add(&rhs);
    }
}

impl AddAssign<&BigRational> for BigRational {
    fn add_assign(&mut self, rhs: &BigRational) {
        *self = (&*self).add(rhs);
    }
}

impl Sub for &BigRational {
    type Output = BigRational;
    fn sub(self, rhs: Self) -> BigRational {
        let num = self
            .num
            .mul_ref(&rhs.den)
            .sub_ref(&rhs.num.mul_ref(&self.den));
        let den = self.den.mul_ref(&rhs.den);
        if let Ok(r) = BigRational::try_new(num, den) {
            r
        } else {
            BigRational::zero()
        }
    }
}

impl Sub for BigRational {
    type Output = BigRational;
    fn sub(self, rhs: Self) -> BigRational {
        (&self).sub(&rhs)
    }
}

impl Sub<BigRational> for &BigRational {
    type Output = BigRational;
    fn sub(self, rhs: BigRational) -> BigRational {
        self.sub(&rhs)
    }
}

impl SubAssign for BigRational {
    fn sub_assign(&mut self, rhs: Self) {
        *self = (&*self).sub(&rhs);
    }
}

impl Mul for &BigRational {
    type Output = BigRational;
    fn mul(self, rhs: Self) -> BigRational {
        let num = self.num.mul_ref(&rhs.num);
        let den = self.den.mul_ref(&rhs.den);
        if let Ok(r) = BigRational::try_new(num, den) {
            r
        } else {
            BigRational::zero()
        }
    }
}

impl Mul for BigRational {
    type Output = BigRational;
    fn mul(self, rhs: Self) -> BigRational {
        (&self).mul(&rhs)
    }
}

impl MulAssign for BigRational {
    fn mul_assign(&mut self, rhs: Self) {
        *self = (&*self).mul(&rhs);
    }
}

impl MulAssign<&BigRational> for BigRational {
    fn mul_assign(&mut self, rhs: &BigRational) {
        *self = (&*self).mul(rhs);
    }
}

impl Neg for &BigRational {
    type Output = BigRational;
    fn neg(self) -> BigRational {
        self.neg_val()
    }
}

impl Neg for BigRational {
    type Output = BigRational;
    fn neg(self) -> BigRational {
        self.neg_val()
    }
}

// ============================================================================
// Sealed CheckedExactField protocol
// ============================================================================

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::ExactRational {}
    impl Sealed for super::BigRational {}
}

pub trait CheckedExactField: sealed::Sealed + Clone + Eq + fmt::Debug + 'static {
    fn zero() -> Self;
    fn one() -> Self;
    fn is_zero(&self) -> bool;
    fn is_one(&self) -> bool;
    fn checked_neg(&self) -> Result<Self, AlephError>;
    fn checked_add(&self, rhs: &Self) -> Result<Self, AlephError>;
    fn checked_sub(&self, rhs: &Self) -> Result<Self, AlephError>;
    fn checked_mul(&self, rhs: &Self) -> Result<Self, AlephError>;
    fn checked_div(&self, rhs: &Self) -> Result<Self, AlephError>;
}

impl CheckedExactField for ExactRational {
    fn zero() -> Self {
        Self::ZERO
    }
    fn one() -> Self {
        Self::ONE
    }
    fn is_zero(&self) -> bool {
        (*self).is_zero()
    }
    fn is_one(&self) -> bool {
        (*self).is_one()
    }
    fn checked_neg(&self) -> Result<Self, AlephError> {
        (*self).checked_neg()
    }
    fn checked_add(&self, rhs: &Self) -> Result<Self, AlephError> {
        (*self).checked_add(*rhs)
    }
    fn checked_sub(&self, rhs: &Self) -> Result<Self, AlephError> {
        (*self).checked_sub(*rhs)
    }
    fn checked_mul(&self, rhs: &Self) -> Result<Self, AlephError> {
        (*self).checked_mul(*rhs)
    }
    fn checked_div(&self, rhs: &Self) -> Result<Self, AlephError> {
        (*self).checked_div(*rhs)
    }
}

impl CheckedExactField for BigRational {
    fn zero() -> Self {
        Self::zero()
    }
    fn one() -> Self {
        Self::one()
    }
    fn is_zero(&self) -> bool {
        self.is_zero()
    }
    fn is_one(&self) -> bool {
        self.is_one()
    }
    fn checked_neg(&self) -> Result<Self, AlephError> {
        self.checked_neg()
    }
    fn checked_add(&self, rhs: &Self) -> Result<Self, AlephError> {
        self.checked_add(rhs)
    }
    fn checked_sub(&self, rhs: &Self) -> Result<Self, AlephError> {
        self.checked_sub(rhs)
    }
    fn checked_mul(&self, rhs: &Self) -> Result<Self, AlephError> {
        self.checked_mul(rhs)
    }
    fn checked_div(&self, rhs: &Self) -> Result<Self, AlephError> {
        self.checked_div(rhs)
    }
}
