//! --- yaml
//! title: types_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 508b13ffecb6e62ae8b4af1d88efe904349cd3d8b588ae76e64a69d2041f97b2
//! version: 1
//! ---

#![forbid(unsafe_code)]

pub mod category;
pub mod ir;
pub mod quarantine;
pub mod topos;
// ============================================================================
// C64: Canonical Complex Number Type
// ============================================================================
//
// Phase 2C Type Consolidation: This is the single canonical definition of C64.
// All engine modules should import from here: `use crate::types::C64;`
//
// Consolidated from: sbe.rs, reactor.rs, magic_gap.rs, lefschetz_thimble.rs,
//                    majorana_transform.rs, cptp_proof_engine.rs
// ============================================================================

/// Complex number with f64 components.
///
/// Stack-allocated, Copy semantics. Implements full complex arithmetic.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    // --- Constants ---
    pub const ZERO: C64 = C64 { re: 0.0, im: 0.0 };
    pub const ONE: C64 = C64 { re: 1.0, im: 0.0 };
    pub const I: C64 = C64 { re: 0.0, im: 1.0 };
    pub const NEG_I: C64 = C64 { re: 0.0, im: -1.0 };

    // --- Constructors ---
    #[inline(always)]
    pub fn new(re: f64, im: f64) -> Self {
        C64 { re, im }
    }

    #[inline(always)]
    pub fn zero() -> Self {
        C64::ZERO
    }

    #[inline(always)]
    pub fn real(r: f64) -> Self {
        C64 { re: r, im: 0.0 }
    }

    #[inline(always)]
    pub fn from_polar(r: f64, theta: f64) -> Self {
        C64 {
            re: r * theta.cos(),
            im: r * theta.sin(),
        }
    }

    // --- Operations ---
    #[inline(always)]
    pub fn conj(self) -> Self {
        C64 {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline(always)]
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    /// Alias for norm_sq (some modules use abs_sq)
    #[inline(always)]
    pub fn abs_sq(self) -> f64 {
        self.norm_sq()
    }

    #[inline(always)]
    pub fn norm(self) -> f64 {
        self.norm_sq().sqrt()
    }

    /// Alias for norm (some modules use abs)
    #[inline(always)]
    pub fn abs(self) -> f64 {
        self.norm()
    }

    #[inline(always)]
    pub fn scale(self, s: f64) -> Self {
        C64 {
            re: self.re * s,
            im: self.im * s,
        }
    }

    /// Approximate equality within tolerance.
    pub fn approx_eq(self, other: C64, tol: f64) -> bool {
        (self - other).norm() < tol
    }

    // --- Additional Methods for L010_1 Compatibility ---

    /// The imaginary unit i = 0 + 1i.
    #[inline(always)]
    pub fn i() -> Self {
        C64::I
    }

    /// The multiplicative identity 1 + 0i.
    #[inline(always)]
    pub fn one() -> Self {
        C64::ONE
    }

    /// Phase angle arg(z) = atan2(im, re) in radians, range [-pi, pi].
    #[inline(always)]
    pub fn phase(self) -> f64 {
        self.im.atan2(self.re)
    }

    /// Phase angle in degrees.
    #[inline(always)]
    pub fn phase_deg(self) -> f64 {
        self.phase() * 180.0 / std::f64::consts::PI
    }

    /// Alias for norm (magnitude).
    #[inline(always)]
    pub fn mag(self) -> f64 {
        self.norm()
    }

    /// Alias for norm_sq (magnitude squared).
    #[inline(always)]
    pub fn mag_sq(self) -> f64 {
        self.norm_sq()
    }

    /// Multiplicative inverse: 1/z.
    #[inline(always)]
    pub fn inv(self) -> Self {
        C64::ONE / self
    }
}

// --- Arithmetic Operators ---

impl std::ops::Add for C64 {
    type Output = C64;
    #[inline(always)]
    fn add(self, rhs: C64) -> C64 {
        C64 {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }
}

impl std::ops::AddAssign for C64 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: C64) {
        self.re += rhs.re;
        self.im += rhs.im;
    }
}

impl std::ops::Sub for C64 {
    type Output = C64;
    #[inline(always)]
    fn sub(self, rhs: C64) -> C64 {
        C64 {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }
}

impl std::ops::Mul for C64 {
    type Output = C64;
    #[inline(always)]
    fn mul(self, rhs: C64) -> C64 {
        C64 {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

impl std::ops::Mul<f64> for C64 {
    type Output = C64;
    #[inline(always)]
    fn mul(self, s: f64) -> C64 {
        C64 {
            re: self.re * s,
            im: self.im * s,
        }
    }
}

impl std::ops::Div for C64 {
    type Output = C64;
    fn div(self, rhs: C64) -> C64 {
        let d = rhs.norm_sq();
        if d < 1e-60 {
            return C64::ZERO;
        }
        C64::new(
            (self.re * rhs.re + self.im * rhs.im) / d,
            (self.im * rhs.re - self.re * rhs.im) / d,
        )
    }
}

impl std::ops::Neg for C64 {
    type Output = C64;
    #[inline(always)]
    fn neg(self) -> C64 {
        C64::new(-self.re, -self.im)
    }
}

impl std::fmt::Display for C64 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.im >= 0.0 {
            write!(f, "{:.6}+{:.6}i", self.re, self.im)
        } else {
            write!(f, "{:.6}{:.6}i", self.re, self.im)
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_c64_basic() {
        let z = C64::new(1.0, 2.0);
        assert_eq!(z.re, 1.0);
        assert_eq!(z.im, 2.0);
    }

    #[test]
    fn test_c64_constants() {
        assert_eq!(C64::ZERO.re, 0.0);
        assert_eq!(C64::ZERO.im, 0.0);
        assert_eq!(C64::ONE.re, 1.0);
        assert_eq!(C64::ONE.im, 0.0);
        assert_eq!(C64::I.re, 0.0);
        assert_eq!(C64::I.im, 1.0);
        assert_eq!(C64::NEG_I.re, 0.0);
        assert_eq!(C64::NEG_I.im, -1.0);
    }

    #[test]
    fn test_c64_arithmetic() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);

        // Addition
        let sum = a + b;
        assert_eq!(sum.re, 4.0);
        assert_eq!(sum.im, 6.0);

        // Subtraction
        let diff = b - a;
        assert_eq!(diff.re, 2.0);
        assert_eq!(diff.im, 2.0);

        // Multiplication: (1+2i)(3+4i) = 3 + 4i + 6i + 8i^2 = 3 + 10i - 8 = -5 + 10i
        let prod = a * b;
        assert_eq!(prod.re, -5.0);
        assert_eq!(prod.im, 10.0);

        // Conjugate
        let conj = a.conj();
        assert_eq!(conj.re, 1.0);
        assert_eq!(conj.im, -2.0);

        // Norm squared: |1+2i|^2 = 1 + 4 = 5
        assert_eq!(a.norm_sq(), 5.0);
        assert_eq!(a.abs_sq(), 5.0); // alias

        // Norm: sqrt(5)
        assert!((a.norm() - 5.0_f64.sqrt()).abs() < 1e-10);
        assert!((a.abs() - 5.0_f64.sqrt()).abs() < 1e-10); // alias
    }

    #[test]
    fn test_c64_division() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);

        // (1+2i)/(3+4i) = (1+2i)(3-4i)/|3+4i|^2 = (3-4i+6i-8i^2)/25 = (11+2i)/25
        let quot = a / b;
        assert!((quot.re - 11.0 / 25.0).abs() < 1e-10);
        assert!((quot.im - 2.0 / 25.0).abs() < 1e-10);

        // Division by near-zero returns ZERO
        let tiny = C64::new(1e-61, 0.0);
        let result = a / tiny;
        assert_eq!(result, C64::ZERO);
    }

    #[test]
    fn test_c64_from_polar() {
        use std::f64::consts::PI;

        // r=1, theta=0 -> 1+0i
        let z1 = C64::from_polar(1.0, 0.0);
        assert!((z1.re - 1.0).abs() < 1e-10);
        assert!(z1.im.abs() < 1e-10);

        // r=1, theta=PI/2 -> 0+i
        let z2 = C64::from_polar(1.0, PI / 2.0);
        assert!(z2.re.abs() < 1e-10);
        assert!((z2.im - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_c64_approx_eq() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(1.0 + 1e-10, 2.0 - 1e-10);
        assert!(a.approx_eq(b, 1e-9));
        assert!(!a.approx_eq(C64::ZERO, 1e-9));
    }
}
