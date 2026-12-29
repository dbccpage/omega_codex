//! Dephased 6x6 complex Hadamard matrix interval evaluators, exact Eisenstein `Z[omega]`
//! 400-corner `R`-invariant, and normalized/unnormalized MUB overlap enclosures.
//!
//! ## Normalization Conventions
//! - A [`ComplexMatrix6`] represents an **unnormalized** `6x6` complex Hadamard matrix `H`
//!   whose target entries satisfy `|H_{jk}| = 1` and `H^* H = 6 I_6`.
//! - Its normalized unitary basis matrix is `H_hat = H / sqrt(6)`, with columns `h_hat_j = h_j / sqrt(6)`.
//! - A flat candidate vector `v in T^6` (`|v_k| = 1`) corresponds to the unit vector `v_hat = v / sqrt(6)`.
//! - Consequently:
//!   - `unnormalized_overlap_sq(h_j, v) = |<h_j, v>|^2` equals `6` iff `h_hat_j` and `v_hat` are
//!     mutually unbiased (`0` iff orthogonal, `36` iff collinear).
//!   - `normalized_overlap_sq(h_j, v) = |<h_hat_j, v_hat>|^2 = |<h_j, v>|^2 / 36` equals `1/6` iff
//!     `h_hat_j` and `v_hat` are mutually unbiased (`0` iff orthogonal, `1` iff collinear).
//!   - `unbiased_overlap_residual(h_j, v) = |<h_j, v>|^2 / 36 - 1/6` vanishes iff unbiased.
//!
//! Zero floating-point operations (binary32/binary64) anywhere in this module.

use num_bigint::BigInt;
use num_rational::BigRational;

use crate::n6_cover::interval::{dot_z, exp_2pi_i, omega_roots, ScaleR, ScaleZ};

/// Canonical Tao 6x6 exponent matrix modulo 3 (matches `OAI.MUB6.taoExponent` in Lean).
/// Entry `(j, k)` represents `omega^{TAO_EXPONENT[j][k]}` with `omega = exp(2*pi*i/3)`.
pub const TAO_EXPONENT: [[u8; 6]; 6] = [
    [0, 0, 0, 0, 0, 0],
    [0, 0, 1, 2, 2, 1],
    [0, 1, 0, 1, 2, 2],
    [0, 2, 1, 0, 1, 2],
    [0, 2, 2, 1, 0, 1],
    [0, 1, 2, 2, 1, 0],
];

/// Permuted Tao 6x6 exponent matrix (`taoPerm = [0, 1, 2, 5, 4, 3]`, matches `TAO_PHASES` in `frame_potential.rs`).
pub const TAO_EXPONENT_PERMUTED: [[u8; 6]; 6] = [
    [0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 2, 2],
    [0, 1, 0, 2, 2, 1],
    [0, 1, 2, 0, 1, 2],
    [0, 2, 2, 1, 0, 1],
    [0, 2, 1, 2, 1, 0],
];

/// `6x6` complex matrix enclosed over [`ScaleZ`] (column-indexed helpers provided).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComplexMatrix6 {
    pub entries: [[ScaleZ; 6]; 6],
}

impl ComplexMatrix6 {
    #[inline]
    pub const fn new(entries: [[ScaleZ; 6]; 6]) -> Self {
        Self { entries }
    }

    #[inline]
    pub fn col(&self, j: usize) -> [ScaleZ; 6] {
        [
            self.entries[0][j],
            self.entries[1][j],
            self.entries[2][j],
            self.entries[3][j],
            self.entries[4][j],
            self.entries[5][j],
        ]
    }

    #[inline]
    pub fn row(&self, i: usize) -> [ScaleZ; 6] {
        self.entries[i]
    }

    /// Construct from a `6x6` matrix of phase intervals in cycles (`H_{jk} = exp(2*pi*i * theta_{jk})`).
    pub fn from_phase_cycles(cycles: &[[ScaleR; 6]; 6]) -> Self {
        let entries = std::array::from_fn(|j| {
            std::array::from_fn(|k| exp_2pi_i(cycles[j][k]))
        });
        Self { entries }
    }

    /// Construct from a `6x6` matrix of exact rational phases in cycles.
    pub fn from_rational_phase_cycles(cycles: &[[BigRational; 6]; 6]) -> Result<Self, String> {
        let mut sr_cycles = [[ScaleR::ZERO; 6]; 6];
        for j in 0..6 {
            for k in 0..6 {
                sr_cycles[j][k] = ScaleR::from_rational(&cycles[j][k])?;
            }
        }
        Ok(Self::from_phase_cycles(&sr_cycles))
    }

    /// Standard 6x6 Fourier matrix `(F_6)_{jk} = exp(2*pi*i * j * k / 6)`.
    pub fn fourier_f6() -> Self {
        let entries = std::array::from_fn(|j| {
            std::array::from_fn(|k| {
                let phase = ScaleR::from_ratio_i128((j * k) as i128, 6)
                    .expect("rational phase fits in ScaleR");
                exp_2pi_i(phase)
            })
        });
        Self { entries }
    }

    /// Two-parameter transposed Fourier-Diţă family `F^T(2*pi*a, 2*pi*b)` (`DESIGN.md` §3.1):
    /// `[[F_3, E(a,b) F_3], [F_3, -E(a,b) F_3]]`, `E(a,b) = diag(1, exp(2*pi*i*a), exp(2*pi*i*b))`,
    /// `(F_3)_{jk} = exp(2*pi*i*j*k/3)`.
    ///
    /// Note: works uniformly for both point parameters and interval boxes `(a_cycles, b_cycles)`.
    pub fn fourier_dita(a_cycles: ScaleR, b_cycles: ScaleR) -> Self {
        let f3: [[ScaleZ; 3]; 3] = std::array::from_fn(|j| {
            std::array::from_fn(|k| {
                let phase = ScaleR::from_ratio_i128((j * k) as i128, 3)
                    .expect("j*k/3 fits in ScaleR");
                exp_2pi_i(phase)
            })
        });
        let diag = [ScaleZ::ONE, exp_2pi_i(a_cycles), exp_2pi_i(b_cycles)];
        let mut entries = [[ScaleZ::ZERO; 6]; 6];
        for j in 0..3 {
            for k in 0..3 {
                let left = f3[j][k];
                let right = diag[j] * f3[j][k];
                entries[j][k] = left;
                entries[j + 3][k] = left;
                entries[j][k + 3] = right;
                entries[j + 3][k + 3] = -right;
            }
        }
        Self { entries }
    }

    /// Enclose the tubular collar `H(B, eps)` around `F^T(2*pi*a, 2*pi*b)` for `(a, b)` in
    /// `(a_box, b_box)` with entrywise perturbation `[-eps, +eps] + i[-eps, +eps]`.
    pub fn fourier_dita_with_collar(
        a_box: ScaleR,
        b_box: ScaleR,
        eps_re_im: ScaleR,
    ) -> Result<Self, String> {
        if eps_re_im.lo.is_negative() {
            return Err("collar radius eps_re_im must be non-negative".to_string());
        }
        let base = Self::fourier_dita(a_box, b_box);
        let pad = ScaleR::from_raw(eps_re_im.hi.neg_val(), eps_re_im.hi);
        let entries = std::array::from_fn(|j| {
            std::array::from_fn(|k| {
                let z = base.entries[j][k];
                ScaleZ::new(z.re + pad, z.im + pad)
            })
        });
        Ok(Self { entries })
    }

    /// Szöllősi two-circulant 6x6 matrix `[[A, B], [B^*, -A^*]]`, where
    /// `A = circ(1, a1, a2)` and `B = circ(1, b1, b2)`.
    ///
    /// When `|a1| = |a2| = |b1| = |b2| = 1` and `a1 + a2*conj(a1) + conj(a2) + b1 + b2*conj(b1) + conj(b2) = 0`,
    /// the resulting matrix is a complex Hadamard matrix (`H^* H = 6 I_6`).
    pub fn szollosi_two_circulant(a1: ScaleZ, a2: ScaleZ, b1: ScaleZ, b2: ScaleZ) -> Self {
        let a = [
            [ScaleZ::ONE, a1, a2],
            [a2, ScaleZ::ONE, a1],
            [a1, a2, ScaleZ::ONE],
        ];
        let b = [
            [ScaleZ::ONE, b1, b2],
            [b2, ScaleZ::ONE, b1],
            [b1, b2, ScaleZ::ONE],
        ];
        let mut entries = [[ScaleZ::ZERO; 6]; 6];
        for j in 0..3 {
            for k in 0..3 {
                entries[j][k] = a[j][k];
                entries[j][k + 3] = b[j][k];
                // B^* has (j,k) = conj(B[k][j]); -A^* has (j,k) = -conj(A[k][j]).
                entries[j + 3][k] = b[k][j].conj();
                entries[j + 3][k + 3] = -a[k][j].conj();
            }
        }
        Self { entries }
    }

    /// One-parameter family inside the Szöllősi two-circulant / Karlsson-intersecting locus:
    /// sets `a2 = 1`, `b2 = 1`, `a1 = exp(2*pi*i*theta1_cycles)`, and solves
    /// `Re(b1) = -1 - Re(a1)`, `Im(b1) = sqrt(1 - Re(b1)^2)` (requiring `cos(2*pi*theta1) <= 0`).
    pub fn karlsson_f6_or_szollosi(theta1_cycles: ScaleR) -> Result<Self, String> {
        let a1 = exp_2pi_i(theta1_cycles);
        let neg_one = ScaleR::NEG_ONE;
        let b1_re = neg_one - a1.re;
        let rad = ScaleR::ONE - b1_re.sq();
        if rad.lo.is_negative() {
            return Err(
                "karlsson_f6_or_szollosi requires cos(2*pi*theta1) <= 0 so |Re(b1)| <= 1"
                    .to_string(),
            );
        }
        let b1_im = rad.sqrt()?;
        let b1 = ScaleZ::new(b1_re, b1_im);
        Ok(Self::szollosi_two_circulant(a1, ScaleZ::ONE, b1, ScaleZ::ONE))
    }

    /// Tao's isolated complex Hadamard matrix `T_6` (`omega^{TAO_EXPONENT[j][k]}`).
    pub fn tao_t6() -> Self {
        let roots = omega_roots().expect("omega_roots fits in ScaleZ");
        let entries = std::array::from_fn(|j| {
            std::array::from_fn(|k| roots[TAO_EXPONENT[j][k] as usize])
        });
        Self { entries }
    }

    /// Entrywise conjugate transpose `H^*`.
    pub fn conj_transpose(&self) -> Self {
        let entries = std::array::from_fn(|j| {
            std::array::from_fn(|k| self.entries[k][j].conj())
        });
        Self { entries }
    }

    /// Maximum deviation of `|H_{jk}|^2 - 1` across all 36 entries (outward enclosure of `max | |H_{jk}|^2 - 1 |`).
    pub fn unit_modulus_defect(&self) -> ScaleR {
        let mut max_dev = ScaleR::ZERO;
        for entry in self.entries.iter().flatten() {
            let dev = (entry.norm_sq() - ScaleR::ONE).abs();
            max_dev = ScaleR::from_raw(max_dev.lo.max(dev.lo), max_dev.hi.max(dev.hi));
        }
        max_dev
    }

    /// Upper bound enclosure on column orthogonality defect `max_{i,j} |(H^* H)_{ij} - 6 * delta_{ij}|`.
    /// Returns `(max_diag_dev_upper, max_offdiag_mag_sq_upper)` as `(ScaleR, ScaleR)`.
    pub fn orthogonality_defect(&self) -> (ScaleR, ScaleR) {
        let six = ScaleR::from_int(6);
        let mut max_diag_dev = ScaleR::ZERO;
        let mut max_offdiag_sq = ScaleR::ZERO;
        for i in 0..6 {
            let ci = self.col(i);
            for j in i..6 {
                let cj = self.col(j);
                let ip = dot_z(&ci, &cj);
                if i == j {
                    let a = (ip.re - six).abs();
                    let b = ip.im.abs();
                    let dev = ScaleR::from_raw(a.lo.max(b.lo), a.hi.max(b.hi));
                    max_diag_dev = ScaleR::from_raw(
                        max_diag_dev.lo.max(dev.lo),
                        max_diag_dev.hi.max(dev.hi),
                    );
                } else {
                    let mag_sq = ip.norm_sq();
                    max_offdiag_sq = ScaleR::from_raw(
                        max_offdiag_sq.lo.max(mag_sq.lo),
                        max_offdiag_sq.hi.max(mag_sq.hi),
                    );
                }
            }
        }
        (max_diag_dev, max_offdiag_sq)
    }

    /// Interval enclosure of the 3x3 corner `R`-invariant (`arXiv:2611.06917v1` Eq. (16))
    /// for rows `rows` and columns `cols`.
    pub fn corner_r_invariant_interval(&self, rows: [usize; 3], cols: [usize; 3]) -> ScaleR {
        let e: [[ScaleZ; 3]; 3] = std::array::from_fn(|a| {
            std::array::from_fn(|b| self.entries[rows[a]][cols[b]])
        });
        let mut s = ScaleZ::ZERO;
        let mut t = ScaleZ::ZERO;
        let mut r = ScaleZ::ZERO;
        for ((&e0, &e1), &e2) in e[0].iter().zip(e[1].iter()).zip(e[2].iter()) {
            s = s - e1 * e0.conj();
            t = t - e2 * e0.conj();
            r = r - e2 * e1.conj();
        }
        let x = s.norm_sq();
        let y = t.norm_sq();
        let z = r.norm_sq();
        let p = x + y + z;
        let srt = s * r * t.conj();
        let j_val = ScaleR::from_int(2) * srt.re;
        let g = ScaleR::from_int(27) - ScaleR::from_int(3) * p + j_val;
        let eta = ScaleR::from_int(9) - p + j_val;
        let chi = x * y + x * z + y * z - x * y * z
            - (p - ScaleR::from_int(9)) * (p - ScaleR::from_int(18))
            + (p - ScaleR::from_int(15)) * j_val;
        ScaleR::from_int(4) * g.sq() * eta - chi.sq()
    }

    /// Check whether a candidate flat vector `v` (`|v_k| = 1`) is excluded from being unbiased
    /// to `H/sqrt(6)` by at least one column `j` (`1/6 not in |<h_j, v>|^2 / 36`).
    /// Returns `Some((col_idx, strict_margin))` where `strict_margin > 0` bounds
    /// `| |<h_j, v>|^2 / 36 - 1/6 | >= strict_margin`.
    pub fn exclude_unbiased_vector(&self, v: &[ScaleZ; 6]) -> Option<(usize, ScaleR)> {
        let sixth = ScaleR::from_ratio_i128(1, 6).expect("1/6 fits in ScaleR");
        let thirty_six = ScaleR::from_int(36);
        for j in 0..6 {
            let col = self.col(j);
            let norm_ov = dot_z(&col, v).norm_sq().checked_div(thirty_six).ok()?;
            let res = norm_ov - sixth;
            if res.strictly_positive() {
                return Some((j, ScaleR::from_raw(res.lo, res.lo)));
            }
            if res.strictly_negative() {
                let m = res.hi.neg_val();
                return Some((j, ScaleR::from_raw(m, m)));
            }
        }
        None
    }
}

/// Unnormalized squared overlap `|<col, v>|^2` (equals `6` for mutually unbiased flat vectors).
#[inline]
pub fn unnormalized_overlap_sq(col: &[ScaleZ; 6], v: &[ScaleZ; 6]) -> ScaleR {
    dot_z(col, v).norm_sq()
}

/// Normalized squared overlap `|<col, v>|^2 / 36` (equals `1/6` for mutually unbiased flat vectors).
#[inline]
pub fn normalized_overlap_sq(col: &[ScaleZ; 6], v: &[ScaleZ; 6]) -> ScaleR {
    let thirty_six = ScaleR::from_int(36);
    dot_z(col, v)
        .norm_sq()
        .checked_div(thirty_six)
        .expect("36 > 0")
}

/// Residual `|<col, v>|^2 / 36 - 1/6` (vanishes iff mutually unbiased).
#[inline]
pub fn unbiased_overlap_residual(col: &[ScaleZ; 6], v: &[ScaleZ; 6]) -> ScaleR {
    let sixth = ScaleR::from_ratio_i128(1, 6).expect("1/6 fits in ScaleR");
    normalized_overlap_sq(col, v) - sixth
}

/// Build an unnormalized flat vector `v in T^6` from 5 phase intervals `phi_2..phi_6` in cycles (`phi_1 = 0`).
pub fn flat_vector_from_5_cycles(phases: &[ScaleR; 5]) -> [ScaleZ; 6] {
    [
        ScaleZ::ONE,
        exp_2pi_i(phases[0]),
        exp_2pi_i(phases[1]),
        exp_2pi_i(phases[2]),
        exp_2pi_i(phases[3]),
        exp_2pi_i(phases[4]),
    ]
}

// ---------------------------------------------------------------------------
// Exact Eisenstein Integers Z[omega] (`a + b*omega`, `omega^2 + omega + 1 = 0`)
// ---------------------------------------------------------------------------

/// Exact element `a + b * omega` of `Z[omega]`, where `omega = exp(2*pi*i/3)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Eisenstein {
    pub a: i128,
    pub b: i128,
}

impl Eisenstein {
    pub const ZERO: Self = Self { a: 0, b: 0 };
    pub const ONE: Self = Self { a: 1, b: 0 };
    pub const OMEGA: Self = Self { a: 0, b: 1 };
    pub const OMEGA_SQ: Self = Self { a: -1, b: -1 };

    #[inline]
    pub const fn new(a: i128, b: i128) -> Self {
        Self { a, b }
    }

    /// `zeta_6^exp` where `zeta_6 = exp(2*pi*i/6) = 1 + omega = -omega^2`.
    #[inline]
    pub const fn zeta6_pow(exp: usize) -> Self {
        match exp % 6 {
            0 => Self::ONE,
            1 => Self::new(1, 1),     // 1 + omega = -omega^2
            2 => Self::OMEGA,         // omega
            3 => Self::new(-1, 0),    // -1
            4 => Self::new(-1, -1),   // omega^2 = -1 - omega
            5 => Self::new(0, -1),    // -omega
            _ => unreachable!(),
        }
    }

    /// `omega^exp` for `exp mod 3`.
    #[inline]
    pub const fn omega_pow(exp: usize) -> Self {
        match exp % 3 {
            0 => Self::ONE,
            1 => Self::OMEGA,
            2 => Self::OMEGA_SQ,
            _ => unreachable!(),
        }
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            a: self.a + rhs.a,
            b: self.b + rhs.b,
        }
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        Self {
            a: self.a - rhs.a,
            b: self.b - rhs.b,
        }
    }

    #[inline]
    pub const fn neg(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
        }
    }

    /// Conjugate `conj(a + b*omega) = a + b*(-1 - omega) = (a - b) - b*omega`.
    #[inline]
    pub const fn conj(self) -> Self {
        Self {
            a: self.a - self.b,
            b: -self.b,
        }
    }

    #[inline]
    pub const fn mul(self, rhs: Self) -> Self {
        // (a + b*w)(c + d*w) = ac + (ad + bc)w + bd(-1 - w) = (ac - bd) + (ad + bc - bd)w
        let ac = self.a * rhs.a;
        let ad = self.a * rhs.b;
        let bc = self.b * rhs.a;
        let bd = self.b * rhs.b;
        Self {
            a: ac - bd,
            b: ad + bc - bd,
        }
    }

    /// Exact squared modulus `|a + b*omega|^2 = a^2 - a*b + b^2`.
    #[inline]
    pub const fn norm_sq(self) -> i128 {
        self.a * self.a - self.a * self.b + self.b * self.b
    }

    /// Exact `2 * Re(a + b*omega) = 2*a - b`.
    #[inline]
    pub const fn two_re(self) -> i128 {
        2 * self.a - self.b
    }
}

/// Exact `6x6` matrix over `Z[omega]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EisensteinMatrix6 {
    pub entries: [[Eisenstein; 6]; 6],
}

impl EisensteinMatrix6 {
    pub fn fourier_f6() -> Self {
        let entries = std::array::from_fn(|j| {
            std::array::from_fn(|k| Eisenstein::zeta6_pow(j * k))
        });
        Self { entries }
    }

    pub fn tao_t6() -> Self {
        let entries = std::array::from_fn(|j| {
            std::array::from_fn(|k| Eisenstein::omega_pow(TAO_EXPONENT[j][k] as usize))
        });
        Self { entries }
    }

    pub fn tao_t6_permuted() -> Self {
        let entries = std::array::from_fn(|j| {
            std::array::from_fn(|k| Eisenstein::omega_pow(TAO_EXPONENT_PERMUTED[j][k] as usize))
        });
        Self { entries }
    }

    /// Exact integer 3x3 corner `R`-invariant in `i128` (`arXiv:2611.06917v1` Eq. (16)).
    pub fn corner_r_invariant(&self, rows: [usize; 3], cols: [usize; 3]) -> i128 {
        let e: [[Eisenstein; 3]; 3] = std::array::from_fn(|a| {
            std::array::from_fn(|b| self.entries[rows[a]][cols[b]])
        });
        let mut s = Eisenstein::ZERO;
        let mut t = Eisenstein::ZERO;
        let mut r = Eisenstein::ZERO;
        for ((&e0, &e1), &e2) in e[0].iter().zip(e[1].iter()).zip(e[2].iter()) {
            s = s.sub(e1.mul(e0.conj()));
            t = t.sub(e2.mul(e0.conj()));
            r = r.sub(e2.mul(e1.conj()));
        }
        let x = s.norm_sq();
        let y = t.norm_sq();
        let z = r.norm_sq();
        let p = x + y + z;
        let j = s.mul(r).mul(t.conj()).two_re();
        let g = 27 - 3 * p + j;
        let eta = 9 - p + j;
        let chi = x * y + x * z + y * z - x * y * z - (p - 9) * (p - 18) + (p - 15) * j;
        4 * g * g * eta - chi * chi
    }

    /// Exact `BigInt` version of `corner_r_invariant` (zero overflow risk for arbitrary inputs).
    pub fn corner_r_invariant_bigint(&self, rows: [usize; 3], cols: [usize; 3]) -> BigInt {
        // Each pair (a, b) denotes a + b*w, where w^2 = -1 - w.
        let gram = |i: usize, j: usize| {
            let mut a = BigInt::from(0);
            let mut b = BigInt::from(0);
            for &col in &cols {
                let u = self.entries[rows[i]][col];
                let v = self.entries[rows[j]][col];
                let (ua, ub) = (BigInt::from(u.a), BigInt::from(u.b));
                let (va, vb) = (BigInt::from(v.a), BigInt::from(v.b));
                // Subtract u * conj(v), promoting before the first product.
                a -= &ua * (&va - &vb) + &ub * &vb;
                b -= &ub * &va - &ua * &vb;
            }
            (a, b)
        };
        let norm_sq = |(a, b): &(BigInt, BigInt)| a * a - a * b + b * b;
        let s = gram(1, 0);
        let t = gram(2, 0);
        let r = gram(2, 1);
        let (x, y, z) = (norm_sq(&s), norm_sq(&t), norm_sq(&r));
        let p = &x + &y + &z;
        let sr_a = &s.0 * &r.0 - &s.1 * &r.1;
        let sr_b = &s.0 * &r.1 + &s.1 * (&r.0 - &r.1);
        // Twice the real inner product of s*r with t.
        let j = sr_a * (2 * &t.0 - &t.1) + sr_b * (2 * &t.1 - &t.0);
        let g = BigInt::from(27) - BigInt::from(3) * &p + &j;
        let eta = BigInt::from(9) - &p + &j;
        let chi = &x * &y + &x * &z + &y * &z - &x * &y * &z
            - (&p - BigInt::from(9)) * (&p - BigInt::from(18))
            + (&p - BigInt::from(15)) * &j;
        BigInt::from(4) * &g * &g * eta - &chi * &chi
    }

    /// Evaluate the exact `R`-invariant across all `C(6,3)^2 = 400` three-row, three-column corners.
    pub fn all_400_corner_r_invariants(&self) -> Vec<i128> {
        let triples = three_subsets_of_6();
        let mut out = Vec::with_capacity(400);
        for &r in &triples {
            for &c in &triples {
                out.push(self.corner_r_invariant(r, c));
            }
        }
        out
    }
}

/// All `C(6,3) = 20` ordered 3-element subsets of `{0..5}`.
pub fn three_subsets_of_6() -> Vec<[usize; 3]> {
    let mut out = Vec::with_capacity(20);
    for a in 0..6 {
        for b in (a + 1)..6 {
            for c in (b + 1)..6 {
                out.push([a, b, c]);
            }
        }
    }
    out
}

/// Helper: exact `BigRational(n, d)` for tests/callers.
pub fn rat_i64(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fourier_f6_and_dita_are_exact_hadamard() {
        let f6 = ComplexMatrix6::fourier_f6();
        assert!(f6.unit_modulus_defect().contains_zero());
        let (diag_dev, off_sq) = f6.orthogonality_defect();
        assert!(diag_dev.contains_zero());
        assert!(off_sq.contains_zero());
        assert!(diag_dev.hi_rational() < rat_i64(1, 1_000_000_000));
        assert!(off_sq.hi_rational() < rat_i64(1, 1_000_000_000));

        // Non-trivial point on Fourier-Dita torus
        let a = ScaleR::from_ratio_i128(1, 7).unwrap();
        let b = ScaleR::from_ratio_i128(-2, 11).unwrap();
        let ft = ComplexMatrix6::fourier_dita(a, b);
        assert!(ft.unit_modulus_defect().contains_zero());
        let (d2, o2) = ft.orthogonality_defect();
        assert!(d2.contains_zero());
        assert!(o2.contains_zero());
        assert!(o2.hi_rational() < rat_i64(1, 1_000_000_000));
    }

    #[test]
    fn fourier_dita_collar_contains_center_and_perturbed_matrices() {
        let a_box = ScaleR::from_rational_pair(&rat_i64(-1, 12), &rat_i64(0, 1)).unwrap();
        let b_box = ScaleR::from_rational_pair(&rat_i64(0, 1), &rat_i64(1, 12)).unwrap();
        let eps = ScaleR::from_ratio_i128(1, 1000).unwrap();
        let collar = ComplexMatrix6::fourier_dita_with_collar(a_box, b_box, eps).unwrap();

        let pt_a = ScaleR::from_ratio_i128(-1, 24).unwrap();
        let pt_b = ScaleR::from_ratio_i128(1, 24).unwrap();
        let pt_mat = ComplexMatrix6::fourier_dita(pt_a, pt_b);
        for j in 0..6 {
            for k in 0..6 {
                let cz = collar.entries[j][k];
                let pz = pt_mat.entries[j][k];
                assert!(cz.re.lo <= pz.re.lo && pz.re.hi <= cz.re.hi);
                assert!(cz.im.lo <= pz.im.lo && pz.im.hi <= cz.im.hi);
            }
        }
    }

    #[test]
    fn szollosi_1param_and_tao_are_valid_hadamard() {
        // Check Karlsson/Szollosi 1-parameter family at theta1 = 1/3 (cos = -1/2) and theta1 = 3/8 (cos = -sqrt(2)/2)
        for (num, den) in [(1, 3), (3, 8), (5, 12), (1, 2)] {
            let th = ScaleR::from_ratio_i128(num, den).unwrap();
            let k_mat = ComplexMatrix6::karlsson_f6_or_szollosi(th).unwrap();
            assert!(k_mat.unit_modulus_defect().contains_zero());
            let (d, o) = k_mat.orthogonality_defect();
            assert!(d.contains_zero());
            assert!(o.contains_zero());
            assert!(o.hi_rational() < rat_i64(1, 1_000_000_000));
        }

        // Negative control: cos(2*pi * 1/8) > 0 must fail
        assert!(ComplexMatrix6::karlsson_f6_or_szollosi(ScaleR::from_ratio_i128(1, 8).unwrap()).is_err());

        // Tao's matrix T_6
        let t6 = ComplexMatrix6::tao_t6();
        assert!(t6.unit_modulus_defect().contains_zero());
        let (td, to) = t6.orthogonality_defect();
        assert!(td.contains_zero());
        assert!(to.contains_zero());
        assert!(to.hi_rational() < rat_i64(1, 1_000_000_000));
    }

    #[test]
    fn exact_400_corner_r_invariant_separates_f6_and_tao() {
        let f6_e = EisensteinMatrix6::fourier_f6();
        let f6_r = f6_e.all_400_corner_r_invariants();
        assert_eq!(f6_r.len(), 400);
        assert!(f6_r.iter().all(|&r| r == 0));

        for tao_e in [
            EisensteinMatrix6::tao_t6(),
            EisensteinMatrix6::tao_t6_permuted(),
        ] {
            let tao_r = tao_e.all_400_corner_r_invariants();
            assert_eq!(tao_r.len(), 400);
            let zeros = tao_r.iter().filter(|&&r| r == 0).count();
            let val_243 = tao_r.iter().filter(|&&r| r == 243).count();
            assert_eq!(zeros, 40);
            assert_eq!(val_243, 360);
        }

        // Cross-check interval R-invariant on Tao T_6 against exact Eisenstein result
        let t6_int = ComplexMatrix6::tao_t6();
        let t6_ex = EisensteinMatrix6::tao_t6();
        for &rows in &[ [0, 1, 2], [1, 2, 3], [0, 3, 5] ] {
            for &cols in &[ [0, 1, 2], [1, 3, 4], [2, 4, 5] ] {
                let exact_r = BigRational::from_integer(t6_ex.corner_r_invariant_bigint(rows, cols));
                let iv_r = t6_int.corner_r_invariant_interval(rows, cols);
                assert!(iv_r.contains_rational(&exact_r));
            }
        }
    }

    #[test]
    fn bigint_corner_promotes_before_gram_products() {
        let mut matrix = EisensteinMatrix6 { entries: [[Eisenstein::ZERO; 6]; 6] };
        let q = Eisenstein::new(i128::MIN, i128::MAX);
        matrix.entries[0][0] = q;
        matrix.entries[1][0] = q;
        // Only s is nonzero. Substituting p = |s|^2 in R gives -p^2 (p-9)^2.
        let (a, b) = (BigInt::from(q.a), BigInt::from(q.b));
        let p = (&a * &a - &a * &b + &b * &b).pow(2);
        let expected = -p.pow(2) * (&p - BigInt::from(9)).pow(2);
        assert_eq!(matrix.corner_r_invariant_bigint([0, 1, 2], [0, 1, 2]), expected);
    }

    #[test]
    fn overlap_normalization_and_unbiased_exclusion_match_conventions() {
        let f6 = ComplexMatrix6::fourier_f6();
        // Column 0 of F_6 is (1,1,1,1,1,1); standard vector (1,1,1,1,1,1) has |<h0, v>|^2 = 36 => normalized = 1 != 1/6
        let all_ones = flat_vector_from_5_cycles(&[ScaleR::ZERO; 5]);
        assert!(unnormalized_overlap_sq(&f6.col(0), &all_ones).contains_rational(&rat_i64(36, 1)));
        assert!(normalized_overlap_sq(&f6.col(0), &all_ones).contains_rational(&rat_i64(1, 1)));
        assert!(unbiased_overlap_residual(&f6.col(0), &all_ones).contains_rational(&rat_i64(5, 6)));

        let excluded = f6.exclude_unbiased_vector(&all_ones);
        assert!(excluded.is_some());
        let (col_idx, margin) = excluded.unwrap();
        assert_eq!(col_idx, 0);
        assert!(margin.lo.is_positive());

        // Check an actually unbiased vector to {I_6, F_6/sqrt(6)}:
        // Under Z_6 index j -> (j mod 2, j mod 3), (1, i) (x) (1, w, w) has phases [0, 7/12, 1/3, 1/4, 1/3, 7/12]
        let v_unbiased = flat_vector_from_5_cycles(&[
            ScaleR::from_ratio_i128(7, 12).unwrap(),
            ScaleR::from_ratio_i128(1, 3).unwrap(),
            ScaleR::from_ratio_i128(1, 4).unwrap(),
            ScaleR::from_ratio_i128(1, 3).unwrap(),
            ScaleR::from_ratio_i128(7, 12).unwrap(),
        ]);
        for j in 0..6 {
            let ov = normalized_overlap_sq(&f6.col(j), &v_unbiased);
            assert!(
                ov.contains_rational(&rat_i64(1, 6)),
                "col {j} should have normalized overlap 1/6"
            );
        }
        assert!(f6.exclude_unbiased_vector(&v_unbiased).is_none());
    }

    #[test]
    fn defects_have_tight_strictly_positive_lower_bounds_on_non_hadamard() {
        let mut broken = ComplexMatrix6::fourier_f6();
        broken.entries[0][0] = ScaleZ::new(ScaleR::from_int(2), ScaleR::ZERO);

        let unit_def = broken.unit_modulus_defect();
        assert!(unit_def.strictly_positive());
        assert!(unit_def.contains_rational(&rat_i64(3, 1)));

        let (diag_dev, off_sq) = broken.orthogonality_defect();
        assert!(diag_dev.strictly_positive());
        assert!(diag_dev.contains_rational(&rat_i64(3, 1)));
        assert!(off_sq.strictly_positive());
        assert!(off_sq.contains_rational(&rat_i64(1, 1)));
    }
}
