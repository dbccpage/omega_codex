//! Finite cyclic duality, exact character orthogonality, dyadic character
//! stabilization and dyadic dual threads (DER-174, DER-175, DER-176, DER-177).
//!
//! Characters are never evaluated in floating point. DER-174 and DER-177 work on
//! residues. DER-175 and DER-176 compute sums in exact scalar rings: the
//! integers, the Gaussian integers, the group ring Z[C2] (negative control) and
//! the dyadic cyclotomic field `Q[x]/(x^(2^(n-1)) + 1)`, in which `x` is a
//! primitive `2^n`-th root of one.
//!
//! Open obligations, not implemented: the cyclotomic rings below are one ring
//! per level. A single scalar ring carrying a compatible primitive `2^n`-th root
//! for every `n` is OWE-49; identifying the stabilized value `[k = 0]` with a
//! Haar integral on the circle U(1) is OWE-48; selecting the integer threads of
//! the dyadic dual (and any topology on it) is OWE-47.

use super::dyadic::{mul_mod_pow2, pow2, DyadicLevel};
use crate::ExactRat;

// ---------------------------------------------------------------------------
// DER-174  FiniteToContinuum.FiniteCyclicDuality
// Lean: `pair`, `pair_lt`, `pair_symm`, `pair_add_left`, `pair_add_right`,
//       `pair_mod_left`, `pair_mod_right`, `pair_one`, `pair_period`,
//       `nondegenerate`, `Character`, `Character.map_zero`, `Character.eq_pair`,
//       `ofIndex`, `character_is_index`, `index_injective`, `index_additive`,
//       `points_separated`, `pair2`, `pair2_axis1`, `pair2_axis2`,
//       `nondegenerate2`, `points_separated2`, `Character2`, `split_axes`,
//       `period_forces_multiple`, `character2_is_pairing`, `Character.period`,
//       `pair2_symm`, `ofIndex2`, `pair2_mod`, `character2_is_bounded_pairing`,
//       `index2_injective`.
// Provenance: new (written from the Lean module; the legacy Python stages it
// cites are not ported).
// A character of Z/N is a table of `N` residues below `N` (the turns `j/N`); the
// circle is not constructed. Lean characters live on `Nat`; a table is read at
// `x mod N`, which is what `Character.period` licenses.
// ---------------------------------------------------------------------------

fn positive(n: u128) -> Result<(), &'static str> {
    if n == 0 {
        Err("zero modulus refused")
    } else {
        Ok(())
    }
}

/// `pair N k x = (k * x) mod N`. Arguments are reduced first; refused when the
/// reduced product overflows `u128`.
pub fn pair(n: u128, k: u128, x: u128) -> Result<u128, &'static str> {
    positive(n)?;
    Ok((k % n).checked_mul(x % n).ok_or("pairing overflow refused")? % n)
}

/// `ofIndex N k`: the table `x -> pair N k x` for `x < N`.
pub fn of_index(n: u128, k: u128) -> Result<Vec<u128>, &'static str> {
    (0..n).map(|x| pair(n, k, x)).collect()
}

/// The fields of `Character N` on a table: values below `N` and
/// `phi (x + y) = (phi x + phi y) mod N`, with `x + y` read mod `N`.
pub fn is_character(n: u128, table: &[u128]) -> Result<bool, &'static str> {
    positive(n)?;
    if table.len() as u128 != n {
        return Err("character table length differs from the modulus");
    }
    let len = table.len();
    for x in 0..len {
        if table[x] >= n {
            return Ok(false);
        }
        for y in 0..len {
            let sum = table[x].checked_add(table[y]).ok_or("pairing overflow refused")? % n;
            if table[(x + y) % len] != sum {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `character_is_index`: the index `phi 1` of a character, after checking that
/// the table is a character and equals `ofIndex N (phi 1)` (`Character.eq_pair`).
pub fn character_index(n: u128, table: &[u128]) -> Result<u128, &'static str> {
    if !is_character(n, table)? {
        return Err("table is not an additive character");
    }
    let index = if n == 1 { 0 } else { table[1] };
    if of_index(n, index)? != table {
        return Err("character differs from its index pairing");
    }
    Ok(index)
}

/// `nondegenerate`, hypothesis: `pair N k x = 0` for every `x < N`.
pub fn pairs_trivially(n: u128, k: u128) -> Result<bool, &'static str> {
    Ok(of_index(n, k)?.iter().all(|&v| v == 0))
}

/// `points_separated`: an index `k < N` with `pair N k x != pair N k y`, if any.
pub fn separating_index(n: u128, x: u128, y: u128) -> Result<Option<u128>, &'static str> {
    for k in 0..n {
        if pair(n, k, x)? != pair(n, k, y)? {
            return Ok(Some(k));
        }
    }
    Ok(None)
}

/// `pair2 N1 N2 k1 k2 x1 x2 = (k1*x1*N2 + k2*x2*N1) mod (N1*N2)`: the turn
/// `k1*x1/N1 + k2*x2/N2` as a residue mod `N1*N2`.
pub fn pair2(n1: u128, n2: u128, k: (u128, u128), x: (u128, u128)) -> Result<u128, &'static str> {
    positive(n1)?;
    positive(n2)?;
    let modulus = n1.checked_mul(n2).ok_or("pairing overflow refused")?;
    let a = pair(n1, k.0, x.0)?.checked_mul(n2).ok_or("pairing overflow refused")?;
    let b = pair(n2, k.1, x.1)?.checked_mul(n1).ok_or("pairing overflow refused")?;
    Ok(a.checked_add(b).ok_or("pairing overflow refused")? % modulus)
}

/// `ofIndex2`: the table `[x1][x2] -> pair2` for `x1 < N1`, `x2 < N2`.
pub fn of_index2(n1: u128, n2: u128, k: (u128, u128)) -> Result<Vec<Vec<u128>>, &'static str> {
    (0..n1)
        .map(|x1| (0..n2).map(|x2| pair2(n1, n2, k, (x1, x2))).collect())
        .collect()
}

/// The fields of `Character2 N1 N2` on a table read at `(x1 mod N1, x2 mod N2)`:
/// values below `N1*N2` and additivity mod `N1*N2`. Reading mod the periods is
/// the content of `kill1` and `kill2`.
pub fn is_character2(n1: u128, n2: u128, table: &[Vec<u128>]) -> Result<bool, &'static str> {
    positive(n1)?;
    positive(n2)?;
    let modulus = n1.checked_mul(n2).ok_or("pairing overflow refused")?;
    if table.len() as u128 != n1 || table.iter().any(|row| row.len() as u128 != n2) {
        return Err("character table shape differs from the periods");
    }
    let (l1, l2) = (table.len(), table[0].len());
    for x1 in 0..l1 {
        for x2 in 0..l2 {
            if table[x1][x2] >= modulus {
                return Ok(false);
            }
            for y1 in 0..l1 {
                for y2 in 0..l2 {
                    let sum = table[x1][x2].checked_add(table[y1][y2]).ok_or("pairing overflow refused")? % modulus;
                    if table[(x1 + y1) % l1][(x2 + y2) % l2] != sum {
                        return Ok(false);
                    }
                }
            }
        }
    }
    Ok(true)
}

/// `character2_is_bounded_pairing`: the index pair `(k1, k2)` below the periods
/// with `phi = ofIndex2 N1 N2 k1 k2`, found from the two axis values
/// (`pair2_axis1`, `pair2_axis2`, `period_forces_multiple`) and rechecked.
pub fn character2_index(n1: u128, n2: u128, table: &[Vec<u128>]) -> Result<(u128, u128), &'static str> {
    if !is_character2(n1, n2, table)? {
        return Err("table is not an additive character");
    }
    let axis1 = if n1 == 1 { 0 } else { table[1][0] };
    let axis2 = if n2 == 1 { 0 } else { table[0][1] };
    if axis1 % n2 != 0 || axis2 % n1 != 0 {
        return Err("axis value is not a multiple of the other period");
    }
    let k = (axis1 / n2, axis2 / n1);
    if of_index2(n1, n2, k)? != table {
        return Err("character differs from its index pairing");
    }
    Ok(k)
}

// ---------------------------------------------------------------------------
// DER-175  FiniteToContinuum.CharacterOrthogonality
// Lean: `Scalars`, `NoZeroDivisors`, `sumTo`, `shift_sum`, `periodic_shift`,
//       `mul_sum`, `Character`, `translate`, `nontrivial_sum_zero`, `trivial_sum`,
//       `normalized_trivial`, `normalized_nontrivial`, `intScalars`,
//       `int_no_zero_divisors`, `signChar`, `sign_character_sum_zero`, `gmul`,
//       `gpow`, `gsum`, `gaussian_z4_sums`, `grmul`, `groupRing`, `regularChar`,
//       `group_ring_cancellation_fails`.
// Provenance: new (written from the Lean module). The exact cyclotomic sums of
// the legacy `DyadicLevel::normalized_inner_product`
// (theory_of_finite_quantum_mechanics@e45ed2e133920aa3790af8c5e072ee9829898490
// :code/rust/src/number_theory/dyadic_presentation.rs) are recomputed here in
// `Cyclotomic` rather than ported: the legacy `CyclotomicNumber` type is not
// available in this crate.
// As in Lean, the pairwise form `sum chi_k conj(chi_m) = N [k = m]` is not stated.
// ---------------------------------------------------------------------------

/// Exact commutative scalars (Lean `Scalars`): the ring laws are the
/// implementor's obligation; operations refuse on overflow. `zero_like` and
/// `one_like` give the constants of the ring an element belongs to.
pub trait ExactScalars: Clone + PartialEq + std::fmt::Debug {
    fn zero_like(&self) -> Self;
    fn one_like(&self) -> Self;
    fn s_add(&self, other: &Self) -> Result<Self, &'static str>;
    fn s_mul(&self, other: &Self) -> Result<Self, &'static str>;
    fn s_neg(&self) -> Result<Self, &'static str>;

    fn is_zero(&self) -> bool {
        *self == self.zero_like()
    }

    fn is_one(&self) -> bool {
        *self == self.one_like()
    }
}

const OVERFLOW: &str = "scalar arithmetic overflow refused";

fn c_add(a: i128, b: i128) -> Result<i128, &'static str> {
    a.checked_add(b).ok_or(OVERFLOW)
}

fn c_mul(a: i128, b: i128) -> Result<i128, &'static str> {
    a.checked_mul(b).ok_or(OVERFLOW)
}

fn c_neg(a: i128) -> Result<i128, &'static str> {
    a.checked_neg().ok_or(OVERFLOW)
}

/// `intScalars`: the integers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntScalar(pub i128);

impl ExactScalars for IntScalar {
    fn zero_like(&self) -> Self {
        IntScalar(0)
    }
    fn one_like(&self) -> Self {
        IntScalar(1)
    }
    fn s_add(&self, other: &Self) -> Result<Self, &'static str> {
        Ok(IntScalar(c_add(self.0, other.0)?))
    }
    fn s_mul(&self, other: &Self) -> Result<Self, &'static str> {
        Ok(IntScalar(c_mul(self.0, other.0)?))
    }
    fn s_neg(&self) -> Result<Self, &'static str> {
        Ok(IntScalar(c_neg(self.0)?))
    }
}

/// Gaussian integers `a + b i` (`gmul`), with `i = Gaussian(0, 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gaussian(pub i128, pub i128);

impl ExactScalars for Gaussian {
    fn zero_like(&self) -> Self {
        Gaussian(0, 0)
    }
    fn one_like(&self) -> Self {
        Gaussian(1, 0)
    }
    fn s_add(&self, other: &Self) -> Result<Self, &'static str> {
        Ok(Gaussian(c_add(self.0, other.0)?, c_add(self.1, other.1)?))
    }
    fn s_mul(&self, other: &Self) -> Result<Self, &'static str> {
        Ok(Gaussian(
            c_add(c_mul(self.0, other.0)?, c_neg(c_mul(self.1, other.1)?)?)?,
            c_add(c_mul(self.0, other.1)?, c_mul(self.1, other.0)?)?,
        ))
    }
    fn s_neg(&self) -> Result<Self, &'static str> {
        Ok(Gaussian(c_neg(self.0)?, c_neg(self.1)?))
    }
}

/// The group ring Z[C2]: `a + b g` with `g * g = 1` (`grmul`, `groupRing`). It
/// satisfies every `Scalars` law and has zero divisors: `(1 - g)(1 + g) = 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroupRingC2(pub i128, pub i128);

impl ExactScalars for GroupRingC2 {
    fn zero_like(&self) -> Self {
        GroupRingC2(0, 0)
    }
    fn one_like(&self) -> Self {
        GroupRingC2(1, 0)
    }
    fn s_add(&self, other: &Self) -> Result<Self, &'static str> {
        Ok(GroupRingC2(c_add(self.0, other.0)?, c_add(self.1, other.1)?))
    }
    fn s_mul(&self, other: &Self) -> Result<Self, &'static str> {
        Ok(GroupRingC2(
            c_add(c_mul(self.0, other.0)?, c_mul(self.1, other.1)?)?,
            c_add(c_mul(self.0, other.1)?, c_mul(self.1, other.0)?)?,
        ))
    }
    fn s_neg(&self) -> Result<Self, &'static str> {
        Ok(GroupRingC2(c_neg(self.0)?, c_neg(self.1)?))
    }
}

/// Largest cyclotomic level supported (degree `2^(MAX_CYCLOTOMIC_LEVEL - 1)`).
pub const MAX_CYCLOTOMIC_LEVEL: u32 = 10;

/// An element of the dyadic cyclotomic field of level `n`: `Q` for `n = 0, 1`
/// and `Q[x]/(x^(2^(n-1)) + 1)` for `n >= 1`, with rational coefficients in the
/// basis `1, x, ..., x^(d-1)`. It is a field, so it has no zero divisors, and
/// `root(n)` is a primitive `2^n`-th root of one. One field per level: see OWE-49.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cyclotomic {
    level: u32,
    coeffs: Vec<ExactRat>,
}

impl Cyclotomic {
    fn degree(level: u32) -> Result<usize, &'static str> {
        if level > MAX_CYCLOTOMIC_LEVEL {
            return Err("cyclotomic level exceeds the declared limit");
        }
        Ok(if level == 0 { 1 } else { 1usize << (level - 1) })
    }

    pub fn level(&self) -> u32 {
        self.level
    }

    pub fn coeffs(&self) -> &[ExactRat] {
        &self.coeffs
    }

    /// The rational number `q` in the level-`n` field.
    pub fn rational(level: u32, q: ExactRat) -> Result<Self, &'static str> {
        let mut coeffs = vec![ExactRat::zero(); Self::degree(level)?];
        coeffs[0] = q;
        Ok(Self { level, coeffs })
    }

    /// `zeta^m` for the declared primitive `2^n`-th root `zeta`: `1` at level 0,
    /// `(-1)^m` at level 1, and the monomial `x^m` reduced by `x^d = -1` above.
    pub fn root_power(level: u32, m: u128) -> Result<Self, &'static str> {
        let d = Self::degree(level)?;
        let mut coeffs = vec![ExactRat::zero(); d];
        if level == 0 {
            coeffs[0] = ExactRat::one();
        } else {
            let e = (m % (2 * d as u128)) as usize;
            if e < d {
                coeffs[e] = ExactRat::one();
            } else {
                coeffs[e - d] = ExactRat::from_int(-1);
            }
        }
        Ok(Self { level, coeffs })
    }

    /// The declared primitive `2^n`-th root of one.
    pub fn root(level: u32) -> Result<Self, &'static str> {
        Self::root_power(level, 1)
    }

    fn same_level(&self, other: &Self) -> Result<(), &'static str> {
        if self.level == other.level {
            Ok(())
        } else {
            Err("cyclotomic levels differ: no common ring is declared")
        }
    }
}

impl ExactScalars for Cyclotomic {
    fn zero_like(&self) -> Self {
        Self { level: self.level, coeffs: vec![ExactRat::zero(); self.coeffs.len()] }
    }
    fn one_like(&self) -> Self {
        let mut one = self.zero_like();
        one.coeffs[0] = ExactRat::one();
        one
    }
    fn s_add(&self, other: &Self) -> Result<Self, &'static str> {
        self.same_level(other)?;
        let coeffs = self
            .coeffs
            .iter()
            .zip(&other.coeffs)
            .map(|(a, b)| a.checked_add(*b))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self { level: self.level, coeffs })
    }
    fn s_mul(&self, other: &Self) -> Result<Self, &'static str> {
        self.same_level(other)?;
        let d = self.coeffs.len();
        let mut coeffs = vec![ExactRat::zero(); d];
        for (i, a) in self.coeffs.iter().enumerate() {
            if *a == ExactRat::zero() {
                continue;
            }
            for (j, b) in other.coeffs.iter().enumerate() {
                if *b == ExactRat::zero() {
                    continue;
                }
                let term = a.checked_mul(*b)?;
                if i + j < d {
                    coeffs[i + j] = coeffs[i + j].checked_add(term)?;
                } else if self.level == 0 {
                    return Err("cyclotomic degree invariant broken");
                } else {
                    coeffs[i + j - d] = coeffs[i + j - d].checked_sub(term)?;
                }
            }
        }
        Ok(Self { level: self.level, coeffs })
    }
    fn s_neg(&self) -> Result<Self, &'static str> {
        let coeffs = self
            .coeffs
            .iter()
            .map(|a| ExactRat::zero().checked_sub(*a))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self { level: self.level, coeffs })
    }
}

/// `sumTo`: `values[0] + ... + values[len-1]`, starting from `zero`.
pub fn sum_values<R: ExactScalars>(zero: &R, values: &[R]) -> Result<R, &'static str> {
    let mut acc = zero.clone();
    for v in values {
        acc = acc.s_add(v)?;
    }
    Ok(acc)
}

/// `sumTo (fun _ => one) N`: `N` copies of one.
pub fn ones_sum<R: ExactScalars>(one: &R, n: usize) -> Result<R, &'static str> {
    let mut acc = one.zero_like();
    for _ in 0..n {
        acc = acc.s_add(one)?;
    }
    Ok(acc)
}

/// `pow z n` by repeated multiplication.
pub fn pow<R: ExactScalars>(z: &R, n: u64) -> Result<R, &'static str> {
    let mut acc = z.one_like();
    for _ in 0..n {
        acc = acc.s_mul(z)?;
    }
    Ok(acc)
}

/// The fields of the scalar-valued `Character N` on a table of `N` values read
/// at `x mod N`: `chi 0 = 1` and `chi (x + y) = chi x * chi y` (reading mod `N`
/// is the field `period`).
pub fn is_scalar_character<R: ExactScalars>(values: &[R]) -> Result<bool, &'static str> {
    let n = values.len();
    if n == 0 {
        return Err("zero modulus refused");
    }
    if !values[0].is_one() {
        return Ok(false);
    }
    for x in 0..n {
        for y in 0..n {
            if values[(x + y) % n] != values[x].s_mul(&values[y])? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `translate`: the sum of `chi (x + y)` over `x < N`.
pub fn translated_sum<R: ExactScalars>(values: &[R], y: usize) -> Result<R, &'static str> {
    let n = values.len();
    if n == 0 {
        return Err("zero modulus refused");
    }
    let shifted: Vec<R> = (0..n).map(|x| values[(x + y) % n].clone()).collect();
    sum_values(&values[0].zero_like(), &shifted)
}

/// What `nontrivial_sum_zero` computes on the way: a point `y` with
/// `chi y != 1`, the character sum, and the product `(chi y - 1) * sum`, which
/// is zero in every commutative ring. Without zero divisors the sum is then
/// zero; in Z[C2] it is not (`group_ring_cancellation_fails`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CancellationWitness<R> {
    pub y: usize,
    pub sum: R,
    pub product: R,
}

/// `nontrivial_sum_zero`, computed: refused for a non-character and for the
/// trivial character.
pub fn nontrivial_sum<R: ExactScalars>(values: &[R]) -> Result<CancellationWitness<R>, &'static str> {
    if !is_scalar_character(values)? {
        return Err("table is not a multiplicative character");
    }
    let y = values
        .iter()
        .position(|v| !v.is_one())
        .ok_or("trivial character: no point with value different from one")?;
    let sum = sum_values(&values[0].zero_like(), values)?;
    let factor = values[y].s_add(&values[y].one_like().s_neg()?)?;
    let product = factor.s_mul(&sum)?;
    Ok(CancellationWitness { y, sum, product })
}

/// `normalized_trivial` / `normalized_nontrivial`: `inv * sum`, after checking
/// the hypothesis `inv * (N ones) = 1`.
pub fn normalized_sum<R: ExactScalars>(inv: &R, values: &[R]) -> Result<R, &'static str> {
    if values.is_empty() {
        return Err("zero modulus refused");
    }
    if !inv.s_mul(&ones_sum(&inv.one_like(), values.len())?)?.is_one() {
        return Err("declared inverse of N ones is not an inverse");
    }
    inv.s_mul(&sum_values(&inv.zero_like(), values)?)
}

/// `signChar`: `(-1)^x` on Z/2 over the integers.
pub fn sign_character() -> Vec<IntScalar> {
    vec![IntScalar(1), IntScalar(-1)]
}

/// The characters `x -> i^(k*x)` of Z/4 over the Gaussian integers
/// (`gaussian_z4_sums`).
pub fn gaussian_z4_character(k: u64) -> Result<Vec<Gaussian>, &'static str> {
    (0..4u64).map(|x| pow(&Gaussian(0, 1), k * x)).collect()
}

/// `regularChar`: `x -> g^x` on Z/2 over Z[C2].
pub fn regular_character() -> Vec<GroupRingC2> {
    vec![GroupRingC2(1, 0), GroupRingC2(0, 1)]
}

// ---------------------------------------------------------------------------
// DER-176  FiniteToContinuum.DyadicCharacterStabilization
// Lean: `pow`, `pow_add`, `one_pow`, `pow_mul`, `PrimitiveRoot`, `pow_mod`,
//       `charOf`, `expo`, `expo_lt`, `expo_zero_iff`, `freqChar`,
//       `freq_trivial_iff`, `freq_sum_nonmultiple`, `freq_sum_multiple`,
//       `alias_free`, `normalized_alias_free`, `DyadicRoots`, `level_bound`,
//       `dyadic_stabilization`, `dyadic_normalized_stabilization`,
//       `dyadic_stabilization_from_abs`, `sum_add`, `sum_zero`, `polyAt`,
//       `constCoeff`, `poly_sum`, `dyadic_polynomial_stabilization`,
//       `dyadic_polynomial_normalized`, `neg_one_primitive`,
//       `no_integer_fourth_root`, `fourth_root_of_dyadic`, `no_integer_dyadic_root`,
//       `int_level_one_sums`.
// Provenance: new (written from the Lean module). Lean takes the primitive roots
// as a hypothesis (`DyadicRoots`) and has no instance beyond the integers at
// level 1; the `Cyclotomic` fields above supply one instance per level, each in
// its own ring. That does not discharge OWE-49 (one ring for all levels, with
// `zeta(n+1)^2 = zeta(n)`), and the stabilized value is not identified with a
// Haar integral (OWE-48).
// ---------------------------------------------------------------------------

/// `PrimitiveRoot N zeta`: `0 < N`, `zeta^N = 1`, and `zeta^j != 1` for `0 < j < N`.
pub fn is_primitive_root<R: ExactScalars>(zeta: &R, n: u64) -> Result<bool, &'static str> {
    if n == 0 {
        return Ok(false);
    }
    let mut power = zeta.clone();
    for _ in 1..n {
        if power.is_one() {
            return Ok(false);
        }
        power = power.s_mul(zeta)?;
    }
    Ok(power.is_one())
}

/// `expo N k = k mod N` as a natural number below `N`.
pub fn expo(n: u64, k: i128) -> Result<u64, &'static str> {
    if n == 0 {
        return Err("zero modulus refused");
    }
    Ok(k.rem_euclid(n as i128) as u64)
}

/// `freqChar`: the table `x -> zeta^(expo N k * x)` for `x < N`, computed as
/// successive powers of `zeta^(expo N k)` (`pow_mul`). Refused unless `zeta` is
/// a primitive `N`-th root of one.
pub fn freq_character<R: ExactScalars>(zeta: &R, n: u64, k: i128) -> Result<Vec<R>, &'static str> {
    if !is_primitive_root(zeta, n)? {
        return Err("declared root is not a primitive N-th root of one");
    }
    let step = pow(zeta, expo(n, k)?)?;
    let mut values = Vec::new();
    let mut current = zeta.one_like();
    for _ in 0..n {
        values.push(current.clone());
        current = current.s_mul(&step)?;
    }
    Ok(values)
}

/// The character sum of frequency `k` over Z/N.
pub fn freq_sum<R: ExactScalars>(zeta: &R, n: u64, k: i128) -> Result<R, &'static str> {
    sum_values(&zeta.zero_like(), &freq_character(zeta, n, k)?)
}

/// The right-hand side of `alias_free`: `N` ones for `k = 0`, zero otherwise.
/// It is the value of `freq_sum` when `|k| < N`; for larger `|k|` it is not
/// (aliasing), and this function does not check that hypothesis.
pub fn alias_free_value<R: ExactScalars>(one: &R, n: u64, k: i128) -> Result<R, &'static str> {
    if k == 0 {
        ones_sum(one, usize::try_from(n).map_err(|_| OVERFLOW)?)
    } else {
        Ok(one.zero_like())
    }
}

/// `polyAt`: the table of a Laurent polynomial given as (frequency, coefficient)
/// terms, evaluated at the points of Z/N.
pub fn poly_at<R: ExactScalars>(zeta: &R, n: u64, terms: &[(i128, R)]) -> Result<Vec<R>, &'static str> {
    if !is_primitive_root(zeta, n)? {
        return Err("declared root is not a primitive N-th root of one");
    }
    let mut values = vec![zeta.zero_like(); usize::try_from(n).map_err(|_| OVERFLOW)?];
    for (k, coeff) in terms {
        let chi = freq_character(zeta, n, *k)?;
        for (slot, v) in values.iter_mut().zip(&chi) {
            *slot = slot.s_add(&coeff.s_mul(v)?)?;
        }
    }
    Ok(values)
}

/// `constCoeff`: the sum of the coefficients of frequency zero.
pub fn const_coeff<R: ExactScalars>(zero: &R, terms: &[(i128, R)]) -> Result<R, &'static str> {
    let mut acc = zero.clone();
    for (k, coeff) in terms {
        if *k == 0 {
            acc = acc.s_add(coeff)?;
        }
    }
    Ok(acc)
}

/// Level-`n` instance of `dyadic_normalized_stabilization` in the cyclotomic
/// field of that level: `(1 / 2^n) * sum over Z/2^n of zeta_n^(k x)`, computed
/// by ring arithmetic. The hypothesis `|k| < 2^n` is not checked here; the
/// theorem gives `[k = 0]` only under it.
pub fn dyadic_normalized_sum(level: u32, k: i128) -> Result<Cyclotomic, &'static str> {
    let zeta = Cyclotomic::root(level)?;
    let n = 1u64 << level;
    let inv = Cyclotomic::rational(level, ExactRat::new(1, n as i128)?)?;
    normalized_sum(&inv, &freq_character(&zeta, n, k)?)
}

/// `level_bound`, converse reading used by tests: the first level `n` with
/// `|k| < 2^n`.
pub fn first_alias_free_level(k: i128) -> Result<u32, &'static str> {
    let magnitude = k.checked_abs().ok_or(OVERFLOW)?;
    (0..=MAX_CYCLOTOMIC_LEVEL)
        .find(|&n| magnitude < (1i128 << n))
        .ok_or("frequency exceeds the supported levels")
}

// ---------------------------------------------------------------------------
// DER-177  FiniteToContinuum.DyadicDualThreads
// Lean: `restriction_is_reduction`, `order_eq_pow`, `Thread`, `fiber`, `third`,
//       `two_pow_succ`, `third_spec`, `thirdThread`, `eq_zero_of_all_pow_dvd`,
//       `third_not_integer`, `integer_thread_compat`, `integer_thread_bounds`,
//       `intThread`, `third_thread_not_integer`, `prefix_agrees_with_natural`,
//       `third_prefix_is_natural`.
// Provenance: new (written from the Lean module); finite prefixes reuse
// `dyadic::FiniteDualPrefix`, which is ported (see that module).
// A Lean `Thread` is infinite; here only finite prefixes are built. That every
// prefix agrees with a natural number while the inverse-of-three thread is the
// thread of no integer is the reason reading the dual as Z is a further choice:
// OWE-47, not implemented. The thread is `+1/3` stage by stage; no 2-adic
// integer is constructed.
// ---------------------------------------------------------------------------

/// Largest level supported for threads.
pub const MAX_THREAD_LEVEL: u32 = 120;

/// `restriction_is_reduction`:
/// `(k * (2m)) mod 2^(n+1) = 2 * (((k mod 2^n) * m) mod 2^n)`.
pub fn restriction_is_reduction_holds(n: u32, k: u128, m: u128) -> Result<bool, &'static str> {
    let level = DyadicLevel::new(n)?;
    let doubled = m.checked_mul(2).ok_or("point doubling overflow refused")?;
    let lhs = mul_mod_pow2(k, doubled, n + 1)?;
    Ok(lhs == 2 * level.pairing(k % level.order(), m)?)
}

/// `third n`: the recursive inverse-of-three thread, `third 0 = 0` and
/// `third (n+1) = third n` when `3 * third n = 1 mod 2^(n+1)`, else `third n + 2^n`.
pub fn third(n: u32) -> Result<u128, &'static str> {
    if n > MAX_THREAD_LEVEL {
        return Err("thread level exceeds the native word");
    }
    let mut t = 0u128;
    for j in 0..n {
        let modulus = pow2(j + 1)?;
        if (3 * t) % modulus != 1 % modulus {
            t += pow2(j)?;
        }
    }
    Ok(t)
}

/// `third_spec` for a candidate value: `t < 2^n` and `3 t = 1 mod 2^n`.
pub fn is_inverse_of_three(t: u128, n: u32) -> Result<bool, &'static str> {
    if n > MAX_THREAD_LEVEL {
        return Err("thread level exceeds the native word");
    }
    let modulus = pow2(n)?;
    if t >= modulus {
        return Ok(false);
    }
    Ok((3 * t) % modulus == 1 % modulus)
}

/// `intThread m` at level `n`: `m mod 2^n` as a natural number below `2^n`.
pub fn int_thread(m: i128, n: u32) -> Result<u128, &'static str> {
    if n > MAX_THREAD_LEVEL {
        return Err("thread level exceeds the native word");
    }
    Ok(m.rem_euclid(1i128 << n) as u128)
}

/// The first `len` entries (levels `0..len`) of a thread given level by level.
pub fn thread_prefix(len: u32, t: impl Fn(u32) -> Result<u128, &'static str>) -> Result<Vec<u128>, &'static str> {
    (0..len).map(t).collect()
}

/// `third_thread_not_integer` with its witness: the first level at which the
/// thread of the integer `m` differs from the inverse-of-three thread, searched
/// up to `MAX_THREAD_LEVEL`. The Lean theorem says a level always exists.
pub fn first_level_off_third(m: i128) -> Result<Option<u32>, &'static str> {
    for n in 0..=MAX_THREAD_LEVEL {
        if int_thread(m, n)? != third(n)? {
            return Ok(Some(n));
        }
    }
    Ok(None)
}

/// `prefix_agrees_with_natural`: the entries of a coherent prefix are the
/// reductions of its last entry, read as a natural number.
pub fn prefix_agrees_with_natural(prefix: &[u128]) -> Result<bool, &'static str> {
    let checked = super::dyadic::FiniteDualPrefix::new(prefix)?;
    let indices = checked.indices();
    let top = indices[indices.len() - 1];
    for (j, &entry) in indices.iter().enumerate() {
        let level = u32::try_from(j).map_err(|_| "thread level exceeds the native word")?;
        if top % pow2(level)? != entry {
            return Ok(false);
        }
    }
    Ok(true)
}
