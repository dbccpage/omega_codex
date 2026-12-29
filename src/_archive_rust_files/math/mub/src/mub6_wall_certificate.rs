// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Adapted from the June wall certificate verifier. Cyclotomic calculations use
// the shared Omega field, and the integer arrays below are the artifact encoding.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{self, BufReader};
use std::path::Path;

use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::finite_field::is_prime;
use engine_number_theory::quadratic::Quadratic;
use engine_number_theory::rational::rq;
use flate2::read::GzDecoder;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;

use super::d6_exact_curvature_cochain::{
    canonical_triple_exact, is_mutually_unbiased_triple_exact,
};
use super::mub6_cyclotomic_enclosure::{real_imag_decompose, sqrt_enclosure};
use super::mub6_field::sqrt6;

const LIFT: usize = 441;
const COMPLEMENT: usize = 370;
const KERNEL: usize = LIFT - COMPLEMENT;
const SCALE: i64 = 4;
pub const Q_FILE: &str = "global-wall-certificate-Q-exact.json";
pub const WITNESS_FILE: &str = "global-wall-certificate-psd-witness.json";

type Key = (Vec<usize>, Vec<usize>);
type Form = HashMap<Key, Cyc24>;
type Radicals = [BigInt; 4];
type KernelEntry = [BigInt; 8];

struct Gram {
    denominator: BigInt,
    entries: Vec<(usize, usize, Radicals)>,
}

struct Congruence {
    complement: Vec<Vec<BigInt>>,
    kernel: Vec<Vec<KernelEntry>>,
    denominators: Vec<BigInt>,
}

fn integer(raw: &RawValue) -> Result<BigInt, String> {
    raw.get()
        .parse()
        .map_err(|error| format!("invalid certificate integer: {error}"))
}

fn load_gram(evidence: &Path) -> Result<Gram, String> {
    #[derive(Deserialize)]
    struct Document {
        field: String,
        basis: [String; 4],
        n: usize,
        denominator: String,
        entries: Vec<[Box<RawValue>; 6]>,
    }
    let path = evidence.join(Q_FILE);
    let document: Document = match File::open(&path) {
        Ok(file) => serde_json::from_reader(BufReader::new(file)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            let compressed = path.with_extension("json.gz");
            let file = File::open(&compressed)
                .map_err(|error| format!("{}: {error}", compressed.display()))?;
            serde_json::from_reader(BufReader::new(GzDecoder::new(file)))
        }
        Err(error) => return Err(format!("{}: {error}", path.display())),
    }
    .map_err(|error| format!("invalid Q document: {error}"))?;
    if document.field != "Q(sqrt2,sqrt3)"
        || document.basis != ["1", "sqrt2", "sqrt3", "sqrt6"]
        || document.n != LIFT
    {
        return Err("unexpected Q field, basis or dimension".into());
    }
    let denominator: BigInt = document
        .denominator
        .parse()
        .map_err(|error| format!("invalid Q denominator: {error}"))?;
    if !denominator.is_positive() {
        return Err("Q denominator must be positive".into());
    }
    let mut seen = HashSet::new();
    let mut entries = Vec::with_capacity(document.entries.len());
    for [i, j, a, b, c, d] in document.entries {
        let i: usize = i.get().parse().map_err(|_| "invalid Q row")?;
        let j: usize = j.get().parse().map_err(|_| "invalid Q column")?;
        let components = [integer(&a)?, integer(&b)?, integer(&c)?, integer(&d)?];
        if i > j || j >= LIFT || !seen.insert((i, j)) || components.iter().all(Zero::is_zero) {
            return Err(format!("invalid, duplicate or zero Q entry ({i}, {j})"));
        }
        entries.push((i, j, components));
    }
    Ok(Gram {
        denominator,
        entries,
    })
}

fn load_congruence(path: &Path) -> Result<Congruence, String> {
    #[derive(Deserialize)]
    struct Complement {
        entries: Vec<Vec<Box<RawValue>>>,
    }
    #[derive(Deserialize)]
    struct Kernel {
        columns: Vec<Vec<[Box<RawValue>; 8]>>,
        dens: Vec<Box<RawValue>>,
        basis: [String; 8],
    }
    #[derive(Deserialize)]
    struct Document {
        #[serde(rename = "W")]
        w: Complement,
        kernel: Kernel,
    }
    let file = File::open(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let doc: Document = serde_json::from_reader(BufReader::new(file))
        .map_err(|error| format!("invalid PSD witness document: {error}"))?;
    if doc.kernel.basis
        != [
            "1", "sqrt2", "sqrt3", "sqrt6", "sqrt5", "sqrt10", "sqrt15", "sqrt30",
        ]
        || doc.w.entries.len() != LIFT
        || doc.w.entries.iter().any(|row| row.len() != COMPLEMENT)
        || doc.kernel.columns.len() != LIFT
        || doc.kernel.columns.iter().any(|row| row.len() != KERNEL)
        || doc.kernel.dens.len() != KERNEL
    {
        return Err("unexpected PSD witness basis or dimensions".into());
    }
    let parse_row = |entries: Vec<Box<RawValue>>| -> Result<Vec<BigInt>, String> {
        entries.iter().map(|entry| integer(entry)).collect()
    };
    let complement = doc
        .w
        .entries
        .into_iter()
        .map(parse_row)
        .collect::<Result<_, _>>()?;
    let denominators = parse_row(doc.kernel.dens)?;
    if denominators.iter().any(|value| !value.is_positive()) {
        return Err("kernel denominators must be positive".into());
    }
    let kernel = doc
        .kernel
        .columns
        .into_iter()
        .map(|row| {
            row.into_iter()
                .map(|entry| {
                    let [a, b, c, d, e, f, g, h] = entry;
                    Ok([
                        integer(&a)?,
                        integer(&b)?,
                        integer(&c)?,
                        integer(&d)?,
                        integer(&e)?,
                        integer(&f)?,
                        integer(&g)?,
                        integer(&h)?,
                    ])
                })
                .collect::<Result<Vec<_>, String>>()
        })
        .collect::<Result<_, _>>()?;
    Ok(Congruence {
        complement,
        kernel,
        denominators,
    })
}

fn append_product(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut product = a.to_vec();
    product.extend_from_slice(b);
    product.sort_unstable();
    product
}

fn add_term(form: &mut Form, key: Key, coefficient: &Cyc24) {
    let entry = form.entry(key).or_insert_with(Cyc24::zero);
    *entry = entry.add(coefficient);
}

fn form_product(a: &Form, b: &Form) -> Form {
    let mut product = Form::new();
    for ((x, y), c) in a {
        for ((u, v), d) in b {
            add_term(
                &mut product,
                (append_product(x, u), append_product(y, v)),
                &c.mul(d),
            );
        }
    }
    product
}

fn target_form() -> Result<Form, String> {
    let triple = canonical_triple_exact();
    if !is_mutually_unbiased_triple_exact(&triple) {
        return Err("canonical measurement triple failed its MUB identities".into());
    }
    let norm: Form = (0..6).map(|i| ((vec![i], vec![i]), Cyc24::one())).collect();
    let norm4 = form_product(&norm, &norm);
    let mut target = Form::new();
    for column in &triple {
        let mut residual: Form = norm
            .iter()
            .map(|(key, _)| (key.clone(), Cyc24::rat(rq(-1, 6))))
            .collect();
        for (i, x) in column.iter().enumerate() {
            for (j, y) in column.iter().enumerate() {
                let coefficient = x.conj().mul(y);
                if !coefficient.is_zero() {
                    add_term(&mut residual, (vec![i], vec![j]), &coefficient);
                }
            }
        }
        for (key, coefficient) in form_product(&residual, &residual) {
            add_term(&mut target, key, &coefficient);
        }
    }
    let minus_gap = sqrt6().mul_rat(&rq(1, 40)).sub(&Cyc24::rat(rq(1, 10)));
    for (key, coefficient) in &norm4 {
        add_term(&mut target, key.clone(), &coefficient.mul(&minus_gap));
    }
    Ok(form_product(&target, &norm4))
}

// Serialized radical basis uses bit 0 for sqrt(2) and bit 1 for sqrt(3).
// The sqrt(5) half of the kernel is carried separately in the artifact.
fn index_product(a: usize, b: usize) -> (usize, i64) {
    let common = a & b;
    (a ^ b, [1, 2, 3, 6][common])
}

struct LiftTerm {
    holomorphic: [usize; 2],
    conjugate: [usize; 2],
    sqrt2_power: i32,
    i_power: u32,
}

fn lift_terms() -> Vec<Vec<LiftTerm>> {
    let pairs: Vec<_> = (0..6).flat_map(|i| (i..6).map(move |j| [i, j])).collect();
    let term = |p: usize, q: usize, i_power| LiftTerm {
        holomorphic: pairs[p],
        conjugate: pairs[q],
        sqrt2_power: i32::from(pairs[p][0] != pairs[p][1]) + i32::from(pairs[q][0] != pairs[q][1])
            - i32::from(p != q),
        i_power,
    };
    let upper: Vec<_> = (0..21)
        .flat_map(|p| ((p + 1)..21).map(move |q| (p, q)))
        .collect();
    let mut lift: Vec<_> = (0..21).map(|p| vec![term(p, p, 0)]).collect();
    lift.extend(
        upper
            .iter()
            .map(|&(p, q)| vec![term(p, q, 0), term(q, p, 0)]),
    );
    lift.extend(
        upper
            .iter()
            .map(|&(p, q)| vec![term(p, q, 3), term(q, p, 1)]),
    );
    lift
}

fn verify_identity(gram: &Gram) -> Result<usize, String> {
    let lift = lift_terms();
    let mut coefficients: HashMap<Key, KernelEntry> = HashMap::new();
    for (i, j, components) in &gram.entries {
        for a in &lift[*i] {
            for b in &lift[*j] {
                let key = (
                    append_product(&a.holomorphic, &b.holomorphic),
                    append_product(&a.conjugate, &b.conjugate),
                );
                let coeff = coefficients
                    .entry(key)
                    .or_insert_with(|| std::array::from_fn(|_| BigInt::zero()));
                let power = a.sqrt2_power + b.sqrt2_power;
                let parity = power.rem_euclid(2);
                let phase = (a.i_power + b.i_power) % 4;
                let weight = (SCALE / 2)
                    * (1 << (1 + power.div_euclid(2)))
                    * if i == j { 1 } else { 2 }
                    * if phase < 2 { 1 } else { -1 };
                for (k, value) in components.iter().enumerate() {
                    let (slot, factor) = index_product(k, parity as usize);
                    coeff[slot + 4 * (phase as usize % 2)] += value * (weight * factor);
                }
            }
        }
    }
    let target = target_form()?;
    let keys: HashSet<_> = coefficients.keys().chain(target.keys()).collect();
    let denominator = &gram.denominator * SCALE;
    let zero: KernelEntry = std::array::from_fn(|_| BigInt::zero());
    for key in &keys {
        let lift_coeff = coefficients.get(*key).unwrap_or(&zero);
        let (re, im) = target
            .get(*key)
            .map(real_imag_decompose)
            .unwrap_or_else(|| real_imag_decompose(&Cyc24::zero()));
        for (name, (actual, expected)) in lift_coeff.iter().zip(re.iter().chain(&im)).enumerate() {
            if actual * expected.denom() != expected.numer() * &denominator {
                return Err(format!(
                    "wall polynomial mismatch at {key:?}, component {name}"
                ));
            }
        }
    }
    Ok(keys.len())
}

struct Packing {
    shift: usize,
    base: BigInt,
    half: BigInt,
}

impl Packing {
    fn for_certificate(gram: &Gram, witness: &Congruence) -> Result<Self, String> {
        let q_bits = gram
            .entries
            .iter()
            .flat_map(|(_, _, row)| row)
            .map(BigInt::bits)
            .max()
            .unwrap_or(0);
        let witness_bits = witness
            .complement
            .iter()
            .flatten()
            .chain(witness.kernel.iter().flatten().flatten())
            .map(BigInt::bits)
            .max()
            .unwrap_or(0);
        // Each unpacked channel sums at most LIFT^2 triple products.
        let shift = usize::try_from(q_bits + 2 * witness_bits + 26)
            .map_err(|_| "certificate packing width does not fit usize")?;
        let base = BigInt::one() << shift;
        let half = &base >> 1;
        Ok(Self { shift, base, half })
    }

    fn encode(&self, digits: &Radicals) -> BigInt {
        digits
            .iter()
            .rev()
            .fold(BigInt::zero(), |acc, digit| (acc << self.shift) + digit)
    }

    fn decode(&self, packed: BigInt) -> Result<Radicals, String> {
        let mut rest = packed;
        let mut digits = std::array::from_fn(|_| BigInt::zero());
        for slot in digits.iter_mut().take(3) {
            let mut digit = rest.mod_floor(&self.base);
            if digit >= self.half {
                digit -= &self.base;
            }
            rest = (&rest - &digit) >> self.shift;
            *slot = digit;
        }
        if rest.abs() >= self.half {
            return Err("certificate packing overflow".into());
        }
        digits[3] = rest;
        Ok(digits)
    }
}

fn dot(a: &[BigInt], b: &[BigInt]) -> BigInt {
    a.iter()
        .zip(b)
        .filter(|(x, y)| !x.is_zero() && !y.is_zero())
        .map(|(x, y)| x * y)
        .sum()
}

fn verify_kernel(
    rows: &[Vec<BigInt>],
    witness: &Congruence,
    packing: &Packing,
) -> Result<(), String> {
    for col in 0..KERNEL {
        let mut sums: Vec<KernelEntry> = (0..LIFT)
            .map(|_| std::array::from_fn(|_| BigInt::zero()))
            .collect();
        for component in 0..8 {
            let column: Vec<_> = witness
                .kernel
                .iter()
                .map(|row| row[col][component].clone())
                .collect();
            if column.iter().all(Zero::is_zero) {
                continue;
            }
            for (row, sum) in rows.iter().zip(&mut sums) {
                let packed = dot(row, &column);
                if packed.is_zero() {
                    continue;
                }
                let digits = packing.decode(packed)?;
                for (k, digit) in digits.iter().enumerate() {
                    if !digit.is_zero() {
                        let (slot, factor) = index_product(k, component % 4);
                        sum[slot + 4 * (component / 4)] += digit * factor;
                    }
                }
            }
        }
        if let Some(row) = sums
            .iter()
            .position(|sum| sum.iter().any(|value| !value.is_zero()))
        {
            return Err(format!(
                "QK differs from zero at kernel column {col}, row {row}"
            ));
        }
    }
    Ok(())
}

fn multiply_components(a: &Radicals, b: &Radicals) -> Radicals {
    let mut product = std::array::from_fn(|_| BigInt::zero());
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            let (index, factor) = index_product(i, j);
            product[index] += x * y * factor;
        }
    }
    product
}

// Resolve cancellation in (a+b sqrt(2)) + sqrt(3)(c+d sqrt(2))
// by comparing squares only when the two real summands oppose each other.
fn exact_sign(value: &Radicals) -> Ordering {
    let part = |i: usize| {
        Quadratic::<2>::new(
            BigRational::from_integer(value[i].clone()),
            BigRational::from_integer(value[i + 1].clone()),
        )
    };
    let (x, y) = (part(0), part(2));
    match (x.sign(), y.sign()) {
        (Ordering::Equal, sign) | (sign, Ordering::Equal) => sign,
        (a, b) if a == b => a,
        (a, b) => match x.mul(&x).sub(&y.mul(&y).scale(&rq(3, 1))).sign() {
            Ordering::Greater => a,
            Ordering::Less => b,
            Ordering::Equal => Ordering::Equal,
        },
    }
}

struct RadicalEnclosures {
    scale: BigInt,
    lower: [BigInt; 3],
    width: [BigInt; 3],
}

impl RadicalEnclosures {
    fn new() -> Self {
        let scale = BigInt::one() << 64usize;
        let interval = [2, 3, 6].map(|n| sqrt_enclosure(n, 64));
        let scaled = |x: &BigRational| (x * &scale).to_integer();
        let lower = interval.each_ref().map(|range| scaled(range.lo()));
        let width = std::array::from_fn(|i| scaled(interval[i].hi()) - &lower[i]);
        Self {
            scale,
            lower,
            width,
        }
    }

    fn sign(&self, value: &Radicals) -> Ordering {
        let mut estimate = &value[0] * &self.scale;
        let mut error = BigInt::zero();
        for (i, digit) in value[1..].iter().enumerate() {
            estimate += digit * &self.lower[i];
            error += digit.abs() * &self.width[i];
        }
        if estimate > error {
            Ordering::Greater
        } else if estimate < -error {
            Ordering::Less
        } else if value.iter().all(Zero::is_zero) {
            Ordering::Equal
        } else {
            exact_sign(value)
        }
    }
}

fn verify_complement(
    rows: &[Vec<BigInt>],
    witness: &Congruence,
    packing: &Packing,
) -> Result<(usize, bool), String> {
    let cols: Vec<Vec<_>> = (0..COMPLEMENT)
        .map(|col| {
            witness
                .complement
                .iter()
                .map(|row| row[col].clone())
                .collect()
        })
        .collect();
    let sign = RadicalEnclosures::new();
    let mut off_diagonal: Vec<Radicals> = (0..COMPLEMENT)
        .map(|_| std::array::from_fn(|_| BigInt::zero()))
        .collect();
    let mut diagonal = Vec::with_capacity(COMPLEMENT);
    // Q is symmetric by construction, so only one triangle of W^T Q W is needed.
    for (j, column) in cols.iter().enumerate() {
        let product: Vec<_> = rows.iter().map(|row| dot(row, column)).collect();
        diagonal.push(packing.decode(dot(column, &product))?);
        for (i, other) in cols[..j].iter().enumerate() {
            let digits = packing.decode(dot(other, &product))?;
            let multiplier = match sign.sign(&digits) {
                Ordering::Greater => 1,
                Ordering::Less => -1,
                Ordering::Equal => continue,
            };
            for (k, digit) in digits.iter().enumerate() {
                let scaled = digit * multiplier;
                off_diagonal[i][k] += &scaled;
                off_diagonal[j][k] += scaled;
            }
        }
    }
    let mut worst: Option<(Radicals, Radicals, usize)> = None;
    for (row, (diag, radius)) in diagonal.iter().zip(off_diagonal).enumerate() {
        let margin = std::array::from_fn(|k| &diag[k] - &radius[k]);
        if sign.sign(diag) != Ordering::Greater || sign.sign(&margin) != Ordering::Greater {
            return Err(format!(
                "complement fails strict positive diagonal dominance at row {row}"
            ));
        }
        let new_worst = match &worst {
            Some((previous_margin, previous_diag, _)) => {
                let a = multiply_components(&margin, previous_diag);
                let b = multiply_components(previous_margin, diag);
                sign.sign(&std::array::from_fn(|i| &a[i] - &b[i])) == Ordering::Less
            }
            None => true,
        };
        if new_worst {
            worst = Some((margin, diag.clone(), row));
        }
    }
    let (margin, diag, row) = worst.ok_or("empty certificate complement")?;
    let bracket_side = |numerator| {
        sign.sign(&std::array::from_fn(|i| {
            &margin[i] * 10_000_000 - &diag[i] * numerator
        }))
    };
    let between =
        bracket_side(9_999_985) == Ordering::Greater && bracket_side(9_999_987) == Ordering::Less;
    Ok((row, between))
}

fn residue(n: &BigInt, modulus: u64) -> u64 {
    n.mod_floor(&BigInt::from(modulus))
        .to_u64()
        .expect("remainder fits modulus")
}

fn modular_power(base: u64, exponent: u64, prime: u64) -> u64 {
    BigInt::from(base)
        .modpow(&BigInt::from(exponent), &BigInt::from(prime))
        .to_u64()
        .expect("remainder fits prime")
}

fn full_rank_mod_prime(mut rows: Vec<Vec<u64>>, prime: u64) -> bool {
    for col in 0..rows.len() {
        let Some(pivot) = (col..rows.len()).find(|&row| rows[row][col] != 0) else {
            return false;
        };
        rows.swap(col, pivot);
        let (leading, trailing) = rows.split_at_mut(col + 1);
        let pivot = &leading[col];
        let inverse = modular_power(pivot[col], prime - 2, prime);
        for row in trailing {
            let factor = row[col] * inverse % prime;
            if factor != 0 {
                for (x, y) in row[col..].iter_mut().zip(&pivot[col..]) {
                    *x = (*x + prime - (factor * y % prime)) % prime;
                }
            }
        }
    }
    true
}

fn spans_mod_prime(witness: &Congruence, prime: u64) -> bool {
    let roots = [2, 3, 5].map(|n| modular_power(n, (prime + 1) / 4, prime));
    if roots.iter().zip([2, 3, 5]).any(|(r, n)| r * r % prime != n) {
        return false;
    }
    let basis: [u64; 8] = std::array::from_fn(|i| {
        roots
            .iter()
            .enumerate()
            .filter(|(k, _)| i & (1 << k) != 0)
            .fold(1, |acc, (_, root)| acc * root % prime)
    });
    let inverses: Vec<_> = witness
        .denominators
        .iter()
        .map(|d| residue(d, prime))
        .collect();
    if inverses.contains(&0) {
        return false;
    }
    let inverses: Vec<_> = inverses
        .into_iter()
        .map(|d| modular_power(d, prime - 2, prime))
        .collect();
    let rows = witness
        .complement
        .iter()
        .zip(&witness.kernel)
        .map(|(w, k)| {
            let mut row: Vec<_> = w.iter().map(|entry| residue(entry, prime)).collect();
            row.extend(k.iter().zip(&inverses).map(|(entry, inverse)| {
                let value: u64 = entry
                    .iter()
                    .zip(basis)
                    .map(|(a, b)| residue(a, prime) * b)
                    .sum();
                (value % prime) * inverse % prime
            }));
            row
        })
        .collect();
    full_rank_mod_prime(rows, prime)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WallCertificateReplay {
    pub q_entries: usize,
    pub identity_monomials: usize,
    pub kernel_columns: usize,
    pub positive_complement_rows: usize,
    pub determinant_prime: u64,
    pub weakest_margin_row: usize,
    pub published_margin_bracket_reproduced: bool,
}

/// Verify the published upper bound over all unit vectors for the fixed T0
/// triple. The receipt records checked polynomial, kernel and positivity data.
pub fn replay_pinned_wall_certificate(evidence: &Path) -> Result<WallCertificateReplay, String> {
    let gram = load_gram(evidence)?;
    let witness = load_congruence(&evidence.join(WITNESS_FILE))?;
    let identity_monomials = verify_identity(&gram)?;
    let packing = Packing::for_certificate(&gram, &witness)?;
    let mut rows = vec![vec![BigInt::zero(); LIFT]; LIFT];
    for (i, j, components) in &gram.entries {
        let entry = packing.encode(components);
        rows[*i][*j] = entry.clone();
        rows[*j][*i] = entry;
    }
    verify_kernel(&rows, &witness, &packing)?;
    let (weakest_margin_row, published_margin_bracket_reproduced) =
        verify_complement(&rows, &witness, &packing)?;
    let limit = 1u64 << 26;
    let start = limit - (limit % 120) - 1;
    let determinant_prime = (1..=start)
        .rev()
        .step_by(120)
        .filter(|&candidate| is_prime(candidate as usize))
        .take(8)
        .find(|&prime| spans_mod_prime(&witness, prime))
        .ok_or("no tested split prime certifies an invertible [W|K]")?;
    Ok(WallCertificateReplay {
        q_entries: gram.entries.len(),
        identity_monomials,
        kernel_columns: KERNEL,
        positive_complement_rows: COMPLEMENT,
        determinant_prime,
        weakest_margin_row,
        published_margin_bracket_reproduced,
    })
}
