//! Exact isolated equality locus at $T_0$: 72-ray symmetry orbit and split-prime
//! Macaulay rank engine (Feature F07).
//!
//! 100% zero-float implementation:
//! - Characteristic-zero recovery of the exact rank-1 projector `rho_* = |v_*><v_*|` in
//!   `Q(zeta_24, sqrt(5))` from `isolated_wall`, verifying Hermiticity, trace 1, idempotence,
//!   all 72 distinct projectors under `G_72`, and exact sum `12 I_6`.
//! - Split-prime specialization at `p = 241` (`t = 2, s5 = 103`) and `p = 1201`
//!   (`t = 90, s5 = 155`), matching both archived `sorted_images_sha256` digests inside
//!   hydrated `kits/isolated-equality.zip` bit-for-bit.
//! - Pure integer `u64`/`u128` bidegree-`(2,2)` lift, 3 direct substitution checks, and
//!   Macaulay rank/corank computation for `(3,2)`, `(3,2)|_{x0=0}`, and `(4,2)|_{x0=0}`
//!   under both smallest-root (`verify_equality`) and largest-root (`audit`) embeddings.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::arithmetic::cyclotomic::Cyc24;
use crate::arithmetic::rational::{rq, Rational};
use num_bigint::BigInt;
use serde::Serialize;

use crate::archive_io::{
    gunzip_bytes, mod_floor_bigint_u64, parse_json, sha256_hex, ZipBytesArchive,
};
use crate::isolated_wall::{
    isolated_wall_coefficient_gram, isolated_wall_eigenvectors, parse_q_artifact_bytes,
    pow_mod_u64, F4Int, L1, Q_EXACT_GZ_SHA256, Q_EXACT_JSON_SHA256,
};
use crate::published_ratios::{BASELINE_V1_ZIP_SHA256, V13_ZIP_SHA256};

pub const ISOLATED_KIT_SHA256: &str =
    "5376c8dbcbe4a5b63d32628d8a97bd47b37b4b604eda179173fe81cb329e71f4";
pub const SPLIT_PRIMES: [u64; 2] = [241, 1201];
pub const EXPECTED_SORTED_IMAGES_SHA256_241: &str =
    "25f9fb069418ae3df7033b98d4b81ac43732d134fc0b67e955a57e7a56a383e8";
pub const EXPECTED_SORTED_IMAGES_SHA256_1201: &str =
    "9f4618922f996aed2f2b67c26cfe6f0d329b8ae7e74620618204656bfbfd4b5e";

pub const EXPECTED_ORBIT_SIZE: usize = 72;
pub const EXPECTED_EQ_RANK_22: usize = 370;
pub const EXPECTED_RANK_32: usize = 1104;
pub const EXPECTED_COLS_32: usize = 1176;
pub const EXPECTED_RANK_32_X0: usize = 734;
pub const EXPECTED_COLS_32_X0: usize = 735;
pub const EXPECTED_RANK_42_X0: usize = 1470;
pub const EXPECTED_COLS_42_X0: usize = 1470;

const EXPECTED_KIT_MEMBERS: [(&str, &str); 7] = [
    (
        "ISOLATED-EQUALITY.md",
        "3c4f688acc61a93d389d38fe1ef4dc98183ed9909bd87a65bf642935f1612465",
    ),
    (
        "orbit_lower.py",
        "3fe221f2c293c44e78f18a5d93740c575248904fb2632d61c6eb17ed9388d7d9",
    ),
    (
        "verify_equality.py",
        "a7308a69703ec84d79625d8ea134e77b08c6ef8e7db2d9e1e575f7cc2c294db7",
    ),
    (
        "audit.py",
        "7021b5a0b7478cae2276f07faea7f765ed45a7e4324de3c3b2d16e335bf5d1bb",
    ),
    (
        "replay.py",
        "567bcb037cc39a13655067ec25ef5e895521e824f7905c6bbb9be1a62b441583",
    ),
    (
        "receipt.json",
        "401031094c8892b874082663f8817f2239d258bd1aaa21a9016c994d7ed518b1",
    ),
    (
        "audit-receipt.json",
        "edcef4ce955ed4b954f471484bc2e672159832e9767ace0fe3c6a1fb80a4324d",
    ),
];

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OrbitCheckOptions {
    /// Restrict parity sign `s` to `{+1}` only (36 images instead of 72; negative control).
    pub omit_parity_flip: bool,
    /// Perturb one diagonal entry of `rho_*` before orbit generation (negative control).
    pub perturb_projector_entry: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PrimeOrbitCertificate {
    pub authority_effect: &'static str,
    pub prime: u64,
    pub zeta24_residue: u64,
    pub sqrt5_residue: u64,
    pub omega_residue: u64,
    pub trace_is_one: bool,
    pub idempotent: bool,
    pub distinct_projectors: usize,
    pub uniform_sum_12_identity: bool,
    pub sorted_images_sha256: String,
    pub matches_archived_digest: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct IsolatedOrbitReport {
    pub authority_effect: &'static str,
    pub char_zero_projector_valid: bool,
    pub char_zero_distinct_projectors: usize,
    pub char_zero_uniform_sum_12_identity: bool,
    pub prime_replays: Vec<PrimeOrbitCertificate>,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MacaulayDegreeCheck {
    pub degree_x: usize,
    pub degree_y: usize,
    pub x0_zero: bool,
    pub rows: usize,
    pub columns: usize,
    pub rank: usize,
    pub corank: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PrimeRankCertificate {
    pub authority_effect: &'static str,
    pub prime: u64,
    pub largest_roots: bool,
    pub s2: u64,
    pub s3: u64,
    pub imag_unit: u64,
    pub direct_substitutions_passed: usize,
    pub bidegree_22_rank: usize,
    pub checks: Vec<MacaulayDegreeCheck>,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum IsolatedLocusError {
    MissingArchive {
        path: String,
        expected_sha256: &'static str,
    },
    DigestMismatch {
        item: String,
        expected: String,
        actual: String,
    },
    ArchiveFormat(String),
    BadPrime(u64),
    DenominatorNotInvertible {
        prime: u64,
    },
    DirectSubstitutionMismatch {
        prime: u64,
        sample_k: u64,
    },
    RankMismatch {
        prime: u64,
        degree_x: usize,
        x0_zero: bool,
        expected: usize,
        actual: usize,
    },
}

// ---------------------------------------------------------------------------
// Finite-field helpers
// ---------------------------------------------------------------------------

fn is_prime_small(p: u64) -> bool {
    if p < 2 {
        return false;
    }
    let mut d = 2u64;
    while d <= p / d {
        if p % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

fn mod_inv_u64(a: u64, p: u64) -> Result<u64, String> {
    let x = a % p;
    if x == 0 {
        return Err(format!("0 is not invertible modulo {p}"));
    }
    Ok(pow_mod_u64(x, p - 2, p))
}

fn rat_mod_p(r: &Rational, p: u64) -> Result<u64, String> {
    let den = mod_floor_bigint_u64(r.denom(), p);
    if den == 0 {
        return Err(format!("denominator vanishes modulo {p}"));
    }
    let num = mod_floor_bigint_u64(r.numer(), p);
    Ok(((num as u128 * mod_inv_u64(den, p)? as u128) % p as u128) as u64)
}

fn cyc24_mod_p(c: &Cyc24, t: u64, p: u64) -> Result<u64, String> {
    let mut acc = 0u128;
    let mut tk = 1u128;
    let pm = p as u128;
    for coeff in &c.a {
        let q = rat_mod_p(coeff, p)? as u128;
        acc = (acc + q * tk) % pm;
        tk = (tk * t as u128) % pm;
    }
    Ok(acc as u64)
}

fn l1_mod_p(val: &L1, t: u64, s5: u64, p: u64) -> Result<u64, String> {
    let vp = cyc24_mod_p(&val.p, t, p)? as u128;
    let vq = cyc24_mod_p(&val.q, t, p)? as u128;
    Ok(((vp + s5 as u128 * vq) % p as u128) as u64)
}

fn find_split_orbit_roots(p: u64) -> Result<(u64, u64, u64), String> {
    if p <= 5 || !is_prime_small(p) || (p - 1) % 120 != 0 {
        return Err(format!("{p} is not a split prime for Q(zeta_24, sqrt(5))"));
    }
    let t = (0..p)
        .find(|&x| {
            let x4 = pow_mod_u64(x, 4, p);
            let x8 = pow_mod_u64(x, 8, p);
            (x8 + p - x4 + 1) % p == 0
        })
        .ok_or_else(|| format!("no Phi_24 root modulo {p}"))?;
    let s5 = (0..p)
        .find(|&x| ((x as u128 * x as u128) % p as u128) as u64 == 5)
        .ok_or_else(|| format!("no sqrt(5) root modulo {p}"))?;
    let om = pow_mod_u64(t, 8, p);
    if om == 1 || pow_mod_u64(om, 3, p) != 1 {
        return Err(format!("t^8 = {om} is not a primitive cube root mod {p}"));
    }
    Ok((t, s5, om))
}

// ---------------------------------------------------------------------------
// Exact 72-ray orbit lower bound (char 0 + split primes 241, 1201)
// ---------------------------------------------------------------------------

/// Build exact characteristic-zero rank-1 projector `rho_* = |v_*><v_*|` in `Q(zeta_24, sqrt(5))`.
/// Uses `Lambda[l][k]` (matching `orbit_lower.py:25-27`!).
fn build_exact_projector_rho(perturb: bool) -> [[L1; 6]; 6] {
    let w = isolated_wall_eigenvectors();
    let lambda = isolated_wall_coefficient_gram();
    let mut rho: [[L1; 6]; 6] = std::array::from_fn(|_| std::array::from_fn(|_| L1::zero()));
    for i in 0..6 {
        for j in 0..6 {
            let mut acc = L1::zero();
            for k in 0..3 {
                for l in 0..3 {
                    let factor = w[k][i].mul(&w[l][j].conj());
                    acc = acc.add(&lambda[l][k].mul_cyc(&factor));
                }
            }
            rho[i][j] = acc;
        }
    }
    if perturb {
        rho[0][0] = rho[0][0].add(&L1::base(Cyc24::rat(rq(1, 7))));
    }
    rho
}

fn check_char_zero_orbit(
    rho: &[[L1; 6]; 6],
    omit_parity_flip: bool,
) -> (bool, usize, bool) {
    let mut hermitian = true;
    for i in 0..6 {
        for j in 0..6 {
            if rho[i][j] != rho[j][i].conj() {
                hermitian = false;
            }
        }
    }
    let mut trace = L1::zero();
    for i in 0..6 {
        trace = trace.add(&rho[i][i]);
    }
    let trace_one = trace == L1::one();

    let mut idempotent = true;
    for i in 0..6 {
        for j in 0..6 {
            let mut acc = L1::zero();
            for m in 0..6 {
                acc = acc.add(&rho[i][m].mul(&rho[m][j]));
            }
            if acc != rho[i][j] {
                idempotent = false;
            }
        }
    }
    let projector_valid = hermitian && trace_one && idempotent;

    let signs: &[i32] = if omit_parity_flip { &[1] } else { &[-1, 1] };
    let mut distinct: Vec<[[L1; 6]; 6]> = Vec::with_capacity(72);
    let mut total_sum: [[L1; 6]; 6] = std::array::from_fn(|_| std::array::from_fn(|_| L1::zero()));

    for a in 0..2i32 {
        for b in 0..2i32 {
            for c in 0..3i32 {
                for d in 0..3i32 {
                    for &sign in signs {
                        let mut perm = [0usize; 6];
                        let mut phase: [Cyc24; 6] = std::array::from_fn(|_| Cyc24::one());
                        let mut phase_inv: [Cyc24; 6] = std::array::from_fn(|_| Cyc24::one());
                        for i in 0..2i32 {
                            for j in 0..3i32 {
                                let u = (3 * i + j) as usize;
                                perm[u] = (3 * ((i + a) % 2) + (sign * j + c).rem_euclid(3)) as usize;
                                let neg_sign = if (b * i) % 2 == 1 { -1 } else { 1 };
                                let ph = Cyc24::zeta3_pow(d * j).mul(&Cyc24::from_int(neg_sign));
                                let ph_inv = ph.conj(); // unitary phase: inverse == conj
                                phase[u] = ph;
                                phase_inv[u] = ph_inv;
                            }
                        }
                        let mut img: [[L1; 6]; 6] =
                            std::array::from_fn(|_| std::array::from_fn(|_| L1::zero()));
                        for u in 0..6 {
                            for v in 0..6 {
                                let factor = phase[u].mul(&phase_inv[v]);
                                img[perm[u]][perm[v]] = rho[u][v].mul_cyc(&factor);
                            }
                        }
                        if !distinct.iter().any(|existing| existing == &img) {
                            for r in 0..6 {
                                for col in 0..6 {
                                    total_sum[r][col] = total_sum[r][col].add(&img[r][col]);
                                }
                            }
                            distinct.push(img);
                        }
                    }
                }
            }
        }
    }

    let twelve = L1::base(Cyc24::from_int(12));
    let mut sum_is_12_id = true;
    for r in 0..6 {
        for c in 0..6 {
            let expected = if r == c { twelve.clone() } else { L1::zero() };
            if total_sum[r][c] != expected {
                sum_is_12_id = false;
            }
        }
    }

    (projector_valid, distinct.len(), sum_is_12_id)
}

fn certify_orbit_mod_p(
    rho_char0: &[[L1; 6]; 6],
    prime: u64,
    omit_parity_flip: bool,
) -> Result<PrimeOrbitCertificate, String> {
    let (t, s5, om) = find_split_orbit_roots(prime)?;
    let pm = prime as u128;

    let mut rho = [[0u64; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            rho[i][j] = l1_mod_p(&rho_char0[i][j], t, s5, prime)?;
        }
    }

    let trace = (0..6).map(|i| rho[i][i] as u128).sum::<u128>() % pm;
    let trace_is_one = trace == 1;

    let mut idempotent = true;
    for i in 0..6 {
        for j in 0..6 {
            let mut acc = 0u128;
            for m in 0..6 {
                acc = (acc + rho[i][m] as u128 * rho[m][j] as u128) % pm;
            }
            if acc as u64 != rho[i][j] {
                idempotent = false;
            }
        }
    }

    let signs: &[i32] = if omit_parity_flip { &[1] } else { &[-1, 1] };
    let mut keys: BTreeSet<[u64; 36]> = BTreeSet::new();
    for a in 0..2i32 {
        for b in 0..2i32 {
            for c in 0..3i32 {
                for d in 0..3i32 {
                    for &sign in signs {
                        let mut perm = [0usize; 6];
                        let mut h = [0u64; 6];
                        let mut h_inv = [0u64; 6];
                        for i in 0..2i32 {
                            for j in 0..3i32 {
                                let u = (3 * i + j) as usize;
                                perm[u] = (3 * ((i + a) % 2) + (sign * j + c).rem_euclid(3)) as usize;
                                let neg_f = if (b * i) % 2 == 1 { prime - 1 } else { 1 };
                                let om_pow = pow_mod_u64(om, (d * j) as u64, prime);
                                let hu = ((neg_f as u128 * om_pow as u128) % pm) as u64;
                                h[u] = hu;
                                h_inv[u] = mod_inv_u64(hu, prime)?;
                            }
                        }
                        let mut flat = [0u64; 36];
                        for u in 0..6 {
                            for v in 0..6 {
                                let val = (((rho[u][v] as u128 * h[u] as u128) % pm)
                                    * h_inv[v] as u128)
                                    % pm;
                                flat[perm[u] * 6 + perm[v]] = val as u64;
                            }
                        }
                        keys.insert(flat);
                    }
                }
            }
        }
    }

    let mut mean_sum = [0u64; 36];
    for key in &keys {
        for idx in 0..36 {
            mean_sum[idx] = ((mean_sum[idx] as u128 + key[idx] as u128) % pm) as u64;
        }
    }
    let mut uniform_sum_12_identity = true;
    for r in 0..6 {
        for c in 0..6 {
            let expected = if r == c { 12 % prime } else { 0 };
            if mean_sum[r * 6 + c] != expected {
                uniform_sum_12_identity = false;
            }
        }
    }

    // Format compact JSON `[[a0,a1,...],[...]]` matching Python `json.dumps(sorted(keys), separators=(',',':'))`.
    let mut compact = String::with_capacity(keys.len() * 140);
    compact.push('[');
    for (row_idx, key) in keys.iter().enumerate() {
        if row_idx > 0 {
            compact.push(',');
        }
        compact.push('[');
        for (col_idx, &val) in key.iter().enumerate() {
            if col_idx > 0 {
                compact.push(',');
            }
            compact.push_str(&val.to_string());
        }
        compact.push(']');
    }
    compact.push(']');
    let sorted_images_sha256 = sha256_hex(compact.as_bytes());
    let expected_digest = match prime {
        241 => Some(EXPECTED_SORTED_IMAGES_SHA256_241),
        1201 => Some(EXPECTED_SORTED_IMAGES_SHA256_1201),
        _ => None,
    };
    let matches_archived_digest = expected_digest.map_or(false, |exp| sorted_images_sha256 == exp);

    Ok(PrimeOrbitCertificate {
        authority_effect: "None",
        prime,
        zeta24_residue: t,
        sqrt5_residue: s5,
        omega_residue: om,
        trace_is_one,
        idempotent,
        distinct_projectors: keys.len(),
        uniform_sum_12_identity,
        sorted_images_sha256,
        matches_archived_digest,
    })
}

/// 100% self-contained exact 72-ray lower bound (characteristic zero + split primes `241` & `1201`).
pub fn certify_isolated_orbit_72(options: OrbitCheckOptions) -> Result<IsolatedOrbitReport, String> {
    let rho = build_exact_projector_rho(options.perturb_projector_entry);
    let (char_zero_projector_valid, char_zero_distinct_projectors, char_zero_uniform_sum_12_identity) =
        check_char_zero_orbit(&rho, options.omit_parity_flip);

    let mut prime_replays = Vec::with_capacity(SPLIT_PRIMES.len());
    for &prime in &SPLIT_PRIMES {
        prime_replays.push(certify_orbit_mod_p(&rho, prime, options.omit_parity_flip)?);
    }

    let primes_ok = prime_replays.iter().all(|rep| {
        rep.trace_is_one
            && rep.idempotent
            && rep.distinct_projectors == EXPECTED_ORBIT_SIZE
            && rep.uniform_sum_12_identity
            && rep.matches_archived_digest
    });

    let accepted = char_zero_projector_valid
        && char_zero_distinct_projectors == EXPECTED_ORBIT_SIZE
        && char_zero_uniform_sum_12_identity
        && primes_ok;

    Ok(IsolatedOrbitReport {
        authority_effect: "None",
        char_zero_projector_valid,
        char_zero_distinct_projectors,
        char_zero_uniform_sum_12_identity,
        prime_replays,
        accepted,
    })
}

/// Verify hydrated `kits/isolated-equality.zip` integrity (outer + all 7 member SHA-256s),
/// parse `receipt.json` & `audit-receipt.json`, and cross-check archived `sorted_images_sha256`
/// against live Rust recomputation at `p = 241` and `p = 1201`.
pub fn verify_isolated_kit_archive(
    kit_zip_path: &Path,
) -> Result<IsolatedOrbitReport, IsolatedLocusError> {
    if !kit_zip_path.exists() {
        return Err(IsolatedLocusError::MissingArchive {
            path: kit_zip_path.display().to_string(),
            expected_sha256: ISOLATED_KIT_SHA256,
        });
    }
    let zip_bytes = std::fs::read(kit_zip_path)
        .map_err(|err| IsolatedLocusError::ArchiveFormat(format!("read failed: {err}")))?;
    let actual_zip_sha = sha256_hex(&zip_bytes);
    if actual_zip_sha != ISOLATED_KIT_SHA256 {
        return Err(IsolatedLocusError::DigestMismatch {
            item: kit_zip_path.display().to_string(),
            expected: ISOLATED_KIT_SHA256.to_string(),
            actual: actual_zip_sha,
        });
    }
    let archive =
        ZipBytesArchive::from_bytes(&zip_bytes).map_err(IsolatedLocusError::ArchiveFormat)?;
    if archive.entries().len() != EXPECTED_KIT_MEMBERS.len() {
        return Err(IsolatedLocusError::ArchiveFormat(format!(
            "isolated-equality.zip member count {} != {}",
            archive.entries().len(),
            EXPECTED_KIT_MEMBERS.len()
        )));
    }
    let mut receipt_bytes = Vec::new();
    let mut audit_bytes = Vec::new();
    for &(name, expected_sha) in &EXPECTED_KIT_MEMBERS {
        let data = archive
            .read_member(name)
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        let actual_sha = sha256_hex(&data);
        if actual_sha != expected_sha {
            return Err(IsolatedLocusError::DigestMismatch {
                item: name.to_string(),
                expected: expected_sha.to_string(),
                actual: actual_sha,
            });
        }
        if name == "receipt.json" {
            receipt_bytes = data;
        } else if name == "audit-receipt.json" {
            audit_bytes = data;
        }
    }

    // Parse receipt.json and audit-receipt.json and cross-check live orbit replay.
    let receipt = parse_json(&receipt_bytes).map_err(IsolatedLocusError::ArchiveFormat)?;
    let audit = parse_json(&audit_bytes).map_err(IsolatedLocusError::ArchiveFormat)?;
    if receipt
        .get("status")
        .and_then(|v| v.as_str())
        .map_err(IsolatedLocusError::ArchiveFormat)?
        != "PASS"
        || audit
            .get("status")
            .and_then(|v| v.as_str())
            .map_err(IsolatedLocusError::ArchiveFormat)?
            != "PASS"
    {
        return Err(IsolatedLocusError::ArchiveFormat(
            "archived receipt status != PASS".to_string(),
        ));
    }

    // Verify audit-receipt.json ranks [1104, 734, 1470] on columns [1176, 735, 1470].
    let mac_rows = audit
        .get("mac_rows")
        .and_then(|v| v.as_array())
        .map_err(IsolatedLocusError::ArchiveFormat)?;
    let expected_audit = [
        (3usize, false, 2220usize, EXPECTED_COLS_32, EXPECTED_RANK_32),
        (3, true, 1850, EXPECTED_COLS_32_X0, EXPECTED_RANK_32_X0),
        (4, true, 5550, EXPECTED_COLS_42_X0, EXPECTED_RANK_42_X0),
    ];
    if mac_rows.len() != expected_audit.len() {
        return Err(IsolatedLocusError::ArchiveFormat(
            "audit-receipt.json mac_rows length mismatch".to_string(),
        ));
    }
    for (row_val, &(deg, hyp, exp_rows, exp_cols, exp_rank)) in
        mac_rows.iter().zip(expected_audit.iter())
    {
        let deg_arr = row_val
            .get("degree")
            .and_then(|v| v.as_array())
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        let d0 = deg_arr[0]
            .as_usize()
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        let x0 = row_val
            .get("x0_zero")
            .and_then(|v| v.as_bool())
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        let rows = row_val
            .get("rows")
            .and_then(|v| v.as_usize())
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        let cols = row_val
            .get("columns")
            .and_then(|v| v.as_usize())
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        let rank = row_val
            .get("rank")
            .and_then(|v| v.as_usize())
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        if (d0, x0, rows, cols, rank) != (deg, hyp, exp_rows, exp_cols, exp_rank) {
            return Err(IsolatedLocusError::ArchiveFormat(
                "audit-receipt.json dimensions or rank mismatch".to_string(),
            ));
        }
    }

    let live = certify_isolated_orbit_72(OrbitCheckOptions::default())
        .map_err(IsolatedLocusError::ArchiveFormat)?;
    let archived_replays = receipt
        .get("prime_replays")
        .and_then(|v| v.as_array())
        .map_err(IsolatedLocusError::ArchiveFormat)?;
    if archived_replays.len() != live.prime_replays.len() {
        return Err(IsolatedLocusError::ArchiveFormat(
            "receipt.json prime_replays length mismatch".to_string(),
        ));
    }
    for (arch, live_rep) in archived_replays.iter().zip(live.prime_replays.iter()) {
        let arch_prime = arch
            .get("prime")
            .and_then(|v| v.as_u64())
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        let arch_rank = arch
            .get("equation_rank")
            .and_then(|v| v.as_usize())
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        let arch_sha = arch
            .get("orbit")
            .and_then(|v| v.get("sorted_images_sha256"))
            .and_then(|v| v.as_str())
            .map_err(IsolatedLocusError::ArchiveFormat)?;
        if arch_prime != live_rep.prime || arch_rank != EXPECTED_EQ_RANK_22 {
            return Err(IsolatedLocusError::ArchiveFormat(
                "receipt.json prime or equation_rank mismatch".to_string(),
            ));
        }
        if arch_sha != live_rep.sorted_images_sha256 {
            return Err(IsolatedLocusError::DigestMismatch {
                item: format!("orbit sorted_images_sha256 mod {}", live_rep.prime),
                expected: arch_sha.to_string(),
                actual: live_rep.sorted_images_sha256.clone(),
            });
        }
    }

    Ok(live)
}

// ---------------------------------------------------------------------------
// Modular Lift (441 -> bidegree (2,2)), Direct Substitutions & Macaulay Ranks
// ---------------------------------------------------------------------------

fn generate_multisets(start: usize, vars_end: usize, deg: usize) -> Vec<Vec<usize>> {
    fn rec(
        lo: usize,
        hi: usize,
        rem: usize,
        cur: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) {
        if rem == 0 {
            out.push(cur.clone());
            return;
        }
        for v in lo..hi {
            cur.push(v);
            rec(v, hi, rem - 1, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(deg);
    rec(start, vars_end, deg, &mut cur, &mut out);
    out
}

fn find_quad_root(target: u64, p: u64, largest: bool) -> Option<u64> {
    let t = target % p;
    let pm = p as u128;
    if largest {
        (0..p)
            .rev()
            .find(|&x| ((x as u128 * x as u128) % pm) as u64 == t)
    } else {
        (0..p).find(|&x| ((x as u128 * x as u128) % pm) as u64 == t)
    }
}

/// Incremental exact `F_p` row-echelon basis collector (zero floats).
struct ModularBasis {
    prime: u64,
    ncols: usize,
    pivots: Vec<Option<Vec<u64>>>,
    rank: usize,
}

impl ModularBasis {
    fn new(prime: u64, ncols: usize) -> Self {
        Self {
            prime,
            ncols,
            pivots: vec![None; ncols],
            rank: 0,
        }
    }

    fn insert(&mut self, mut row: Vec<u64>) {
        if self.rank == self.ncols {
            return;
        }
        let pm = self.prime as u128;
        let mut col = 0usize;
        while col < self.ncols {
            let val = row[col];
            if val == 0 {
                col += 1;
                continue;
            }
            if let Some(ref piv) = self.pivots[col] {
                let f = val as u128;
                for c in col..self.ncols {
                    let pv = piv[c] as u128;
                    if pv != 0 {
                        let cur = row[c] as u128;
                        let sub = (f * pv) % pm;
                        row[c] = ((cur + pm - sub) % pm) as u64;
                    }
                }
                col += 1;
            } else {
                let inv = pow_mod_u64(val, self.prime - 2, self.prime) as u128;
                for c in col..self.ncols {
                    if row[c] != 0 {
                        row[c] = ((row[c] as u128 * inv) % pm) as u64;
                    }
                }
                self.pivots[col] = Some(row);
                self.rank += 1;
                return;
            }
        }
    }

    fn basis_rows(&self) -> Vec<Vec<u64>> {
        self.pivots.iter().filter_map(|opt| opt.clone()).collect()
    }
}

/// Core exact modular bidegree-`(2,2)` lift + 3 direct substitution checks + Macaulay rank
/// engine for any symmetric `441x441` `F4Int` matrix `Q` at a splitting prime `p` (`24 | (p - 1)`).
pub fn certify_q_macaulay_ranks_mod_p(
    q_upper: &[(usize, usize, F4Int)],
    q_den: &BigInt,
    prime: u64,
    use_largest_roots: bool,
) -> Result<PrimeRankCertificate, IsolatedLocusError> {
    if prime <= 5 || !is_prime_small(prime) || (prime - 1) % 24 != 0 {
        return Err(IsolatedLocusError::BadPrime(prime));
    }
    if mod_floor_bigint_u64(q_den, prime) == 0 {
        return Err(IsolatedLocusError::DenominatorNotInvertible { prime });
    }
    let pm = prime as u128;
    let s2 = find_quad_root(2, prime, use_largest_roots).ok_or(IsolatedLocusError::BadPrime(prime))?;
    let s3 = find_quad_root(3, prime, use_largest_roots).ok_or(IsolatedLocusError::BadPrime(prime))?;
    let imag_unit =
        find_quad_root(prime - 1, prime, use_largest_roots).ok_or(IsolatedLocusError::BadPrime(prime))?;
    let s6 = ((s2 as u128 * s3 as u128) % pm) as u64;

    // Assemble symmetric Q mod p.
    let mut q_mod = vec![vec![0u64; 441]; 441];
    for (r, c, comps) in q_upper {
        if *r > *c || *c >= 441 {
            return Err(IsolatedLocusError::ArchiveFormat(format!(
                "Q entry ({r}, {c}) out of 441x441 range"
            )));
        }
        let a = mod_floor_bigint_u64(&comps[0], prime) as u128;
        let b = mod_floor_bigint_u64(&comps[1], prime) as u128;
        let cc = mod_floor_bigint_u64(&comps[2], prime) as u128;
        let d = mod_floor_bigint_u64(&comps[3], prime) as u128;
        let val = ((a + b * s2 as u128 + cc * s3 as u128 + d * s6 as u128) % pm) as u64;
        q_mod[*r][*c] = val;
        q_mod[*c][*r] = val;
    }

    // Lift Q -> H (441 x 441) in bidegree (2, 2).
    let pairs = generate_multisets(0, 6, 2); // 21 pairs
    let weights: Vec<u64> = pairs
        .iter()
        .map(|p_pair| if p_pair[0] == p_pair[1] { 1 } else { s2 })
        .collect();
    let inv2 = pow_mod_u64(2, prime - 2, prime) as u128;
    let inv2i = pow_mod_u64(((2 * imag_unit as u128) % pm) as u64, prime - 2, prime) as u128;

    let mut h_mat = vec![vec![0u64; 441]; 441];
    for row in 0..441 {
        let mut n_idx = 0usize;
        for a in 0..21 {
            let wa2 = (weights[a] as u128 * weights[a] as u128) % pm;
            h_mat[row][21 * a + a] = ((wa2 * q_mod[row][a] as u128) % pm) as u64;
            for b in (a + 1)..21 {
                let wab = (weights[a] as u128 * weights[b] as u128) % pm;
                let re_part = ((q_mod[row][21 + n_idx] as u128 * s2 as u128) % pm * inv2) % pm;
                let im_part = ((q_mod[row][231 + n_idx] as u128 * s2 as u128) % pm * inv2i) % pm;
                // Note: 1/(2i) = -i/2, so (re + im) = (re - i * q_im) * s2 / 2!
                h_mat[row][21 * a + b] = (((re_part + im_part) % pm) * wab % pm) as u64;
                h_mat[row][21 * b + a] = (((re_part + pm - im_part) % pm) * wab % pm) as u64;
                n_idx += 1;
            }
        }
    }

    // 3 direct substitution checks: Q * z(x, y) == H * (xx \otimes yy) mod p.
    let mut direct_substitutions_passed = 0usize;
    for sample_k in [2u64, 7, 19] {
        let mut x = [0u64; 6];
        let mut y = [0u64; 6];
        for j in 0..6u64 {
            x[j as usize] = ((j + sample_k) * (j + sample_k) + 2 * j + 1) % prime;
            let k_pow = pow_mod_u64(sample_k, j % 3, prime);
            y[j as usize] = (k_pow + j * j * j + 6) % prime;
        }
        let xx: Vec<u64> = pairs
            .iter()
            .map(|pr| ((x[pr[0]] as u128 * x[pr[1]] as u128) % pm) as u64)
            .collect();
        let yy: Vec<u64> = pairs
            .iter()
            .map(|pr| ((y[pr[0]] as u128 * y[pr[1]] as u128) % pm) as u64)
            .collect();
        let mut h_outer = [[0u64; 21]; 21];
        for a in 0..21 {
            let sx = (xx[a] as u128 * weights[a] as u128) % pm;
            for b in 0..21 {
                let sy = (yy[b] as u128 * weights[b] as u128) % pm;
                h_outer[a][b] = ((sx * sy) % pm) as u64;
            }
        }
        let mut z = vec![0u64; 441];
        for a in 0..21 {
            z[a] = h_outer[a][a];
        }
        let mut n_idx = 0usize;
        for a in 0..21 {
            for b in (a + 1)..21 {
                let sum_ab = (h_outer[a][b] as u128 + h_outer[b][a] as u128) % pm;
                let diff_ab = (h_outer[a][b] as u128 + pm - h_outer[b][a] as u128) % pm;
                z[21 + n_idx] = (((s2 as u128 * sum_ab) % pm) * inv2 % pm) as u64;
                z[231 + n_idx] = (((s2 as u128 * diff_ab) % pm) * inv2i % pm) as u64;
                n_idx += 1;
            }
        }
        let mut xxyy = vec![0u64; 441];
        for a in 0..21 {
            for b in 0..21 {
                xxyy[21 * a + b] = ((xx[a] as u128 * yy[b] as u128) % pm) as u64;
            }
        }
        for row in 0..441 {
            let mut lhs = 0u128;
            let mut rhs = 0u128;
            for c in 0..441 {
                lhs = (lhs + q_mod[row][c] as u128 * z[c] as u128) % pm;
                rhs = (rhs + h_mat[row][c] as u128 * xxyy[c] as u128) % pm;
            }
            if lhs != rhs {
                return Err(IsolatedLocusError::DirectSubstitutionMismatch { prime, sample_k });
            }
        }
        direct_substitutions_passed += 1;
    }

    // Echelon reduce H to independent bidegree-(2,2) equations.
    let mut base_echelon = ModularBasis::new(prime, 441);
    for row in h_mat {
        base_echelon.insert(row);
    }
    let base_rows = base_echelon.basis_rows();
    let bidegree_22_rank = base_rows.len();

    // Macaulay expansions for (3, false), (3, true), (4, true).
    let mut checks = Vec::with_capacity(3);
    for &(degree_x, x0_zero) in &[(3usize, false), (3, true), (4, true)] {
        let start = if x0_zero { 1 } else { 0 };
        let multipliers = generate_multisets(start, 6, degree_x - 2);
        let xs = generate_multisets(start, 6, degree_x);
        let mut x_lookup: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
        for (i, m) in xs.iter().enumerate() {
            x_lookup.insert(m.clone(), i);
        }
        let ok_pairs: Vec<usize> = pairs
            .iter()
            .enumerate()
            .filter_map(|(j, pr)| (!x0_zero || pr[0] != 0).then_some(j))
            .collect();
        let columns = xs.len() * 21;
        let total_rows = multipliers.len() * base_rows.len();
        let mut mac_basis = ModularBasis::new(prime, columns);

        for mult in &multipliers {
            // Precompute column target index for each surviving pair j in ok_pairs.
            let target_cols: Vec<(usize, usize)> = ok_pairs
                .iter()
                .map(|&j| {
                    let mut combined = pairs[j].clone();
                    combined.extend_from_slice(mult);
                    combined.sort_unstable();
                    (j, x_lookup[&combined])
                })
                .collect();
            for base_row in &base_rows {
                let mut expanded = vec![0u64; columns];
                for &(src_j, dst_h) in &target_cols {
                    expanded[21 * dst_h..21 * dst_h + 21]
                        .copy_from_slice(&base_row[21 * src_j..21 * src_j + 21]);
                }
                mac_basis.insert(expanded);
            }
        }
        let rank = mac_basis.rank;
        let corank = columns - rank;
        checks.push(MacaulayDegreeCheck {
            degree_x,
            degree_y: 2,
            x0_zero,
            rows: total_rows,
            columns,
            rank,
            corank,
        });
    }

    let accepted = direct_substitutions_passed == 3
        && bidegree_22_rank == EXPECTED_EQ_RANK_22
        && checks.len() == 3
        && checks[0].columns == EXPECTED_COLS_32
        && checks[0].rank == EXPECTED_RANK_32
        && checks[0].corank == EXPECTED_ORBIT_SIZE
        && checks[1].columns == EXPECTED_COLS_32_X0
        && checks[1].rank == EXPECTED_RANK_32_X0
        && checks[1].corank == 1
        && checks[2].columns == EXPECTED_COLS_42_X0
        && checks[2].rank == EXPECTED_RANK_42_X0
        && checks[2].corank == 0;

    Ok(PrimeRankCertificate {
        authority_effect: "None",
        prime,
        largest_roots: use_largest_roots,
        s2,
        s3,
        imag_unit,
        direct_substitutions_passed,
        bidegree_22_rank,
        checks,
        accepted,
    })
}

fn verify_published_ranks_from_q_json_bytes(
    q_json_bytes: &[u8],
) -> Result<Vec<PrimeRankCertificate>, IsolatedLocusError> {
    let qa = parse_q_artifact_bytes(q_json_bytes)
        .map_err(|err| IsolatedLocusError::ArchiveFormat(format!("{err:?}")))?;
    let mut certs = Vec::with_capacity(3);
    for &(prime, largest) in &[(241u64, false), (241u64, true), (1201u64, false)] {
        let cert = certify_q_macaulay_ranks_mod_p(&qa.tri, &qa.den, prime, largest)?;
        if !cert.accepted {
            let bad = cert
                .checks
                .iter()
                .find(|c| {
                    let want = match (c.degree_x, c.x0_zero) {
                        (3, false) => EXPECTED_RANK_32,
                        (3, true) => EXPECTED_RANK_32_X0,
                        (4, true) => EXPECTED_RANK_42_X0,
                        _ => 0,
                    };
                    c.rank != want
                })
                .cloned();
            if let Some(c) = bad {
                let want = match (c.degree_x, c.x0_zero) {
                    (3, false) => EXPECTED_RANK_32,
                    (3, true) => EXPECTED_RANK_32_X0,
                    (4, true) => EXPECTED_RANK_42_X0,
                    _ => 0,
                };
                return Err(IsolatedLocusError::RankMismatch {
                    prime,
                    degree_x: c.degree_x,
                    x0_zero: c.x0_zero,
                    expected: want,
                    actual: c.rank,
                });
            }
            return Err(IsolatedLocusError::RankMismatch {
                prime,
                degree_x: 2,
                x0_zero: false,
                expected: EXPECTED_EQ_RANK_22,
                actual: cert.bidegree_22_rank,
            });
        }
        certs.push(cert);
    }
    Ok(certs)
}

/// Fail-closed verifier loading external `global-wall-certificate-Q-exact.json[.gz]`.
pub fn verify_isolated_ranks_from_q_file(
    q_path: &Path,
    require_published_digest: bool,
) -> Result<Vec<PrimeRankCertificate>, IsolatedLocusError> {
    if !q_path.exists() {
        return Err(IsolatedLocusError::MissingArchive {
            path: q_path.display().to_string(),
            expected_sha256: Q_EXACT_GZ_SHA256,
        });
    }
    let raw = std::fs::read(q_path)
        .map_err(|err| IsolatedLocusError::ArchiveFormat(format!("read failed: {err}")))?;
    let is_gz = raw.starts_with(&[0x1f, 0x8b]);
    let json_bytes = if is_gz {
        if require_published_digest {
            let actual = sha256_hex(&raw);
            if actual != Q_EXACT_GZ_SHA256 {
                return Err(IsolatedLocusError::DigestMismatch {
                    item: q_path.display().to_string(),
                    expected: Q_EXACT_GZ_SHA256.to_string(),
                    actual,
                });
            }
        }
        gunzip_bytes(&raw).map_err(IsolatedLocusError::ArchiveFormat)?
    } else {
        raw
    };
    if require_published_digest {
        let actual_json = sha256_hex(&json_bytes);
        if actual_json != Q_EXACT_JSON_SHA256 {
            return Err(IsolatedLocusError::DigestMismatch {
                item: format!("{} (json)", q_path.display()),
                expected: Q_EXACT_JSON_SHA256.to_string(),
                actual: actual_json,
            });
        }
    }
    verify_published_ranks_from_q_json_bytes(&json_bytes)
}

/// Fail-closed verifier loading external Zenodo `mub6-wall-artifacts-v1.3.zip`.
pub fn verify_isolated_ranks_from_v13_zip(
    v13_zip_path: &Path,
) -> Result<Vec<PrimeRankCertificate>, IsolatedLocusError> {
    if !v13_zip_path.exists() {
        return Err(IsolatedLocusError::MissingArchive {
            path: v13_zip_path.display().to_string(),
            expected_sha256: V13_ZIP_SHA256,
        });
    }
    let bytes = std::fs::read(v13_zip_path)
        .map_err(|err| IsolatedLocusError::ArchiveFormat(format!("read failed: {err}")))?;
    let actual_outer = sha256_hex(&bytes);
    if actual_outer != V13_ZIP_SHA256 {
        return Err(IsolatedLocusError::DigestMismatch {
            item: v13_zip_path.display().to_string(),
            expected: V13_ZIP_SHA256.to_string(),
            actual: actual_outer,
        });
    }
    let outer =
        ZipBytesArchive::from_bytes(&bytes).map_err(IsolatedLocusError::ArchiveFormat)?;
    let v1_entry = outer
        .entries()
        .iter()
        .find(|e| e.name.ends_with("baseline/mub6-wall-artifacts-v1.zip"))
        .ok_or_else(|| {
            IsolatedLocusError::ArchiveFormat("nested v1.zip not found".to_string())
        })?;
    let v1_bytes = outer
        .read_member_entry(v1_entry)
        .map_err(IsolatedLocusError::ArchiveFormat)?;
    let actual_v1 = sha256_hex(&v1_bytes);
    if actual_v1 != BASELINE_V1_ZIP_SHA256 {
        return Err(IsolatedLocusError::DigestMismatch {
            item: v1_entry.name.clone(),
            expected: BASELINE_V1_ZIP_SHA256.to_string(),
            actual: actual_v1,
        });
    }
    let inner =
        ZipBytesArchive::from_bytes(&v1_bytes).map_err(IsolatedLocusError::ArchiveFormat)?;
    let q_entry = inner
        .entries()
        .iter()
        .find(|e| e.name.ends_with("global-wall-certificate-Q-exact.json.gz"))
        .ok_or_else(|| {
            IsolatedLocusError::ArchiveFormat("Q-exact.json.gz not found".to_string())
        })?;
    let q_gz = inner
        .read_member_entry(q_entry)
        .map_err(IsolatedLocusError::ArchiveFormat)?;
    let actual_gz = sha256_hex(&q_gz);
    if actual_gz != Q_EXACT_GZ_SHA256 {
        return Err(IsolatedLocusError::DigestMismatch {
            item: q_entry.name.clone(),
            expected: Q_EXACT_GZ_SHA256.to_string(),
            actual: actual_gz,
        });
    }
    let q_json = gunzip_bytes(&q_gz).map_err(IsolatedLocusError::ArchiveFormat)?;
    let actual_json = sha256_hex(&q_json);
    if actual_json != Q_EXACT_JSON_SHA256 {
        return Err(IsolatedLocusError::DigestMismatch {
            item: format!("{} (decompressed)", q_entry.name),
            expected: Q_EXACT_JSON_SHA256.to_string(),
            actual: actual_json,
        });
    }
    verify_published_ranks_from_q_json_bytes(&q_json)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isolated_wall::f4_from_i64;
    use num_traits::One;
    use std::path::PathBuf;

    fn isolated_kit_path() -> PathBuf {
        super::experiments_root().join("kits/one-equator-three-axes/kits/isolated-equality.zip")
    }

    #[test]
    fn isolated_72_ray_orbit_matches_archived_receipt_digests() {
        let report =
            verify_isolated_kit_archive(&isolated_kit_path()).expect("isolated kit replay passes");
        assert_eq!(report.authority_effect, "None");
        assert!(report.char_zero_projector_valid);
        assert_eq!(report.char_zero_distinct_projectors, 72);
        assert!(report.char_zero_uniform_sum_12_identity);
        assert_eq!(report.prime_replays.len(), 2);

        let p241 = &report.prime_replays[0];
        assert_eq!(p241.prime, 241);
        assert_eq!(p241.zeta24_residue, 2);
        assert_eq!(p241.sqrt5_residue, 103);
        assert_eq!(p241.omega_residue, 15);
        assert!(p241.trace_is_one);
        assert!(p241.idempotent);
        assert_eq!(p241.distinct_projectors, 72);
        assert!(p241.uniform_sum_12_identity);
        assert_eq!(p241.sorted_images_sha256, EXPECTED_SORTED_IMAGES_SHA256_241);
        assert!(p241.matches_archived_digest);

        let p1201 = &report.prime_replays[1];
        assert_eq!(p1201.prime, 1201);
        assert_eq!(p1201.zeta24_residue, 90);
        assert_eq!(p1201.sqrt5_residue, 155);
        assert_eq!(p1201.omega_residue, 570);
        assert!(p1201.trace_is_one);
        assert!(p1201.idempotent);
        assert_eq!(p1201.distinct_projectors, 72);
        assert!(p1201.uniform_sum_12_identity);
        assert_eq!(p1201.sorted_images_sha256, EXPECTED_SORTED_IMAGES_SHA256_1201);
        assert!(p1201.matches_archived_digest);

        assert!(report.accepted);
    }

    #[test]
    fn orbit_negative_controls_reject_missing_parity_and_perturbed_projector() {
        let no_parity = certify_isolated_orbit_72(OrbitCheckOptions {
            omit_parity_flip: true,
            ..Default::default()
        })
        .expect("report returned");
        assert_eq!(no_parity.char_zero_distinct_projectors, 36);
        assert_eq!(no_parity.prime_replays[0].distinct_projectors, 36);
        assert!(!no_parity.accepted);

        let perturbed = certify_isolated_orbit_72(OrbitCheckOptions {
            perturb_projector_entry: true,
            ..Default::default()
        })
        .expect("report returned");
        assert!(!perturbed.char_zero_projector_valid);
        assert!(!perturbed.prime_replays[0].trace_is_one);
        assert!(!perturbed.prime_replays[0].idempotent);
        assert!(!perturbed.prime_replays[0].matches_archived_digest);
        assert!(!perturbed.accepted);
    }

    #[test]
    fn q_lift_direct_substitution_and_macaulay_engine_on_synthetic_q() {
        // Synthetic full-rank symmetric 441x441 matrix over Z[sqrt(2), sqrt(3)] with off-diagonal couplings
        // exercising both real (21..231) and imaginary (231..441) lift sectors.
        let mut q_full: Vec<(usize, usize, F4Int)> = Vec::new();
        for i in 0..441 {
            q_full.push((i, i, f4_from_i64([10, 1, 1, 0])));
            if i + 1 < 441 && i % 37 == 0 {
                q_full.push((i, i + 1, f4_from_i64([1, 2, -1, 1])));
            }
        }
        let den = BigInt::one();

        for &(prime, largest, exp_roots) in &[
            (241u64, false, (22u64, 56u64, 64u64)),
            (241u64, true, (219u64, 185u64, 177u64)),
            (1201u64, false, (336u64, 538u64, 49u64)),
        ] {
            let cert = certify_q_macaulay_ranks_mod_p(&q_full, &den, prime, largest)
                .expect("synthetic Q lift and Macaulay ranks succeed");
            assert_eq!(cert.authority_effect, "None");
            assert_eq!((cert.s2, cert.s3, cert.imag_unit), exp_roots);
            assert_eq!(cert.direct_substitutions_passed, 3);
            assert_eq!(cert.bidegree_22_rank, 441);
            assert_eq!(cert.checks[0].columns, 1176);
            assert_eq!(cert.checks[0].rank, 1176);
            assert_eq!(cert.checks[0].corank, 0);
            assert_eq!(cert.checks[1].columns, 735);
            assert_eq!(cert.checks[1].rank, 735);
            assert_eq!(cert.checks[1].corank, 0);
            assert_eq!(cert.checks[2].columns, 1470);
            assert_eq!(cert.checks[2].rank, 1470);
            assert_eq!(cert.checks[2].corank, 0);
            // Not the published rank-370 Q, so published `accepted` must remain false!
            assert!(!cert.accepted);
        }

        // Negative control: drop rows touching x0-independent diagonal monomials (pairs 6..21)
        // so rank at x0=0 drops strictly below 1470.
        let mut q_reduced: Vec<(usize, usize, F4Int)> = Vec::new();
        for i in 0..6 {
            q_reduced.push((i, i, f4_from_i64([1, 0, 0, 0])));
        }
        let cert_drop = certify_q_macaulay_ranks_mod_p(&q_reduced, &den, 241, false)
            .expect("sparse Q succeeds");
        assert_eq!(cert_drop.direct_substitutions_passed, 3);
        assert_eq!(cert_drop.bidegree_22_rank, 6);
        assert!(cert_drop.checks[2].rank < EXPECTED_RANK_42_X0);
        assert!(!cert_drop.accepted);

        // Negative control: denominator divisible by prime fails closed.
        assert!(matches!(
            certify_q_macaulay_ranks_mod_p(&q_full, &BigInt::from(241u64), 241, false),
            Err(IsolatedLocusError::DenominatorNotInvertible { prime: 241 })
        ));
    }

    #[test]
    fn missing_external_q_or_v13_zip_fails_closed() {
        assert!(matches!(
            verify_isolated_ranks_from_q_file(Path::new("/nonexistent/Q-exact.json.gz"), true),
            Err(IsolatedLocusError::MissingArchive {
                expected_sha256,
                ..
            }) if expected_sha256 == Q_EXACT_GZ_SHA256
        ));
        assert!(matches!(
            verify_isolated_ranks_from_v13_zip(Path::new("/nonexistent/v1.3.zip")),
            Err(IsolatedLocusError::MissingArchive {
                expected_sha256,
                ..
            }) if expected_sha256 == V13_ZIP_SHA256
        ));
    }
}

#[cfg(test)]
fn experiments_root() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        if parent.join("kits").is_dir() || parent.join("evidence").is_dir() {
            return parent.to_path_buf();
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("atlas/papers/006_quantum_mechanics_and_gravity/006_mub");
        if candidate.join("kits").is_dir() || candidate.join("evidence").is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
