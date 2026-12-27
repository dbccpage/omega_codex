//! Pure-integer MT19937 PRNG matching CPython `random.Random(seed)` for
//! integer seeds (zero floating-point operations, zero panics).
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;

use crate::contracts::CanonicalTerminal;
use crate::rop::Refusal;

const N: usize = 624;
const M: usize = 397;

/// Deterministic Mersenne Twister seeded identically to CPython `random.Random(int)`.
#[derive(Clone, Debug)]
pub struct SeededMt19937 {
    mt: [u32; N],
    index: usize,
}

impl SeededMt19937 {
    /// Seeds using the absolute value of `seed`, matching CPython `init_by_array`.
    pub fn new(seed: i128) -> Self {
        let mut n = seed.unsigned_abs();
        let mut key: Vec<u32> = Vec::new();
        while n > 0 {
            key.push((n & 0xffff_ffff) as u32);
            n >>= 32;
        }
        if key.is_empty() {
            key.push(0);
        }
        let mut r = Self {
            mt: [0; N],
            index: N,
        };
        r.init_by_array(&key);
        r
    }

    fn init_genrand(&mut self, s: u32) {
        self.mt[0] = s;
        for i in 1..N {
            let prev = self.mt[i - 1];
            self.mt[i] = 1_812_433_253u32
                .wrapping_mul(prev ^ (prev >> 30))
                .wrapping_add(i as u32);
        }
        self.index = N;
    }

    fn init_by_array(&mut self, key: &[u32]) {
        self.init_genrand(19_650_218);
        let mut i = 1usize;
        let mut j = 0usize;
        let mut k = N.max(key.len());
        while k > 0 {
            let prev = self.mt[i - 1];
            self.mt[i] = (self.mt[i] ^ (prev ^ (prev >> 30)).wrapping_mul(1_664_525))
                .wrapping_add(key[j])
                .wrapping_add(j as u32);
            i += 1;
            j += 1;
            if i >= N {
                self.mt[0] = self.mt[N - 1];
                i = 1;
            }
            if j >= key.len() {
                j = 0;
            }
            k -= 1;
        }
        k = N - 1;
        while k > 0 {
            let prev = self.mt[i - 1];
            self.mt[i] = (self.mt[i] ^ (prev ^ (prev >> 30)).wrapping_mul(1_566_083_941))
                .wrapping_sub(i as u32);
            i += 1;
            if i >= N {
                self.mt[0] = self.mt[N - 1];
                i = 1;
            }
            k -= 1;
        }
        self.mt[0] = 0x8000_0000;
    }

    fn generate(&mut self) {
        const UPPER: u32 = 0x8000_0000;
        const LOWER: u32 = 0x7fff_ffff;
        const MATRIX_A: u32 = 0x9908_b0df;
        for kk in 0..N {
            let y = (self.mt[kk] & UPPER) | (self.mt[(kk + 1) % N] & LOWER);
            let mag = if y & 1 == 1 { MATRIX_A } else { 0 };
            self.mt[kk] = self.mt[(kk + M) % N] ^ (y >> 1) ^ mag;
        }
        self.index = 0;
    }

    /// One tempered 32-bit output (`genrand_uint32`).
    pub fn next_u32(&mut self) -> u32 {
        if self.index >= N {
            self.generate();
        }
        let mut y = self.mt[self.index];
        self.index += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^= y >> 18;
        y
    }

    /// Returns `k` random bits for `1 <= k <= 64`, or refuses out-of-range `k`.
    pub fn getrandbits(&mut self, k: u32) -> Result<u64, Refusal> {
        if !(1..=64).contains(&k) {
            return Err(Refusal::simple(
                "PRNG_BIT_WIDTH",
                "getrandbits supports 1..=64 bits",
                CanonicalTerminal::Refuse,
            ));
        }
        if k <= 32 {
            return Ok(u64::from(self.next_u32() >> (32 - k)));
        }
        let low = u64::from(self.next_u32());
        let high = u64::from(self.next_u32() >> (64 - k));
        Ok(low | (high << 32))
    }

    /// Rejection-sampled integer in `0..n`, refusing `n == 0`.
    pub fn randbelow(&mut self, n: u64) -> Result<u64, Refusal> {
        if n == 0 {
            return Err(Refusal::simple(
                "PRNG_EMPTY_BOUND",
                "randbelow requires n >= 1",
                CanonicalTerminal::Refuse,
            ));
        }
        let k = 64 - n.leading_zeros();
        loop {
            let r = self.getrandbits(k)?;
            if r < n {
                return Ok(r);
            }
        }
    }

    /// Inclusive integer draw in `[a, b]`, refusing empty ranges (`a > b`) or width overflow.
    pub fn randint(&mut self, a: i64, b: i64) -> Result<i64, Refusal> {
        if a > b {
            return Err(Refusal::simple(
                "PRNG_EMPTY_RANGE",
                "randint requires a <= b",
                CanonicalTerminal::Refuse,
            ));
        }
        let width_i128 = i128::from(b) - i128::from(a) + 1;
        let width = u64::try_from(width_i128).map_err(|_| Refusal::overflow("prng::randint"))?;
        let offset = self.randbelow(width)?;
        let raw = i128::from(a) + i128::from(offset);
        i64::try_from(raw).map_err(|_| Refusal::overflow("prng::randint"))
    }

    /// Uniform choice from a non-empty slice; refuses empty slices.
    pub fn choice<'a, T>(&mut self, seq: &'a [T]) -> Result<&'a T, Refusal> {
        if seq.is_empty() {
            return Err(Refusal::simple(
                "PRNG_EMPTY_SLICE",
                "cannot choose from an empty slice",
                CanonicalTerminal::Refuse,
            ));
        }
        let idx = self.randbelow(seq.len() as u64)? as usize;
        seq.get(idx).ok_or_else(|| {
            Refusal::simple(
                "PRNG_INDEX_ERROR",
                "generated index out of range",
                CanonicalTerminal::Refuse,
            )
        })
    }

    /// Draws `k` elements without replacement (CPython 3.11+ pool/set selection).
    pub fn sample<T: Clone>(&mut self, population: &[T], k: usize) -> Result<Vec<T>, Refusal> {
        let n = population.len();
        if k > n {
            return Err(Refusal::simple(
                "PRNG_SAMPLE_TOO_LARGE",
                "sample size exceeds population length",
                CanonicalTerminal::Refuse,
            ));
        }
        let mut setsize = 21usize;
        if k > 5 {
            let target = k.checked_mul(3).ok_or_else(|| Refusal::overflow("prng::sample"))?;
            let mut p = 1usize;
            while p < target {
                p = p.checked_mul(4).ok_or_else(|| Refusal::overflow("prng::sample"))?;
            }
            setsize = setsize
                .checked_add(p)
                .ok_or_else(|| Refusal::overflow("prng::sample"))?;
        }
        let mut result = Vec::with_capacity(k);
        if n <= setsize {
            let mut pool: Vec<T> = population.to_vec();
            for i in 0..k {
                let j = self.randbelow((n - i) as u64)? as usize;
                let last = n - i - 1;
                result.push(pool[j].clone());
                pool[j] = pool[last].clone();
            }
        } else {
            let mut selected = BTreeSet::new();
            for _ in 0..k {
                let mut j = self.randbelow(n as u64)? as usize;
                while selected.contains(&j) {
                    j = self.randbelow(n as u64)? as usize;
                }
                selected.insert(j);
                result.push(population[j].clone());
            }
        }
        Ok(result)
    }
}
