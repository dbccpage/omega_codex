//! The Mersenne Twister as CPython's `random.Random(int)` seeds and draws it.
//!
//! Thompson draws must replay bit for bit from the seed the Python yardstick used,
//! so the seeding (`init_by_array` over the seed's 32-bit words) and `getrandbits`
//! follow CPython's `_randommodule.c`. AuthorityEffect: None.
use num_bigint::BigUint;

const N: usize = 624;
const M: usize = 397;

/// One MT19937 state.
pub struct Mt19937 {
    state: [u32; N],
    index: usize,
}

impl Mt19937 {
    fn init_genrand(seed: u32) -> Self {
        let mut state = [0u32; N];
        state[0] = seed;
        for i in 1..N {
            let prev = state[i - 1];
            state[i] = 1_812_433_253u32
                .wrapping_mul(prev ^ (prev >> 30))
                .wrapping_add(i as u32);
        }
        Self { state, index: N }
    }

    /// `random.Random(seed)` for a whole-number seed (its absolute value, as CPython).
    pub fn from_seed(seed: &BigUint) -> Self {
        let mut key = seed.to_u32_digits();
        if key.is_empty() {
            key.push(0);
        }
        let mut mt = Self::init_genrand(19_650_218);
        let (mut i, mut j) = (1usize, 0usize);
        for _ in 0..N.max(key.len()) {
            let prev = mt.state[i - 1];
            mt.state[i] = (mt.state[i] ^ (prev ^ (prev >> 30)).wrapping_mul(1_664_525))
                .wrapping_add(key[j])
                .wrapping_add(j as u32);
            i += 1;
            j += 1;
            if i >= N {
                mt.state[0] = mt.state[N - 1];
                i = 1;
            }
            if j >= key.len() {
                j = 0;
            }
        }
        for _ in 0..N - 1 {
            let prev = mt.state[i - 1];
            mt.state[i] = (mt.state[i] ^ (prev ^ (prev >> 30)).wrapping_mul(1_566_083_941))
                .wrapping_sub(i as u32);
            i += 1;
            if i >= N {
                mt.state[0] = mt.state[N - 1];
                i = 1;
            }
        }
        mt.state[0] = 0x8000_0000;
        mt
    }

    fn twist(&mut self) {
        for k in 0..N {
            let y = (self.state[k] & 0x8000_0000) | (self.state[(k + 1) % N] & 0x7fff_ffff);
            let mag = if y & 1 == 1 { 0x9908_b0df } else { 0 };
            self.state[k] = self.state[(k + M) % N] ^ (y >> 1) ^ mag;
        }
        self.index = 0;
    }

    /// The next 32-bit output.
    pub fn next_u32(&mut self) -> u32 {
        if self.index >= N {
            self.twist();
        }
        let mut y = self.state[self.index];
        self.index += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^ (y >> 18)
    }

    /// `getrandbits(64)`: the first 32-bit word is the low half.
    pub fn getrandbits64(&mut self) -> u64 {
        let low = u64::from(self.next_u32());
        let high = u64::from(self.next_u32());
        low | (high << 32)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_cpython_for_seed_42() {
        // random.Random(42).getrandbits(32), then getrandbits(64)
        let mut mt = Mt19937::from_seed(&BigUint::from(42u32));
        assert_eq!(mt.next_u32(), 2_746_317_213);
        assert_eq!(mt.getrandbits64(), 461_366_972_257_415_551);
        let big = (BigUint::from(1u32) << 70u32) + BigUint::from(5u32);
        assert_eq!(Mt19937::from_seed(&big).getrandbits64(), 7_192_407_739_748_854_955);
        assert_eq!(Mt19937::from_seed(&BigUint::from(0u32)).getrandbits64(), 7_106_521_602_475_165_645);
    }
}
