//! 5-input NAND circuit counting bounds and exact truth-table DAG enumeration (`HYP-A-M3`).
//!
//! Task: verify exact counting bounds on well-formed `n`-input `s`-gate 2-input NAND circuits
//! matching `fm/lean/Math/Computation/CircuitCounting.lean` and
//! `fm/lean/OmegaCodex/WitnessedPackageComposition.lean`, and enumerate the exact set `F_{5, s}`
//! of 5-input Boolean truth tables realizable with at most `s <= 4` 2-input NAND gates.
//!
//! Cost measure: unordered canonical 32-row `u32` wire-table sets for `s = 0..=3`, followed by
//! a full fourth-gate pair sweep `!(u & v)` for `s = 4`.

use std::collections::HashSet;
use std::path::PathBuf;

fn workspace_root() -> PathBuf {
    codex_check_common::repo_root()
}

fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth += 1;
            out.push(b' ');
            i += 2;
            continue;
        }
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                out.push(b' ');
                i += 2;
                continue;
            }
            if bytes[i] == b'\n' {
                out.push(b'\n');
            }
            i += 1;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn contains_lean_anchor(code: &str, needle: &str) -> bool {
    let bytes = code.as_bytes();
    let nbytes = needle.as_bytes();
    if nbytes.is_empty() || nbytes.len() > bytes.len() {
        return false;
    }
    let is_ident_byte = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'';
    let check_left = is_ident_byte(nbytes[0]);
    let check_right = is_ident_byte(nbytes[nbytes.len() - 1]);
    let mut start = 0usize;
    while let Some(rel) = code[start..].find(needle) {
        let idx = start + rel;
        let end = idx + nbytes.len();
        let left_ok = !check_left || idx == 0 || !is_ident_byte(bytes[idx - 1]);
        let right_ok = !check_right || end == bytes.len() || !is_ident_byte(bytes[end]);
        if left_ok && right_ok {
            return true;
        }
        start = idx + 1;
    }
    false
}

fn gate_count(k: u128, s: u32) -> u128 {
    let mut acc = 1u128;
    for i in 0..s {
        let w = k + (i as u128);
        acc = acc.checked_mul(w * w).expect("gate_count overflow");
    }
    acc
}

fn circuit_count(n: u128, s: u32) -> u128 {
    gate_count(n, s)
        .checked_mul(n + (s as u128))
        .expect("circuit_count overflow")
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct WireSet {
    len: u8,
    wires: [u32; 8],
}

impl WireSet {
    fn from_inputs(n: usize) -> Self {
        assert!(n <= 5, "bit-parallel u32 table supports up to n=5 inputs");
        let rows = 1u32 << n;
        let mut wires = [0u32; 8];
        for (i, slot) in wires[..n].iter_mut().enumerate() {
            let mut mask = 0u32;
            for r in 0..rows {
                if ((r >> i) & 1) == 1 {
                    mask |= 1u32 << r;
                }
            }
            *slot = mask;
        }
        wires[..n].sort_unstable();
        Self {
            len: n as u8,
            wires,
        }
    }

    fn slice(&self) -> &[u32] {
        &self.wires[..self.len as usize]
    }

    fn insert_sorted(&self, val: u32) -> Option<Self> {
        let n = self.len as usize;
        if self.wires[..n].binary_search(&val).is_ok() {
            return None;
        }
        assert!(n < 8, "WireSet capacity exceeded");
        let mut next = *self;
        let pos = next.wires[..n].partition_point(|&x| x < val);
        next.wires.copy_within(pos..n, pos + 1);
        next.wires[pos] = val;
        next.len = (n + 1) as u8;
        Some(next)
    }
}

fn enumerate_nand_realizable_up_to_4(n: usize) -> ([usize; 5], HashSet<u32>) {
    assert!((1..=5).contains(&n));
    let mask_all = if n == 5 { u32::MAX } else { (1u32 << (1usize << n)) - 1 };
    let initial = WireSet::from_inputs(n);
    let mut frontier: HashSet<WireSet> = HashSet::new();
    frontier.insert(initial);

    let mut realized: HashSet<u32> = initial.slice().iter().copied().collect();
    let mut counts = [0usize; 5];
    counts[0] = realized.len();

    for slot in counts.iter_mut().skip(1).take(3) {
        let mut next_frontier = frontier.clone();
        for ws in &frontier {
            let s = ws.slice();
            for i in 0..s.len() {
                for j in i..s.len() {
                    let nand = (!(s[i] & s[j])) & mask_all;
                    realized.insert(nand);
                    if let Some(child) = ws.insert_sorted(nand) {
                        next_frontier.insert(child);
                    }
                }
            }
        }
        frontier = next_frontier;
        *slot = realized.len();
    }

    // Step 4: sweep all unordered pairs (u, v) from every canonical wire set at s <= 3.
    for ws in &frontier {
        let s = ws.slice();
        for i in 0..s.len() {
            for j in i..s.len() {
                let nand = (!(s[i] & s[j])) & mask_all;
                realized.insert(nand);
            }
        }
    }
    counts[4] = realized.len();
    (counts, realized)
}

#[test]
fn circuit_counting_lean_anchors_present_and_clean() {
    let root = workspace_root();
    let cc_path = root.join("fm/lean/Math/Computation/CircuitCounting.lean");
    let wpc_path = root.join("fm/lean/OmegaCodex/WitnessedPackageComposition.lean");
    let cc_src = std::fs::read_to_string(&cc_path).expect("read fm/lean/Math/Computation/CircuitCounting.lean");
    let wpc_src = std::fs::read_to_string(&wpc_path)
        .expect("read fm/lean/OmegaCodex/WitnessedPackageComposition.lean");

    let cc_code = strip_lean_comments(&cc_src);
    let wpc_code = strip_lean_comments(&wpc_src);

    for (label, code) in [
        ("fm/lean/Math/Computation/CircuitCounting.lean", &cc_code),
        ("fm/lean/OmegaCodex/WitnessedPackageComposition.lean", &wpc_code),
    ] {
        assert!(!contains_lean_anchor(code, "sorry"), "{label} contains sorry");
        assert!(!contains_lean_anchor(code, "admit"), "{label} contains admit");
        assert!(!code.contains("sorryAx"), "{label} references sorryAx");
        assert!(!code.contains("Mathlib"), "{label} references Mathlib");
        assert!(!code.contains("Classical.choice"), "{label} references Classical.choice");
    }

    for anchor in [
        "def circuitCount",
        "theorem shannon_counting",
        "theorem count_5_5",
        "theorem five_input_needs_six",
        "theorem xor_no_one_gate",
    ] {
        assert!(
            contains_lean_anchor(&cc_code, anchor),
            "fm/lean/Math/Computation/CircuitCounting.lean missing `{anchor}`"
        );
    }

    for anchor in [
        "import Computation.CircuitCounting",
        "theorem count_5_4_and_5_6",
        "theorem five_input_fn_needs_six",
        "def boolFnPointed",
        "theorem five_input_package_obstruction",
    ] {
        assert!(
            contains_lean_anchor(&wpc_code, anchor),
            "fm/lean/OmegaCodex/WitnessedPackageComposition.lean missing `{anchor}`"
        );
    }
}

#[test]
fn five_input_exact_circuit_counts_against_two_pow_32() {
    let two_pow_32: u128 = 1u128 << 32;
    assert_eq!(two_pow_32, 4_294_967_296);

    let expected: [(u32, u128, bool); 7] = [
        (0, 5, true),
        (1, 150, true),
        (2, 6_300, true),
        (3, 352_800, true),
        (4, 25_401_600, true),
        (5, 2_286_144_000, true),
        (6, 251_475_840_000, false),
    ];

    for (s, exp_count, strict_below) in expected {
        let got = circuit_count(5, s);
        assert_eq!(got, exp_count, "unexpected circuit_count(5, {s})");
        assert_eq!(got < two_pow_32, strict_below, "threshold mismatch at s={s}");
    }

    // Cross-check n=4 transition between s=2 and s=3 matching CircuitCounting.lean.
    let two_pow_16: u128 = 1u128 << 16;
    assert_eq!(circuit_count(4, 2), 2_400);
    assert!(circuit_count(4, 2) < two_pow_16);
    assert_eq!(circuit_count(4, 3), 100_800);
    assert!(circuit_count(4, 3) >= two_pow_16);
}

#[test]
fn two_input_nand_calibration_and_five_input_parity_majority_exclusion() {
    // n = 2 calibration: 2-input XOR requires 4 NAND gates (excluded at s <= 3, realized at s = 4).
    let xor2 = 0b0110u32;
    let initial2 = WireSet::from_inputs(2);
    let mut frontier2: HashSet<WireSet> = HashSet::new();
    frontier2.insert(initial2);
    let mut realized2: HashSet<u32> = initial2.slice().iter().copied().collect();
    let mask2 = 0b1111u32;
    for step in 1..=3 {
        let mut next = frontier2.clone();
        for ws in &frontier2 {
            let s = ws.slice();
            for i in 0..s.len() {
                for j in i..s.len() {
                    let nand = (!(s[i] & s[j])) & mask2;
                    realized2.insert(nand);
                    if let Some(child) = ws.insert_sorted(nand) {
                        next.insert(child);
                    }
                }
            }
        }
        frontier2 = next;
        assert!(
            !realized2.contains(&xor2),
            "2-input XOR unexpectedly appeared at s={step}"
        );
    }
    for ws in &frontier2 {
        let s = ws.slice();
        for i in 0..s.len() {
            for j in i..s.len() {
                realized2.insert((!(s[i] & s[j])) & mask2);
            }
        }
    }
    assert!(realized2.contains(&xor2), "2-input XOR must appear by s=4 NAND gates");
    let xnor2 = (!xor2) & mask2;
    assert!(!realized2.contains(&xnor2), "2-input XNOR requires 5 NAND gates without constants");
    assert_eq!(
        realized2.len(),
        15,
        "15 of 16 two-input Boolean functions require <= 4 NAND gates (all except XNOR)"
    );

    // Exact n=5 ordered-syntactic brute-force cross-check up to s = 3 (25 * 36 * 49 = 44,100 gate lists).
    let inputs5 = WireSet::from_inputs(5);
    let mut exact_s2: HashSet<u32> = inputs5.slice().iter().copied().collect();
    let mut exact_s3: HashSet<u32> = exact_s2.clone();
    for a1 in 0..5 {
        for b1 in 0..5 {
            let mut w5 = [0u32; 8];
            w5[..5].copy_from_slice(inputs5.slice());
            let g1 = !(w5[a1] & w5[b1]);
            w5[5] = g1;
            exact_s2.insert(g1);
            exact_s3.insert(g1);
            for a2 in 0..6 {
                for b2 in 0..6 {
                    let g2 = !(w5[a2] & w5[b2]);
                    w5[6] = g2;
                    exact_s2.insert(g2);
                    exact_s3.insert(g2);
                    for a3 in 0..7 {
                        for b3 in 0..7 {
                            let g3 = !(w5[a3] & w5[b3]);
                            exact_s3.insert(g3);
                        }
                    }
                }
            }
        }
    }

    // n = 5 exact DAG enumeration across s = 0..=4 (<= 4 gates).
    let (counts, realized5) = enumerate_nand_realizable_up_to_4(5);
    let realized5_s3_frontier = {
        let initial5 = WireSet::from_inputs(5);
        let mut f: HashSet<WireSet> = [initial5].into_iter().collect();
        let mut r: HashSet<u32> = initial5.slice().iter().copied().collect();
        for step in 1..=3 {
            let mut nf = f.clone();
            for ws in &f {
                let s = ws.slice();
                for i in 0..s.len() {
                    for j in i..s.len() {
                        let nand = !(s[i] & s[j]);
                        r.insert(nand);
                        if let Some(ch) = ws.insert_sorted(nand) {
                            nf.insert(ch);
                        }
                    }
                }
            }
            if step == 2 {
                assert_eq!(r, exact_s2, "WireSet canonicalizer diverged from ordered gateLists at s=2");
            }
            f = nf;
        }
        r
    };
    assert_eq!(
        realized5_s3_frontier, exact_s3,
        "WireSet canonicalizer diverged from ordered gateLists at s=3"
    );
    assert_eq!(counts, [5, 20, 81, 347, 1507]);
    for s in 0..=4 {
        let syn = circuit_count(5, s as u32);
        eprintln!(
            "HYP-A-M3 n=5 s={s}: |F_{{5,{s}}}| = {} vs circuit_count(5,{s}) = {syn}",
            counts[s]
        );
        assert!(
            (counts[s] as u128) <= syn,
            "distinct realizable tables |F_{{5,{s}}}|={} exceeded syntactic circuit_count={syn}",
            counts[s]
        );
        if s > 0 {
            assert!(
                counts[s] > counts[s - 1],
                "realizable count did not increase at s={s}: {} <= {}",
                counts[s],
                counts[s - 1]
            );
        }
    }

    let mut parity5 = 0u32;
    let mut majority5 = 0u32;
    for r in 0u32..32 {
        if (r.count_ones() & 1) == 1 {
            parity5 |= 1u32 << r;
        }
        if r.count_ones() >= 3 {
            majority5 |= 1u32 << r;
        }
    }
    assert!(
        !realized5.contains(&parity5),
        "5-input parity must not be realizable with <= 4 two-input NAND gates (|F_{{5,4}}|={})",
        counts[4]
    );
    assert!(
        !realized5.contains(&majority5),
        "5-input majority must not be realizable with <= 4 two-input NAND gates (|F_{{5,4}}|={})",
        counts[4]
    );
}
