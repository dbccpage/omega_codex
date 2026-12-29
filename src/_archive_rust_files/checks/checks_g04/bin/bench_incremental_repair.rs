//! Offline workload benchmark for Hypothesis B2 (`HYP-B2`): Exact Finite Constraint Repair
//! on finite cellular 2-complexes over F2.
//!
//! TASK: Given a valid cellular 2-complex `(n_v, n_e, n_f, D_0, D_1)` satisfying `D_1 D_0 = 0 (mod 2)`,
//! a flat cochain `a in ker(D_1)`, and a localized edge perturbation `delta_a` of Hamming weight `w <= 3`
//! producing `a' = a xor delta_a`:
//!   1. Compute syndrome `s' = D_1 a' in F2^{n_f}`.
//!   2. Recover a canonical minimum-weight repair `u in F2^{n_e}` (`wt(u) <= 3`) using `s'` and `D_1`
//!      alone (never reading `delta_a` during repair) such that `a_tilde = a' xor u in ker(D_1)`.
//!   3. Classify `a_tilde` under the `F2WitnessTrichotomy` contract into `GAUGE_EXACT` with witness
//!      `lambda in F2^{n_v}` (`D_0 lambda = a_tilde`) or `GLOBAL_H1_OBSTRUCTION` with cocycle separator
//!      `z in ker(D_0^T)` (`D_0^T z = 0` and `<a_tilde, z> = 1`).
//!
//! COMPARISON CLASS:
//!   - `ScratchGaussJordan`: Preallocated bitpacked `[u64; 32]` workspace evaluating `s' = D_1 a'`
//!     across all `n_f` faces, running canonical local minimum-weight repair, and running F2 Gauss-Jordan
//!     elimination on `[D_0 | a_tilde | I_{n_e}]` on every step.
//!   - `IncrementalDualBasis`: One-time `setup(D_0, D_1)` builds RREF gauge extractor columns `G(:, e)`
//!     and dual homology basis separators `z^(1)..z^(b_1) in ker(D_0^T)`, then each step updates `s'` at
//!     touched incident faces only (`0` heap allocations), repairs `u`, and updates `(lambda_hat, h)`
//!     over the closed step `delta_a xor u`.
//!
//! COST MEASURES (integer only, zero floats):
//!   - `word_ops`: deterministic 64-bit word XOR/AND/popcnt and bit-probe count.
//!   - `cycles`: hardware `rdtsc` cycles on `x86_64` (nanoseconds fallback on other targets).
//!   - `amortized_ratio_bps` and `steady_ratio_bps`: integer basis points (`2000 bps = 20.00%`).
//!   - `alloc_calls`, `alloc_bytes`: heap allocations measured inside the timed incremental step.

use checks_g04::pyjson::{dumps, indent, obj, s, J};
use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};

// ------------------------------------------------------------------ allocation & cycle counters

struct CountingAlloc;

static ALLOC_CALLS: AtomicU64 = AtomicU64::new(0);
static ALLOC_BYTES: AtomicU64 = AtomicU64::new(0);

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOC_CALLS.fetch_add(1, Ordering::Relaxed);
        ALLOC_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOC_CALLS.fetch_add(1, Ordering::Relaxed);
        ALLOC_BYTES.fetch_add(new_size as u64, Ordering::Relaxed);
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

fn with_alloc_counter<R>(f: impl FnOnce() -> R) -> (R, u64, u64) {
    let c0 = ALLOC_CALLS.load(Ordering::Relaxed);
    let b0 = ALLOC_BYTES.load(Ordering::Relaxed);
    let out = f();
    let c1 = ALLOC_CALLS.load(Ordering::Relaxed);
    let b1 = ALLOC_BYTES.load(Ordering::Relaxed);
    (out, c1.saturating_sub(c0), b1.saturating_sub(b0))
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn read_cycles() -> u64 {
    unsafe { core::arch::x86_64::_rdtsc() }
}

#[cfg(not(target_arch = "x86_64"))]
#[inline]
fn read_cycles() -> u64 {
    0
}

// ------------------------------------------------------------------ packed bit helpers

const MAX_V_WORDS: usize = 16; // supports n_v <= 1024
const MAX_E_WORDS: usize = 32; // supports n_e <= 2048
const MAX_F_WORDS: usize = 16; // supports n_f <= 1024

#[inline]
fn bit_get(words: &[u64], idx: usize) -> u8 {
    ((words[idx >> 6] >> (idx & 63)) & 1) as u8
}

#[inline]
fn bit_toggle(words: &mut [u64], idx: usize) {
    words[idx >> 6] ^= 1u64 << (idx & 63);
}

#[inline]
fn xor_words(dst: &mut [u64], src: &[u64], n_words: usize, ops: &mut u64) {
    for i in 0..n_words {
        dst[i] ^= src[i];
    }
    *ops += n_words as u64;
}

#[inline]
fn xor_row<const W: usize>(rows: &mut [[u64; W]], dst: usize, src: usize, n_words: usize, ops: &mut u64) {
    if dst == src {
        return;
    }
    if dst < src {
        let (a, b) = rows.split_at_mut(src);
        xor_words(&mut a[dst], &b[0], n_words, ops);
    } else {
        let (a, b) = rows.split_at_mut(dst);
        xor_words(&mut b[0], &a[src], n_words, ops);
    }
}

#[inline]
fn dot_parity(a: &[u64], b: &[u64], n_words: usize, ops: &mut u64) -> u8 {
    let mut acc = 0u32;
    for i in 0..n_words {
        acc ^= (a[i] & b[i]).count_ones();
    }
    *ops += (n_words as u64) * 2;
    (acc & 1) as u8
}

#[inline]
fn first_set_bit(words: &[u64], n_words: usize, ops: &mut u64) -> Option<usize> {
    for (i, &w) in words.iter().enumerate().take(n_words) {
        *ops += 1;
        if w != 0 {
            return Some((i << 6) + (w.trailing_zeros() as usize));
        }
    }
    None
}

// ------------------------------------------------------------------ error & witness types

#[derive(Clone, Debug, PartialEq, Eq)]
enum RepairErr {
    Coded { code: &'static str, detail: String },
}

impl RepairErr {
    fn code(&self) -> &'static str {
        match self {
            RepairErr::Coded { code, .. } => code,
        }
    }
}

fn coded<T>(code: &'static str, detail: impl Into<String>) -> Result<T, RepairErr> {
    Err(RepairErr::Coded {
        code,
        detail: detail.into(),
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Verdict {
    GaugeExact { lambda: [u64; MAX_V_WORDS] },
    GlobalH1 { separator: [u64; MAX_E_WORDS] },
}

impl Verdict {
    fn sector_name(&self) -> &'static str {
        match self {
            Verdict::GaugeExact { .. } => "GAUGE_EXACT",
            Verdict::GlobalH1 { .. } => "GLOBAL_H1_OBSTRUCTION",
        }
    }
}

// ------------------------------------------------------------------ 2-complex board representation

/// Cellular 2-complex over F2 with sparse boundary incidences and packed dense views.
#[derive(Clone, Debug)]
struct ComplexBoard {
    n_v: usize,
    n_e: usize,
    n_f: usize,
    v_words: usize,
    e_words: usize,
    f_words: usize,
    /// `d0_rows[e]` is a vertex bitmask in `F2^{n_v}`.
    d0_rows: Vec<[u64; MAX_V_WORDS]>,
    /// `d1_rows[f]` is an edge bitmask in `F2^{n_e}`.
    d1_rows: Vec<[u64; MAX_E_WORDS]>,
    /// `d1_face_edges[f]` stores the boundary edges of face `f`.
    d1_face_edges: Vec<[usize; 4]>,
    d1_face_deg: Vec<u8>,
    /// `d1_cols[e]` is a face bitmask in `F2^{n_f}`.
    d1_cols: Vec<[u64; MAX_F_WORDS]>,
    /// Faces incident to each edge `e` (coboundary support).
    edge_faces: Vec<[usize; 2]>,
    edge_face_deg: Vec<u8>,
    /// Canonical horizontal homology generator `c_x in ker(D_1)` for initializing H1 states.
    h1_cycle_x: [u64; MAX_E_WORDS],
    /// Canonical vertical homology generator `c_y in ker(D_1)` (`H^1` second basis class on 2-torus).
    h1_cycle_y: [u64; MAX_E_WORDS],
}

impl ComplexBoard {
    /// Builds an oriented `lx x ly` cellular 2-torus (`lx >= 2, ly >= 2`),
    /// giving `n_v = lx*ly`, `n_e = 2*lx*ly`, `n_f = lx*ly`, `b_1 = 2`.
    fn torus(lx: usize, ly: usize) -> Self {
        assert!(lx >= 2 && ly >= 2);
        let n_v = lx * ly;
        let n_e = 2 * n_v;
        let n_f = n_v;
        assert!(n_v <= MAX_V_WORDS * 64);
        assert!(n_e <= MAX_E_WORDS * 64);
        assert!(n_f <= MAX_F_WORDS * 64);

        let v_words = n_v.div_ceil(64);
        let e_words = n_e.div_ceil(64);
        let f_words = n_f.div_ceil(64);

        let vid = |x: usize, y: usize| (y % ly) * lx + (x % lx);
        let h_edge = |x: usize, y: usize| 2 * vid(x, y);
        let v_edge = |x: usize, y: usize| 2 * vid(x, y) + 1;

        let mut d0_rows = vec![[0u64; MAX_V_WORDS]; n_e];
        for y in 0..ly {
            for x in 0..lx {
                let u = vid(x, y);
                let vx = vid((x + 1) % lx, y);
                let he = h_edge(x, y);
                bit_toggle(&mut d0_rows[he], u);
                bit_toggle(&mut d0_rows[he], vx);

                let vy = vid(x, (y + 1) % ly);
                let ve = v_edge(x, y);
                bit_toggle(&mut d0_rows[ve], u);
                bit_toggle(&mut d0_rows[ve], vy);
            }
        }

        let mut d1_rows = vec![[0u64; MAX_E_WORDS]; n_f];
        let mut d1_face_edges = vec![[0usize; 4]; n_f];
        let d1_face_deg = vec![4u8; n_f];
        let mut d1_cols = vec![[0u64; MAX_F_WORDS]; n_e];
        let mut edge_faces = vec![[0usize; 2]; n_e];
        let mut edge_face_deg = vec![0u8; n_e];

        for y in 0..ly {
            for x in 0..lx {
                let f = vid(x, y);
                let edges = [
                    h_edge(x, y),
                    v_edge((x + 1) % lx, y),
                    h_edge(x, (y + 1) % ly),
                    v_edge(x, y),
                ];
                d1_face_edges[f] = edges;
                for &e in &edges {
                    bit_toggle(&mut d1_rows[f], e);
                    bit_toggle(&mut d1_cols[e], f);
                    let deg = edge_face_deg[e] as usize;
                    edge_faces[e][deg] = f;
                    edge_face_deg[e] += 1;
                }
            }
        }

        // Non-trivial cohomology generators `c_x, c_y in ker(D_1) \ im(D_0)`.
        let mut h1_cycle_x = [0u64; MAX_E_WORDS];
        for x in 0..lx {
            bit_toggle(&mut h1_cycle_x, v_edge(x, 0));
        }
        let mut h1_cycle_y = [0u64; MAX_E_WORDS];
        for y in 0..ly {
            bit_toggle(&mut h1_cycle_y, h_edge(0, y));
        }

        Self {
            n_v,
            n_e,
            n_f,
            v_words,
            e_words,
            f_words,
            d0_rows,
            d1_rows,
            d1_face_edges,
            d1_face_deg,
            d1_cols,
            edge_faces,
            edge_face_deg,
            h1_cycle_x,
            h1_cycle_y,
        }
    }

    /// Evaluates the finite 3-edge oriented cycle board (`n_v = 3, n_e = 3, n_f = 0`)
    /// matching `ProjectionObstruction.DualWitness.ZeroGap` / `F2WitnessTrichotomy.loop`.
    fn triangle_loop() -> Self {
        let mut d0_rows = vec![[0u64; MAX_V_WORDS]; 3];
        let d0_edge_verts = [[0, 1], [1, 2], [2, 0]];
        for (e, &[a, b]) in d0_edge_verts.iter().enumerate() {
            bit_toggle(&mut d0_rows[e], a);
            bit_toggle(&mut d0_rows[e], b);
        }
        Self {
            n_v: 3,
            n_e: 3,
            n_f: 0,
            v_words: 1,
            e_words: 1,
            f_words: 1,
            d0_rows,
            d1_rows: Vec::new(),
            d1_face_edges: Vec::new(),
            d1_face_deg: Vec::new(),
            d1_cols: vec![[0u64; MAX_F_WORDS]; 3],
            edge_faces: vec![[0, 0]; 3],
            edge_face_deg: vec![0; 3],
            h1_cycle_x: [0b111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            h1_cycle_y: [0; MAX_E_WORDS],
        }
    }

    fn verify_chain_law(&self, ops: &mut u64) -> Result<(), RepairErr> {
        let mut col = [0u64; MAX_E_WORDS];
        for v in 0..self.n_v {
            for w in col.iter_mut().take(self.e_words) {
                *w = 0;
            }
            for e in 0..self.n_e {
                *ops += 1;
                if bit_get(&self.d0_rows[e], v) == 1 {
                    bit_toggle(&mut col, e);
                }
            }
            for f in 0..self.n_f {
                if dot_parity(&self.d1_rows[f], &col, self.e_words, ops) != 0 {
                    return coded(
                        "BoardInvalidChainLaw",
                        format!("nonzero (D1 * D0)[{f}, {v}]"),
                    );
                }
            }
        }
        Ok(())
    }

    fn syndrome_full(&self, cochain: &[u64; MAX_E_WORDS], ops: &mut u64) -> [u64; MAX_F_WORDS] {
        let mut s_vec = [0u64; MAX_F_WORDS];
        for f in 0..self.n_f {
            if dot_parity(&self.d1_rows[f], cochain, self.e_words, ops) == 1 {
                bit_toggle(&mut s_vec, f);
            }
        }
        s_vec
    }

    fn syndrome_is_zero(&self, s_vec: &[u64; MAX_F_WORDS], ops: &mut u64) -> bool {
        first_set_bit(s_vec, self.f_words, ops).is_none()
    }
}

// ------------------------------------------------------------------ independent witness verifier

fn verify_flat_verdict(
    board: &ComplexBoard,
    a_tilde: &[u64; MAX_E_WORDS],
    verdict: &Verdict,
) -> Result<(), RepairErr> {
    let mut ops = 0u64;
    let s_vec = board.syndrome_full(a_tilde, &mut ops);
    if !board.syndrome_is_zero(&s_vec, &mut ops) {
        return coded("NonFlatResidual", "a_tilde is not in ker(D1)");
    }
    match verdict {
        Verdict::GaugeExact { lambda } => {
            for e in 0..board.n_e {
                let got = dot_parity(&board.d0_rows[e], lambda, board.v_words, &mut ops);
                let exp = bit_get(a_tilde, e);
                if got != exp {
                    return coded(
                        "ForgedGaugeWitness",
                        format!("D0*lambda differs from a_tilde at edge {e}"),
                    );
                }
            }
            Ok(())
        }
        Verdict::GlobalH1 { separator } => {
            let mut d0t_z = [0u64; MAX_V_WORDS];
            for e in 0..board.n_e {
                if bit_get(separator, e) == 1 {
                    xor_words(&mut d0t_z, &board.d0_rows[e], board.v_words, &mut ops);
                }
            }
            if let Some(v) = first_set_bit(&d0t_z, board.v_words, &mut ops) {
                return coded(
                    "ForgedSeparatorNotInKernel",
                    format!("(D0^T * z)[{v}] != 0"),
                );
            }
            if dot_parity(a_tilde, separator, board.e_words, &mut ops) != 1 {
                return coded(
                    "ForgedSeparatorZeroPairing",
                    "<a_tilde, separator> != 1",
                );
            }
            Ok(())
        }
    }
}

// ------------------------------------------------------------------ canonical minimum-weight local repair

#[derive(Clone, Debug)]
struct LocalRepair {
    edges: [usize; 3],
    len: usize,
}

fn sorted_pair(a: usize, b: usize) -> [usize; 3] {
    if a < b {
        [a, b, 0]
    } else {
        [b, a, 0]
    }
}

fn sorted_triple(a: usize, b: usize, c: usize) -> [usize; 3] {
    let mut arr = [a, b, c];
    if arr[0] > arr[1] {
        arr.swap(0, 1);
    }
    if arr[1] > arr[2] {
        arr.swap(1, 2);
    }
    if arr[0] > arr[1] {
        arr.swap(0, 1);
    }
    arr
}

fn search_repair_k(
    board: &ComplexBoard,
    rem: &[u64; MAX_F_WORDS],
    depth_rem: usize,
    picked: &mut [usize; 3],
    picked_len: usize,
    best: &mut Option<[usize; 3]>,
    ops: &mut u64,
) {
    let Some(f_min) = first_set_bit(rem, board.f_words, ops) else {
        return;
    };
    if depth_rem == 0 {
        return;
    }
    let deg = board.d1_face_deg[f_min] as usize;
    for idx in 0..deg {
        let e = board.d1_face_edges[f_min][idx];
        *ops += 1;
        if picked[..picked_len].contains(&e) {
            continue;
        }
        let mut next_rem = *rem;
        xor_words(&mut next_rem, &board.d1_cols[e], board.f_words, ops);
        if depth_rem == 1 {
            if first_set_bit(&next_rem, board.f_words, ops).is_none() {
                let cand = match picked_len {
                    0 => [e, 0, 0],
                    1 => sorted_pair(picked[0], e),
                    2 => sorted_triple(picked[0], picked[1], e),
                    _ => unreachable!(),
                };
                if best.is_none_or(|cur| cand[..=picked_len] < cur[..=picked_len]) {
                    *best = Some(cand);
                }
            }
        } else if first_set_bit(&next_rem, board.f_words, ops).is_some() {
            picked[picked_len] = e;
            search_repair_k(board, &next_rem, depth_rem - 1, picked, picked_len + 1, best, ops);
        }
    }
}

/// Canonical minimum-weight local repair (`wt <= 3`) using syndrome `s'` and `D_1` incidences only.
/// Always selects the lexicographically smallest minimum-weight solution.
fn canonical_min_repair(
    board: &ComplexBoard,
    syndrome: &[u64; MAX_F_WORDS],
    ops: &mut u64,
) -> Result<LocalRepair, RepairErr> {
    if first_set_bit(syndrome, board.f_words, ops).is_none() {
        return Ok(LocalRepair {
            edges: [0, 0, 0],
            len: 0,
        });
    }
    for k in 1..=3usize {
        let mut picked = [0usize; 3];
        let mut best: Option<[usize; 3]> = None;
        search_repair_k(board, syndrome, k, &mut picked, 0, &mut best, ops);
        if let Some(edges) = best {
            return Ok(LocalRepair { edges, len: k });
        }
    }
    coded(
        "LocalRepairExceedsRadius",
        "no edge repair of weight <= 3 neutralizes syndrome",
    )
}

/// Computes exact connected BFS propagation radius in faces around nonzero syndrome faces.
fn measure_syndrome_footprint(board: &ComplexBoard, syndrome: &[u64; MAX_F_WORDS]) -> (usize, usize) {
    let mut active_faces = [0usize; 32];
    let mut af_len = 0usize;
    for f in 0..board.n_f {
        if bit_get(syndrome, f) == 1 {
            if af_len < active_faces.len() {
                active_faces[af_len] = f;
            }
            af_len += 1;
        }
    }
    if af_len == 0 {
        return (0, 0);
    }
    // Dual-graph component hop count within `active_faces`: max BFS radius from first nonzero face.
    let n_active = af_len.min(active_faces.len());
    let mut dist = [usize::MAX; 32];
    let mut queue = [0usize; 32];
    dist[0] = 0;
    queue[0] = 0;
    let mut head = 0usize;
    let mut tail = 1usize;
    let mut max_hops = 0usize;
    while head < tail {
        let idx = queue[head];
        head += 1;
        let f_u = active_faces[idx];
        let deg_u = board.d1_face_deg[f_u] as usize;
        for ei in 0..deg_u {
            let e = board.d1_face_edges[f_u][ei];
            let fdeg = board.edge_face_deg[e] as usize;
            for fi in 0..fdeg {
                let f_nb = board.edge_faces[e][fi];
                if let Some(nb_idx) = active_faces[..n_active].iter().position(|&x| x == f_nb) {
                    if dist[nb_idx] == usize::MAX {
                        dist[nb_idx] = dist[idx] + 1;
                        if dist[nb_idx] > max_hops {
                            max_hops = dist[nb_idx];
                        }
                        queue[tail] = nb_idx;
                        tail += 1;
                    }
                }
            }
        }
    }
    // Unreachable active faces are in separate components (radius at least 1 component step).
    if tail < n_active {
        max_hops = max_hops.max(1);
    }
    (af_len, max_hops)
}

// ------------------------------------------------------------------ Baseline: Scratch Gauss-Jordan

struct ScratchWorkspace {
    left: Vec<[u64; MAX_V_WORDS]>,
    aug: Vec<[u64; MAX_E_WORDS]>,
    rhs: [u64; MAX_E_WORDS],
    pivot_cols: Vec<usize>,
}

impl ScratchWorkspace {
    fn new(max_e: usize, max_v: usize) -> Self {
        Self {
            left: vec![[0u64; MAX_V_WORDS]; max_e],
            aug: vec![[0u64; MAX_E_WORDS]; max_e],
            rhs: [0u64; MAX_E_WORDS],
            pivot_cols: vec![0usize; max_v],
        }
    }

    /// Evaluates `s' = D_1 a'`, repairs locally to `a_tilde`, then executes full RREF Gauss-Jordan
    /// on `[D_0 | a_tilde | I_{n_e}]` with zero heap allocations.
    fn step(
        &mut self,
        board: &ComplexBoard,
        a_prime: &[u64; MAX_E_WORDS],
    ) -> Result<(Verdict, [u64; MAX_E_WORDS], LocalRepair, u64), RepairErr> {
        let mut ops = 0u64;
        let s_prime = board.syndrome_full(a_prime, &mut ops);
        let repair = canonical_min_repair(board, &s_prime, &mut ops)?;

        let mut a_tilde = *a_prime;
        for i in 0..repair.len {
            bit_toggle(&mut a_tilde, repair.edges[i]);
            ops += 1;
        }

        // Load `[D_0 | a_tilde | I_{n_e}]` into preallocated workspace.
        for e in 0..board.n_e {
            for w in 0..board.v_words {
                self.left[e][w] = board.d0_rows[e][w];
            }
            for w in 0..board.e_words {
                self.aug[e][w] = 0;
            }
            bit_toggle(&mut self.aug[e], e);
        }
        self.rhs = a_tilde;
        ops += (board.n_e * (board.v_words + board.e_words)) as u64;

        let mut rank = 0usize;
        for col in 0..board.n_v {
            let mut piv = None;
            for row in rank..board.n_e {
                ops += 1;
                if bit_get(&self.left[row], col) == 1 {
                    piv = Some(row);
                    break;
                }
            }
            let Some(p_row) = piv else { continue };
            if p_row != rank {
                self.left.swap(p_row, rank);
                self.aug.swap(p_row, rank);
                let b_p = bit_get(&self.rhs, p_row);
                let b_r = bit_get(&self.rhs, rank);
                if b_p != b_r {
                    bit_toggle(&mut self.rhs, p_row);
                    bit_toggle(&mut self.rhs, rank);
                }
                ops += 4;
            }
            self.pivot_cols[rank] = col;

            // Sparse-aware Gauss-Jordan: inspect rows `[0..n_e]`, XOR only matching rows.
            for row in 0..board.n_e {
                ops += 1;
                if row == rank || bit_get(&self.left[row], col) == 0 {
                    continue;
                }
                for w in 0..board.v_words {
                    self.left[row][w] ^= self.left[rank][w];
                }
                for w in 0..board.e_words {
                    self.aug[row][w] ^= self.aug[rank][w];
                }
                if bit_get(&self.rhs, rank) == 1 {
                    bit_toggle(&mut self.rhs, row);
                }
                ops += (board.v_words + board.e_words + 1) as u64;
            }
            rank += 1;
        }

        for row in rank..board.n_e {
            ops += 1;
            if bit_get(&self.rhs, row) == 1 {
                return Ok((
                    Verdict::GlobalH1 {
                        separator: self.aug[row],
                    },
                    a_tilde,
                    repair,
                    ops,
                ));
            }
        }

        let mut lambda = [0u64; MAX_V_WORDS];
        for r_idx in 0..rank {
            ops += 1;
            if bit_get(&self.rhs, r_idx) == 1 {
                bit_toggle(&mut lambda, self.pivot_cols[r_idx]);
            }
        }
        Ok((Verdict::GaugeExact { lambda }, a_tilde, repair, ops))
    }
}

// ------------------------------------------------------------------ Candidate: IncrementalDualBasis

#[derive(Clone)]
struct IncrementalDualBasis {
    /// Gauge extractor columns `G(:, e) in F2^{n_v}`, one entry per edge.
    g_cols: Vec<[u64; MAX_V_WORDS]>,
    /// Homology dual basis separators `z^(k) in ker(D_0^T)` (`k < b_1`).
    separators: Vec<[u64; MAX_E_WORDS]>,
    /// Bitmask of which homology separators contain edge `e`.
    edge_h_mask: Vec<u64>,
    b_1: usize,
    setup_word_ops: u64,
    setup_cycles: u64,
    /// Persistent mutable state across steps (`0` allocations per step).
    syndrome: [u64; MAX_F_WORDS],
    lambda_hat: [u64; MAX_V_WORDS],
    h_mask: u64,
}

impl IncrementalDualBasis {
    fn setup(board: &ComplexBoard) -> Result<Self, RepairErr> {
        let mut ops = 0u64;
        let cyc0 = read_cycles();

        board.verify_chain_law(&mut ops)?;

        let mut left = board.d0_rows.clone();
        let mut aug = vec![[0u64; MAX_E_WORDS]; board.n_e];
        for (e, aug_row) in aug.iter_mut().enumerate().take(board.n_e) {
            bit_toggle(aug_row, e);
        }
        let mut pivot_cols = vec![0usize; board.n_v];
        let mut rank = 0usize;

        for col in 0..board.n_v {
            let mut piv = None;
            for (row, left_row) in left.iter().enumerate().take(board.n_e).skip(rank) {
                ops += 1;
                if bit_get(left_row, col) == 1 {
                    piv = Some(row);
                    break;
                }
            }
            let Some(p_row) = piv else { continue };
            if p_row != rank {
                left.swap(p_row, rank);
                aug.swap(p_row, rank);
            }
            pivot_cols[rank] = col;
            for row in 0..board.n_e {
                ops += 1;
                if row == rank || bit_get(&left[row], col) == 0 {
                    continue;
                }
                let piv_left = left[rank];
                for (dst, &src) in left[row].iter_mut().zip(piv_left.iter()).take(board.v_words) {
                    *dst ^= src;
                }
                let piv_aug = aug[rank];
                for (dst, &src) in aug[row].iter_mut().zip(piv_aug.iter()).take(board.e_words) {
                    *dst ^= src;
                }
                ops += (board.v_words + board.e_words) as u64;
            }
            rank += 1;
        }

        // Build gauge extractor column table `G(:, e)`: `bit(pivot_cols[j]) = aug[j][e]`.
        let mut g_cols = vec![[0u64; MAX_V_WORDS]; board.n_e];
        for j in 0..rank {
            let v_p = pivot_cols[j];
            for (e, g_col) in g_cols.iter_mut().enumerate().take(board.n_e) {
                ops += 1;
                if bit_get(&aug[j], e) == 1 {
                    bit_toggle(g_col, v_p);
                }
            }
        }

        // Extract dual homology basis separators spanning `ker(D_0^T) / im(D_1^T)`.
        let mut echelon_rows: Vec<(usize, [u64; MAX_E_WORDS])> = Vec::with_capacity(board.n_e - rank);
        let mut separators: Vec<[u64; MAX_E_WORDS]> = Vec::new();

        let reduce_against_echelon =
            |row_vec: &mut [u64; MAX_E_WORDS], basis: &[(usize, [u64; MAX_E_WORDS])], ops: &mut u64| -> Option<usize> {
                for &(pcol, ref brow) in basis {
                    *ops += 1;
                    if bit_get(row_vec, pcol) == 1 {
                        xor_words(row_vec, brow, board.e_words, ops);
                    }
                }
                first_set_bit(row_vec, board.e_words, ops)
            };

        for f in 0..board.n_f {
            let mut r = board.d1_rows[f];
            if let Some(pcol) = reduce_against_echelon(&mut r, &echelon_rows, &mut ops) {
                echelon_rows.push((pcol, r));
            }
        }

        for &orig_cocycle in aug.iter().take(board.n_e).skip(rank) {
            let mut reduced = orig_cocycle;
            if let Some(pcol) = reduce_against_echelon(&mut reduced, &echelon_rows, &mut ops) {
                echelon_rows.push((pcol, reduced));
                // Keep reduced cocycle (stays in ker(D_0^T) because D_1 rows are in ker(D_0^T)).
                separators.push(reduced);
            }
        }

        assert!(separators.len() <= 64);
        let b_1 = separators.len();
        let mut edge_h_mask = vec![0u64; board.n_e];
        for (k, sep) in separators.iter().enumerate() {
            for (e, mask) in edge_h_mask.iter_mut().enumerate().take(board.n_e) {
                ops += 1;
                if bit_get(sep, e) == 1 {
                    *mask |= 1u64 << k;
                }
            }
        }

        let cyc1 = read_cycles();

        Ok(Self {
            g_cols,
            separators,
            edge_h_mask,
            b_1,
            setup_word_ops: ops,
            setup_cycles: cyc1.saturating_sub(cyc0),
            syndrome: [0u64; MAX_F_WORDS],
            lambda_hat: [0u64; MAX_V_WORDS],
            h_mask: 0,
        })
    }

    fn reset_zero(&mut self) {
        self.syndrome = [0u64; MAX_F_WORDS];
        self.lambda_hat = [0u64; MAX_V_WORDS];
        self.h_mask = 0;
    }

    /// Initializes the incremental accumulator to an explicit flat state `a_0 in ker(D_1)`.
    fn load_flat_state(&mut self, board: &ComplexBoard, a0: &[u64; MAX_E_WORDS]) {
        self.reset_zero();
        let mut ops = 0u64;
        for e in 0..board.n_e {
            if bit_get(a0, e) == 1 {
                xor_words(&mut self.lambda_hat, &self.g_cols[e], board.v_words, &mut ops);
                self.h_mask ^= self.edge_h_mask[e];
            }
        }
    }

    /// Timed incremental step: zero heap allocations, touches ONLY faces incident to `delta_edges`
    /// and updates linear invariants over closed step `delta_edges xor repair`.
    fn step(
        &mut self,
        board: &ComplexBoard,
        delta_edges: &[usize],
    ) -> Result<(Verdict, LocalRepair, u64, usize, usize), RepairErr> {
        let mut ops = 0u64;
        for &e in delta_edges {
            if e >= board.n_e {
                return coded("EdgeIndexOutOfBounds", format!("edge {e} >= {}", board.n_e));
            }
        }
        for &e in delta_edges {
            let fdeg = board.edge_face_deg[e] as usize;
            for fi in 0..fdeg {
                let f = board.edge_faces[e][fi];
                bit_toggle(&mut self.syndrome, f);
                ops += 1;
            }
        }

        let (af_cnt, max_hops) = measure_syndrome_footprint(board, &self.syndrome);
        let repair = match canonical_min_repair(board, &self.syndrome, &mut ops) {
            Ok(r) => r,
            Err(err) => {
                // Roll back delta_edges toggles so a refused step never poisons `self.syndrome`.
                for &e in delta_edges {
                    let fdeg = board.edge_face_deg[e] as usize;
                    for fi in 0..fdeg {
                        let f = board.edge_faces[e][fi];
                        bit_toggle(&mut self.syndrome, f);
                    }
                }
                return Err(err);
            }
        };

        // Toggle repaired faces off to restore `self.syndrome == 0`.
        for i in 0..repair.len {
            let e = repair.edges[i];
            let fdeg = board.edge_face_deg[e] as usize;
            for fi in 0..fdeg {
                let f = board.edge_faces[e][fi];
                bit_toggle(&mut self.syndrome, f);
                ops += 1;
            }
        }

        // Update `(lambda_hat, h_mask)` over closed symmetric difference `delta_edges xor repair`.
        let mut net = [0usize; 6];
        let mut net_len = 0usize;
        let g_cols = &self.g_cols;
        let edge_h_mask = &self.edge_h_mask;
        let lambda_hat = &mut self.lambda_hat;
        let h_mask = &mut self.h_mask;
        let mut push_edge = |e: usize, ops: &mut u64| {
            if let Some(pos) = net[..net_len].iter().position(|&x| x == e) {
                net[pos] = net[net_len - 1];
                net_len -= 1;
            } else {
                if net_len == net.len() {
                    for &prev in &net {
                        xor_words(lambda_hat, &g_cols[prev], board.v_words, ops);
                        *h_mask ^= edge_h_mask[prev];
                        *ops += 1;
                    }
                    net_len = 0;
                }
                net[net_len] = e;
                net_len += 1;
            }
        };
        for &e in delta_edges {
            push_edge(e, &mut ops);
        }
        for i in 0..repair.len {
            push_edge(repair.edges[i], &mut ops);
        }

        for &e in net.iter().take(net_len) {
            xor_words(lambda_hat, &g_cols[e], board.v_words, &mut ops);
            *h_mask ^= edge_h_mask[e];
            ops += 1;
        }

        let verdict = if self.h_mask != 0 {
            let k = self.h_mask.trailing_zeros() as usize;
            Verdict::GlobalH1 {
                separator: self.separators[k],
            }
        } else {
            Verdict::GaugeExact {
                lambda: self.lambda_hat,
            }
        };

        Ok((verdict, repair, ops, af_cnt, max_hops))
    }
}

// ------------------------------------------------------------------ Finding B-5: F2 Woodbury / rank-one D0 basis maintenance

#[derive(Clone)]
struct IncrementalD0Basis {
    n_e: usize,
    n_v: usize,
    v_words: usize,
    e_words: usize,
    d0_rows: Vec<[u64; MAX_V_WORDS]>,
    left: Vec<[u64; MAX_V_WORDS]>,
    aug: Vec<[u64; MAX_E_WORDS]>,
    row_pivot_col: Vec<Option<usize>>,
    col_pivot_row: Vec<Option<usize>>,
    s_rows: Vec<usize>,
    in_s: Vec<bool>,
    new_pivots: Vec<(usize, usize)>,
}

impl IncrementalD0Basis {
    fn setup_from_d0(n_e: usize, n_v: usize, d0_rows: &[[u64; MAX_V_WORDS]]) -> Self {
        assert_eq!(d0_rows.len(), n_e, "d0_rows.len() must equal n_e");
        assert!(n_v <= MAX_V_WORDS * 64, "n_v exceeds MAX_V_WORDS * 64");
        assert!(n_e <= MAX_E_WORDS * 64, "n_e exceeds MAX_E_WORDS * 64");
        let v_words = n_v.div_ceil(64);
        let e_words = n_e.div_ceil(64);
        let mut left = d0_rows.to_vec();
        let mut aug = vec![[0u64; MAX_E_WORDS]; n_e];
        for (e, aug_row) in aug.iter_mut().enumerate().take(n_e) {
            bit_toggle(aug_row, e);
        }
        let mut row_pivot_col = vec![None; n_e];
        let mut col_pivot_row = vec![None; n_v];
        let mut rank = 0usize;

        for (col, col_slot) in col_pivot_row.iter_mut().enumerate().take(n_v) {
            let mut piv = None;
            for (row, left_row) in left.iter().enumerate().take(n_e).skip(rank) {
                if bit_get(left_row, col) == 1 {
                    piv = Some(row);
                    break;
                }
            }
            let Some(p_row) = piv else { continue };
            if p_row != rank {
                left.swap(p_row, rank);
                aug.swap(p_row, rank);
            }
            row_pivot_col[rank] = Some(col);
            *col_slot = Some(rank);
            for row in 0..n_e {
                if row == rank || bit_get(&left[row], col) == 0 {
                    continue;
                }
                let piv_left = left[rank];
                for (dst, &src) in left[row].iter_mut().zip(piv_left.iter()).take(v_words) {
                    *dst ^= src;
                }
                let piv_aug = aug[rank];
                for (dst, &src) in aug[row].iter_mut().zip(piv_aug.iter()).take(e_words) {
                    *dst ^= src;
                }
            }
            rank += 1;
        }

        Self {
            n_e,
            n_v,
            v_words,
            e_words,
            d0_rows: d0_rows.to_vec(),
            left,
            aug,
            row_pivot_col,
            col_pivot_row,
            s_rows: Vec::with_capacity(n_e),
            in_s: vec![false; n_e],
            new_pivots: Vec::with_capacity(n_v),
        }
    }

    fn rank(&self) -> usize {
        self.row_pivot_col.iter().filter(|p| p.is_some()).count()
    }

    /// Rank-one row update `D0_new[e0] := new_row` using `L_new = U D0_old + (U[:, e0]) delta_row^T`.
    /// Zero heap allocations after `setup_from_d0`.
    fn update_row(
        &mut self,
        e0: usize,
        new_row: [u64; MAX_V_WORDS],
        ops: &mut u64,
    ) -> Result<(), RepairErr> {
        if e0 >= self.n_e {
            return coded(
                "RowIndexOutOfBounds",
                format!("d0 row index {e0} >= {}", self.n_e),
            );
        }
        for (w, &word) in new_row.iter().enumerate() {
            let valid_mask = if w * 64 >= self.n_v {
                0u64
            } else if (w + 1) * 64 <= self.n_v {
                u64::MAX
            } else {
                (1u64 << (self.n_v - w * 64)) - 1
            };
            let extra = word & !valid_mask;
            if extra != 0 {
                let bad_q = w * 64 + extra.trailing_zeros() as usize;
                return coded(
                    "VertexBitOutOfBounds",
                    format!("d0 vertex index {bad_q} >= {}", self.n_v),
                );
            }
        }
        let mut delta = [0u64; MAX_V_WORDS];
        let mut nonzero = false;
        for w in 0..self.v_words {
            delta[w] = self.d0_rows[e0][w] ^ new_row[w];
            if delta[w] != 0 {
                nonzero = true;
            }
            *ops += 1;
        }
        if !nonzero {
            return Ok(());
        }
        self.d0_rows[e0] = new_row;

        self.s_rows.clear();
        for r in 0..self.n_e {
            *ops += 1;
            if bit_get(&self.aug[r], e0) == 1 {
                self.in_s[r] = true;
                self.s_rows.push(r);
            } else {
                self.in_s[r] = false;
            }
        }

        // Step 1: apply rank-1 perturbation delta to L on rows in S (preserving L = U * D0_new).
        for &r in &self.s_rows {
            xor_words(&mut self.left[r], &delta, self.v_words, ops);
        }

        // Step 2: eliminate untouched pivot columns (pivot row not in S) from all rows in S.
        for (w, &delta_w) in delta.iter().enumerate().take(self.v_words) {
            let mut mask = delta_w;
            while mask != 0 {
                let tz = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                let p = w * 64 + tz;
                if p >= self.n_v {
                    break;
                }
                if let Some(r_p) = self.col_pivot_row[p] {
                    if !self.in_s[r_p] {
                        for &r in &self.s_rows {
                            xor_row(&mut self.left, r, r_p, self.v_words, ops);
                            xor_row(&mut self.aug, r, r_p, self.e_words, ops);
                        }
                    }
                }
            }
        }

        // Step 3: release former pivots owned by rows in S.
        let mut old_s_pivot_bits = [0u64; MAX_V_WORDS];
        for &r in &self.s_rows {
            if let Some(p) = self.row_pivot_col[r].take() {
                self.col_pivot_row[p] = None;
                bit_toggle(&mut old_s_pivot_bits, p);
            }
        }

        // Step 4: local Gauss-Jordan across S rows only.
        self.new_pivots.clear();
        for idx in 0..self.s_rows.len() {
            let r = self.s_rows[idx];
            if let Some(q) = first_set_bit(&self.left[r], self.v_words, ops) {
                for &r2 in &self.s_rows {
                    *ops += 1;
                    if r2 != r && bit_get(&self.left[r2], q) == 1 {
                        xor_row(&mut self.left, r2, r, self.v_words, ops);
                        xor_row(&mut self.aug, r2, r, self.e_words, ops);
                    }
                }
                self.row_pivot_col[r] = Some(q);
                self.col_pivot_row[q] = Some(r);
                if bit_get(&old_s_pivot_bits, q) == 0 {
                    self.new_pivots.push((q, r));
                }
            }
        }

        // Step 5: clear any newly created pivot column(s) q outside S.
        for &(q, r_piv) in &self.new_pivots {
            for r_out in 0..self.n_e {
                *ops += 1;
                if !self.in_s[r_out] && bit_get(&self.left[r_out], q) == 1 {
                    xor_row(&mut self.left, r_out, r_piv, self.v_words, ops);
                    xor_row(&mut self.aug, r_out, r_piv, self.e_words, ops);
                }
            }
        }

        Ok(())
    }

    fn verify_rref_invariant(&self) -> Result<(), RepairErr> {
        let mut seen_pivots = vec![false; self.n_v];
        for r in 0..self.n_e {
            // Exact factor identity: left[r] == aug[r] * d0_rows.
            let mut prod = [0u64; MAX_V_WORDS];
            for e in 0..self.n_e {
                if bit_get(&self.aug[r], e) == 1 {
                    for (dst, &src) in prod.iter_mut().zip(self.d0_rows[e].iter()).take(self.v_words) {
                        *dst ^= src;
                    }
                }
            }
            if prod[..self.v_words] != self.left[r][..self.v_words] {
                return coded("RrefFactorMismatch", format!("row {r}: L != U*D0"));
            }
            match self.row_pivot_col[r] {
                Some(p) => {
                    if p >= self.n_v || bit_get(&self.left[r], p) != 1 || seen_pivots[p] {
                        return coded("RrefPivotInvalid", format!("row {r} pivot {p}"));
                    }
                    if self.col_pivot_row[p] != Some(r) {
                        return coded("RrefColPivotMismatch", format!("col {p} != row {r}"));
                    }
                    seen_pivots[p] = true;
                    for r2 in 0..self.n_e {
                        if r2 != r && bit_get(&self.left[r2], p) != 0 {
                            return coded("RrefPivotColUnclean", format!("pivot {p} nonzero at {r2}"));
                        }
                    }
                }
                None => {
                    for w in 0..self.v_words {
                        if self.left[r][w] != 0 {
                            return coded("RrefZeroRowNonzero", format!("row {r} expected zero"));
                        }
                    }
                }
            }
        }
        for c in 0..self.n_v {
            if let Some(r) = self.col_pivot_row[c] {
                if self.row_pivot_col[r] != Some(c) {
                    return coded("RrefInversePivotMismatch", format!("col {c} -> row {r}"));
                }
            }
        }
        Ok(())
    }

    fn solve_or_separate(&self, a: &[u64; MAX_E_WORDS]) -> Verdict {
        let mut dummy_ops = 0u64;
        self.solve_or_separate_counted(a, &mut dummy_ops)
    }

    fn solve_or_separate_counted(&self, a: &[u64; MAX_E_WORDS], ops: &mut u64) -> Verdict {
        for r in 0..self.n_e {
            *ops += 1;
            if self.row_pivot_col[r].is_none()
                && dot_parity(&self.aug[r], a, self.e_words, ops) == 1
            {
                return Verdict::GlobalH1 {
                    separator: self.aug[r],
                };
            }
        }
        let mut lambda = [0u64; MAX_V_WORDS];
        for r in 0..self.n_e {
            *ops += 1;
            if let Some(p) = self.row_pivot_col[r] {
                if dot_parity(&self.aug[r], a, self.e_words, ops) == 1 {
                    bit_toggle(&mut lambda, p);
                }
            }
        }
        Verdict::GaugeExact { lambda }
    }
}

fn scratch_d0_rref(
    n_e: usize,
    n_v: usize,
    d0_rows: &[[u64; MAX_V_WORDS]],
) -> (IncrementalD0Basis, u64) {
    let v_words = n_v.div_ceil(64);
    let e_words = n_e.div_ceil(64);
    let mut ops = (n_e * (v_words + e_words)) as u64;
    let mut left = d0_rows.to_vec();
    let mut aug = vec![[0u64; MAX_E_WORDS]; n_e];
    for (e, aug_row) in aug.iter_mut().enumerate().take(n_e) {
        bit_toggle(aug_row, e);
    }
    let mut row_pivot_col = vec![None; n_e];
    let mut col_pivot_row = vec![None; n_v];
    let mut rank = 0usize;
    for (col, col_slot) in col_pivot_row.iter_mut().enumerate().take(n_v) {
        let mut piv = None;
        for (row, left_row) in left.iter().enumerate().take(n_e).skip(rank) {
            ops += 1;
            if bit_get(left_row, col) == 1 {
                piv = Some(row);
                break;
            }
        }
        let Some(p_row) = piv else { continue };
        if p_row != rank {
            left.swap(p_row, rank);
            aug.swap(p_row, rank);
            ops += 2;
        }
        row_pivot_col[rank] = Some(col);
        *col_slot = Some(rank);
        for row in 0..n_e {
            ops += 1;
            if row == rank || bit_get(&left[row], col) == 0 {
                continue;
            }
            xor_row(&mut left, row, rank, v_words, &mut ops);
            xor_row(&mut aug, row, rank, e_words, &mut ops);
        }
        rank += 1;
    }
    (
        IncrementalD0Basis {
            n_e,
            n_v,
            v_words,
            e_words,
            d0_rows: d0_rows.to_vec(),
            left,
            aug,
            row_pivot_col,
            col_pivot_row,
            s_rows: Vec::with_capacity(n_e),
            in_s: vec![false; n_e],
            new_pivots: Vec::with_capacity(n_v),
        },
        ops,
    )
}

struct WoodburyRowMetrics {
    n_edges: usize,
    n_vertices: usize,
    updates: usize,
    inc_word_ops_total: u64,
    scratch_word_ops_total: u64,
    inc_alloc_calls: u64,
    inc_alloc_bytes: u64,
    rref_failures: usize,
    solve_mismatches: usize,
}

impl WoodburyRowMetrics {
    fn ratio_bps(&self) -> u64 {
        if self.scratch_word_ops_total == 0 {
            return 10_000;
        }
        (self.inc_word_ops_total.saturating_mul(10_000) + self.scratch_word_ops_total / 2)
            / self.scratch_word_ops_total
    }

    fn to_json(&self) -> J {
        obj(vec![
            ("n_edges", J::Int(self.n_edges as i64)),
            ("n_vertices", J::Int(self.n_vertices as i64)),
            ("updates", J::Int(self.updates as i64)),
            ("inc_word_ops_total", J::Int(self.inc_word_ops_total as i64)),
            ("scratch_word_ops_total", J::Int(self.scratch_word_ops_total as i64)),
            ("ratio_bps", J::Int(self.ratio_bps() as i64)),
            ("passes_20pct_gate", J::Bool(self.ratio_bps() < 2000)),
            ("inc_alloc_calls", J::Int(self.inc_alloc_calls as i64)),
            ("inc_alloc_bytes", J::Int(self.inc_alloc_bytes as i64)),
            ("rref_failures", J::Int(self.rref_failures as i64)),
            ("solve_mismatches", J::Int(self.solve_mismatches as i64)),
        ])
    }
}

fn run_woodbury_d0_grid(quick: bool) -> Result<Vec<WoodburyRowMetrics>, RepairErr> {
    let dims: &[(usize, usize)] = if quick {
        &[(4, 2), (4, 4), (8, 4), (8, 8)]
    } else {
        &[(4, 2), (4, 4), (8, 4), (8, 8), (16, 8), (16, 16)]
    };
    let updates_per_size = if quick { 8 } else { 24 };
    let mut out = Vec::with_capacity(dims.len());
    let mut rng = SplitMix64(0xA5A5_5A5A_1234_5678);

    for &(lx, ly) in dims {
        let board = ComplexBoard::torus(lx, ly);
        let mut inc = IncrementalD0Basis::setup_from_d0(board.n_e, board.n_v, &board.d0_rows);
        let mut current_d0 = board.d0_rows.clone();
        let mut inc_ops_tot = 0u64;
        let mut scr_ops_tot = 0u64;
        let mut alloc_calls_tot = 0u64;
        let mut alloc_bytes_tot = 0u64;
        let mut rref_failures = 0usize;
        let mut solve_mismatches = 0usize;

        for _ in 0..updates_per_size {
            let e0 = rng.next_usize(board.n_e);
            let mut new_row = current_d0[e0];
            let v1 = rng.next_usize(board.n_v);
            bit_toggle(&mut new_row, v1);
            if rng.next_u64() & 1 == 1 {
                let v2 = rng.next_usize(board.n_v);
                bit_toggle(&mut new_row, v2);
            }
            current_d0[e0] = new_row;

            let mut step_ops = 0u64;
            let (res, calls, bytes) = with_alloc_counter(|| inc.update_row(e0, new_row, &mut step_ops));
            res?;
            inc_ops_tot += step_ops;
            alloc_calls_tot += calls;
            alloc_bytes_tot += bytes;

            if inc.verify_rref_invariant().is_err() {
                rref_failures += 1;
            }

            let (scr, sc_ops) = scratch_d0_rref(board.n_e, board.n_v, &current_d0);
            scr_ops_tot += sc_ops;
            if inc.rank() != scr.rank() {
                solve_mismatches += 1;
            }

            // Test `solve_or_separate` on both a random target vector `a` and a constructed coboundary.
            let mut rand_a = [0u64; MAX_E_WORDS];
            let mut rand_l = [0u64; MAX_V_WORDS];
            for _ in 0..3 {
                bit_toggle(&mut rand_a, rng.next_usize(board.n_e));
                bit_toggle(&mut rand_l, rng.next_usize(board.n_v));
            }
            let mut exact_a = [0u64; MAX_E_WORDS];
            for (e, d0_row) in current_d0.iter().enumerate().take(board.n_e) {
                let mut d = 0u8;
                for w in 0..board.v_words {
                    d ^= ((d0_row[w] & rand_l[w]).count_ones() & 1) as u8;
                }
                if d == 1 {
                    bit_toggle(&mut exact_a, e);
                }
            }
            for test_a in [rand_a, exact_a] {
                let iv = inc.solve_or_separate(&test_a);
                let sv = scr.solve_or_separate(&test_a);
                if iv.sector_name() != sv.sector_name() {
                    solve_mismatches += 1;
                }
                // Verify witness directly against `current_d0`.
                match iv {
                    Verdict::GaugeExact { lambda } => {
                        for (e, d0_row) in current_d0.iter().enumerate().take(board.n_e) {
                            let mut d = 0u8;
                            for w in 0..board.v_words {
                                d ^= ((d0_row[w] & lambda[w]).count_ones() & 1) as u8;
                            }
                            if d != bit_get(&test_a, e) {
                                solve_mismatches += 1;
                                break;
                            }
                        }
                    }
                    Verdict::GlobalH1 { separator } => {
                        for v in 0..board.n_v {
                            let mut d = 0u8;
                            for (e, d0_row) in current_d0.iter().enumerate().take(board.n_e) {
                                if bit_get(&separator, e) == 1 && bit_get(d0_row, v) == 1 {
                                    d ^= 1;
                                }
                            }
                            if d != 0 {
                                solve_mismatches += 1;
                                break;
                            }
                        }
                        let mut p_ops = 0u64;
                        if dot_parity(&test_a, &separator, board.n_e.div_ceil(64), &mut p_ops) != 1 {
                            solve_mismatches += 1;
                        }
                    }
                }
            }
        }

        out.push(WoodburyRowMetrics {
            n_edges: board.n_e,
            n_vertices: board.n_v,
            updates: updates_per_size,
            inc_word_ops_total: inc_ops_tot,
            scratch_word_ops_total: scr_ops_tot,
            inc_alloc_calls: alloc_calls_tot,
            inc_alloc_bytes: alloc_bytes_tot,
            rref_failures,
            solve_mismatches,
        });
    }

    Ok(out)
}

// ------------------------------------------------------------------ deterministic PRNG & trials

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() % (bound as u64)) as usize
    }
}

fn sample_localized_perturbation(
    lx: usize,
    ly: usize,
    w: usize,
    rng: &mut SplitMix64,
    out: &mut [usize; 3],
) {
    let vid = |x: usize, y: usize| (y % ly) * lx + (x % lx);
    let h_edge = |x: usize, y: usize| 2 * vid(x, y);
    let v_edge = |x: usize, y: usize| 2 * vid(x, y) + 1;

    let ax = rng.next_usize(lx);
    let ay = rng.next_usize(ly);
    // Localized cluster around vertex `(ax, ay)` or short chain across adjacent plaquettes.
    let mut picked = [0usize; 3];
    let mut count = 0usize;
    while count < w {
        let cand = match rng.next_usize(6) {
            0 => h_edge(ax, ay),
            1 => v_edge(ax, ay),
            2 => h_edge((ax + lx - 1) % lx, ay),
            3 => v_edge(ax, (ay + ly - 1) % ly),
            4 => h_edge((ax + 1) % lx, ay),
            _ => v_edge((ax + 1) % lx, ay),
        };
        if !picked[..count].contains(&cand) {
            picked[count] = cand;
            count += 1;
        }
    }
    *out = picked;
}

// ------------------------------------------------------------------ grid schedule & row aggregation

struct GridConfig {
    n_edges: usize,
    lx: usize,
    ly: usize,
    trials_per_w: [usize; 3],
}

const DEFAULT_SCHEDULE: [GridConfig; 8] = [
    GridConfig { n_edges: 16, lx: 2, ly: 4, trials_per_w: [900, 900, 900] },
    GridConfig { n_edges: 32, lx: 4, ly: 4, trials_per_w: [800, 800, 800] },
    GridConfig { n_edges: 64, lx: 4, ly: 8, trials_per_w: [600, 600, 600] },
    GridConfig { n_edges: 128, lx: 8, ly: 8, trials_per_w: [450, 450, 450] },
    GridConfig { n_edges: 256, lx: 8, ly: 16, trials_per_w: [300, 300, 300] },
    GridConfig { n_edges: 512, lx: 16, ly: 16, trials_per_w: [170, 170, 170] },
    GridConfig { n_edges: 1024, lx: 16, ly: 32, trials_per_w: [80, 80, 80] },
    GridConfig { n_edges: 2048, lx: 32, ly: 32, trials_per_w: [34, 33, 33] },
];

struct RowMetrics {
    n_edges: usize,
    n_vertices: usize,
    n_faces: usize,
    w: usize,
    trials: usize,
    setup_word_ops: u64,
    setup_cycles: u64,
    inc_word_ops_total: u64,
    scratch_word_ops_total: u64,
    inc_cycles_total: u64,
    scratch_cycles_total: u64,
    inc_alloc_calls: u64,
    inc_alloc_bytes: u64,
    max_syndrome_faces: usize,
    max_syndrome_radius: usize,
    gauge_exact_count: usize,
    global_h1_count: usize,
    verdict_mismatches: usize,
    witness_failures: usize,
}

impl RowMetrics {
    fn steady_ratio_bps(&self) -> u64 {
        if self.scratch_word_ops_total == 0 {
            return 10_000;
        }
        (self.inc_word_ops_total.saturating_mul(10_000) + self.scratch_word_ops_total / 2)
            / self.scratch_word_ops_total
    }

    fn amortized_total_word_ops(&self) -> u64 {
        self.setup_word_ops.saturating_add(self.inc_word_ops_total)
    }

    fn amortized_ratio_bps(&self) -> u64 {
        if self.scratch_word_ops_total == 0 {
            return 10_000;
        }
        (self.amortized_total_word_ops().saturating_mul(10_000)
            + self.scratch_word_ops_total / 2)
            / self.scratch_word_ops_total
    }

    fn breakeven_20pct_queries(&self) -> Option<u64> {
        // Seek smallest integer K >= 1 such that:
        //   5 * (setup + K * mean_inc) < K * mean_scratch
        // Equivalently (scaling by `trials` to preserve exact integer arithmetic):
        //   5 * setup * trials < K * (scratch_total - 5 * inc_total)
        let lhs = 5u128
            .saturating_mul(self.setup_word_ops as u128)
            .saturating_mul(self.trials as u128);
        let inc5 = 5u128.saturating_mul(self.inc_word_ops_total as u128);
        let scratch = self.scratch_word_ops_total as u128;
        if scratch <= inc5 {
            return None;
        }
        let gap = scratch - inc5;
        Some(((lhs / gap) + 1) as u64)
    }

    fn to_json(&self) -> J {
        let be = match self.breakeven_20pct_queries() {
            Some(k) => J::Int(k as i64),
            None => J::Null,
        };
        obj(vec![
            ("n_edges", J::Int(self.n_edges as i64)),
            ("n_vertices", J::Int(self.n_vertices as i64)),
            ("n_faces", J::Int(self.n_faces as i64)),
            ("w", J::Int(self.w as i64)),
            ("trials", J::Int(self.trials as i64)),
            ("setup_word_ops", J::Int(self.setup_word_ops as i64)),
            ("setup_cycles", J::Int(self.setup_cycles as i64)),
            ("inc_step_word_ops_total", J::Int(self.inc_word_ops_total as i64)),
            ("scratch_step_word_ops_total", J::Int(self.scratch_word_ops_total as i64)),
            ("inc_step_word_ops_mean", J::Int((self.inc_word_ops_total / (self.trials as u64)) as i64)),
            ("scratch_step_word_ops_mean", J::Int((self.scratch_word_ops_total / (self.trials as u64)) as i64)),
            ("inc_step_cycles_total", J::Int(self.inc_cycles_total as i64)),
            ("scratch_step_cycles_total", J::Int(self.scratch_cycles_total as i64)),
            ("steady_ratio_bps", J::Int(self.steady_ratio_bps() as i64)),
            ("amortized_ratio_bps", J::Int(self.amortized_ratio_bps() as i64)),
            ("passes_steady_20pct_gate", J::Bool(self.steady_ratio_bps() < 2000)),
            ("passes_amortized_20pct_gate", J::Bool(self.amortized_ratio_bps() < 2000)),
            ("breakeven_20pct_queries", be),
            ("inc_alloc_calls", J::Int(self.inc_alloc_calls as i64)),
            ("inc_alloc_bytes", J::Int(self.inc_alloc_bytes as i64)),
            ("max_syndrome_faces", J::Int(self.max_syndrome_faces as i64)),
            ("max_syndrome_radius", J::Int(self.max_syndrome_radius as i64)),
            ("gauge_exact_count", J::Int(self.gauge_exact_count as i64)),
            ("global_h1_count", J::Int(self.global_h1_count as i64)),
            ("verdict_mismatches", J::Int(self.verdict_mismatches as i64)),
            ("witness_failures", J::Int(self.witness_failures as i64)),
        ])
    }
}

fn run_grid_row(
    cfg: &GridConfig,
    board: &ComplexBoard,
    base_inc: &IncrementalDualBasis,
    w: usize,
    trials: usize,
    rng_seed: u64,
) -> Result<RowMetrics, RepairErr> {
    assert_eq!(board.n_e, cfg.n_edges);
    let mut inc = base_inc.clone();
    assert_eq!(inc.b_1, 2);
    let mut scratch = ScratchWorkspace::new(board.n_e, board.n_v);
    let mut rng = SplitMix64(rng_seed);

    let mut a_curr = [0u64; MAX_E_WORDS];
    inc.reset_zero();

    let first_half = trials / 2;
    let mut inc_word_ops_total = 0u64;
    let mut scratch_word_ops_total = 0u64;
    let mut inc_cycles_total = 0u64;
    let mut scratch_cycles_total = 0u64;
    let mut inc_alloc_calls = 0u64;
    let mut inc_alloc_bytes = 0u64;
    let mut max_syndrome_faces = 0usize;
    let mut max_syndrome_radius = 0usize;
    let mut gauge_exact_count = 0usize;
    let mut global_h1_count = 0usize;
    let mut verdict_mismatches = 0usize;
    let mut witness_failures = 0usize;

    let mut pert_buf = [0usize; 3];

    for t in 0..trials {
        if t == first_half {
            // Switch second half to non-trivial homology baseline `h1_cycle_x` so both
            // GAUGE_EXACT and GLOBAL_H1_OBSTRUCTION sectors are exercised at every N.
            a_curr = board.h1_cycle_x;
            inc.load_flat_state(board, &a_curr);
        }

        sample_localized_perturbation(cfg.lx, cfg.ly, w, &mut rng, &mut pert_buf);
        let delta = &pert_buf[..w];

        let mut a_prime = a_curr;
        for &e in delta {
            bit_toggle(&mut a_prime, e);
        }

        // 1. Timed zero-allocation Incremental step
        let ((inc_res, c_inc_delta), ac, ab) = with_alloc_counter(|| {
            let c0 = read_cycles();
            let res = inc.step(board, delta);
            let c1 = read_cycles();
            (res, c1.saturating_sub(c0))
        });
        inc_alloc_calls += ac;
        inc_alloc_bytes += ab;
        inc_cycles_total += c_inc_delta;

        let (inc_verdict, inc_repair, inc_ops, af_cnt, max_hops) = inc_res?;
        inc_word_ops_total += inc_ops;
        max_syndrome_faces = max_syndrome_faces.max(af_cnt);
        max_syndrome_radius = max_syndrome_radius.max(max_hops);

        // 2. Timed Scratch Gauss-Jordan step
        let c0_s = read_cycles();
        let (sc_verdict, sc_a_tilde, sc_repair, sc_ops) = scratch.step(board, &a_prime)?;
        let c1_s = read_cycles();
        scratch_cycles_total += c1_s.saturating_sub(c0_s);
        scratch_word_ops_total += sc_ops;

        // 3. Untimed oracle verification on both witnesses and sector equality
        let mut inc_a_tilde = a_prime;
        for i in 0..inc_repair.len {
            bit_toggle(&mut inc_a_tilde, inc_repair.edges[i]);
        }

        if inc_a_tilde != sc_a_tilde || inc_repair.len != sc_repair.len {
            verdict_mismatches += 1;
        }
        if inc_verdict.sector_name() != sc_verdict.sector_name() {
            verdict_mismatches += 1;
        }
        if verify_flat_verdict(board, &inc_a_tilde, &inc_verdict).is_err() {
            witness_failures += 1;
        }
        if verify_flat_verdict(board, &sc_a_tilde, &sc_verdict).is_err() {
            witness_failures += 1;
        }

        match inc_verdict {
            Verdict::GaugeExact { .. } => gauge_exact_count += 1,
            Verdict::GlobalH1 { .. } => global_h1_count += 1,
        }

        a_curr = inc_a_tilde;
    }

    Ok(RowMetrics {
        n_edges: board.n_e,
        n_vertices: board.n_v,
        n_faces: board.n_f,
        w,
        trials,
        setup_word_ops: inc.setup_word_ops,
        setup_cycles: inc.setup_cycles,
        inc_word_ops_total,
        scratch_word_ops_total,
        inc_cycles_total,
        scratch_cycles_total,
        inc_alloc_calls,
        inc_alloc_bytes,
        max_syndrome_faces,
        max_syndrome_radius,
        gauge_exact_count,
        global_h1_count,
        verdict_mismatches,
        witness_failures,
    })
}

// ------------------------------------------------------------------ adversarial & falsification controls

struct ControlResult {
    name: &'static str,
    expect_code: &'static str,
    ok: bool,
    detail: String,
}

impl ControlResult {
    fn to_json(&self) -> J {
        obj(vec![
            ("name", s(self.name)),
            ("expect_code", s(self.expect_code)),
            ("ok", J::Bool(self.ok)),
            ("detail", s(&self.detail)),
        ])
    }
}

fn check_refusal(
    name: &'static str,
    expect_code: &'static str,
    res: Result<(), RepairErr>,
) -> ControlResult {
    match res {
        Ok(()) => ControlResult {
            name,
            expect_code,
            ok: false,
            detail: "NOT refused".to_string(),
        },
        Err(e) => {
            let got = e.code();
            ControlResult {
                name,
                expect_code,
                ok: got == expect_code,
                detail: format!("refused with {got}"),
            }
        }
    }
}

fn run_adversarial_controls(rows: &[RowMetrics]) -> Vec<ControlResult> {
    let mut out = Vec::new();
    let torus16 = ComplexBoard::torus(2, 4);

    // 1. Corrupt D1 entry breaks chain law.
    let mut broken_board = torus16.clone();
    bit_toggle(&mut broken_board.d1_rows[0], 0);
    out.push(check_refusal(
        "refusal:board_invalid_chain_law",
        "BoardInvalidChainLaw",
        IncrementalDualBasis::setup(&broken_board).map(|_| ()),
    ));

    // 2. Out-of-bounds edge perturbation refused.
    let mut inc = IncrementalDualBasis::setup(&torus16).unwrap();
    out.push(check_refusal(
        "refusal:edge_out_of_bounds",
        "EdgeIndexOutOfBounds",
        inc.step(&torus16, &[torus16.n_e]).map(|_| ()),
    ));

    // 3. Forged gauge witness refused.
    let zero_state = [0u64; MAX_E_WORDS];
    let mut forged_lambda = [0u64; MAX_V_WORDS];
    bit_toggle(&mut forged_lambda, 0);
    out.push(check_refusal(
        "refusal:forged_gauge_witness",
        "ForgedGaugeWitness",
        verify_flat_verdict(
            &torus16,
            &zero_state,
            &Verdict::GaugeExact {
                lambda: forged_lambda,
            },
        ),
    ));

    // 4. Forged separator outside ker(D0^T) refused.
    let mut bad_sep = [0u64; MAX_E_WORDS];
    bit_toggle(&mut bad_sep, 0);
    out.push(check_refusal(
        "refusal:forged_separator_not_cocycle",
        "ForgedSeparatorNotInKernel",
        verify_flat_verdict(&torus16, &torus16.h1_cycle_x, &Verdict::GlobalH1 { separator: bad_sep }),
    ));

    // 5. Valid cocycle with zero pairing on target refused.
    let z0 = inc.separators[0];
    out.push(check_refusal(
        "refusal:forged_separator_zero_pairing",
        "ForgedSeparatorZeroPairing",
        verify_flat_verdict(&torus16, &zero_state, &Verdict::GlobalH1 { separator: z0 }),
    ));

    // 6. Disjoint weight-4 perturbation on large torus exceeds local w <= 3 repair radius.
    let torus128 = ComplexBoard::torus(8, 8);
    let mut inc128 = IncrementalDualBasis::setup(&torus128).unwrap();
    let res4 = inc128.step(&torus128, &[0, 6, 40, 46]).map(|_| ());
    out.push(check_refusal(
        "refusal:local_repair_exceeds_radius",
        "LocalRepairExceedsRadius",
        res4,
    ));

    // 7. Single-shot (K = 1) unamortized preprocessing fails < 20% gate across all inspected grids.
    let all_k1_above_100pct = !rows.is_empty()
        && rows.iter().all(|r| {
            let mean_inc = r.inc_word_ops_total / (r.trials as u64);
            let mean_scr = r.scratch_word_ops_total / (r.trials as u64);
            r.setup_word_ops + mean_inc > mean_scr
        });
    out.push(ControlResult {
        name: "falsification:single_shot_unamortized_k1",
        expect_code: "SingleShotExceedsScratch",
        ok: all_k1_above_100pct,
        detail: if all_k1_above_100pct {
            "setup + inc_step exceeds scratch_step at K=1 across all grid configs".to_string()
        } else {
            "unexpected single-shot win".to_string()
        },
    });

    // 8. Finding B-5: changing edge incidence in D0 invalidates static triangle cocycle z = [1, 1, 1].
    let mut tri = ComplexBoard::triangle_loop();
    let static_z = tri.h1_cycle_x;
    let valid_before = verify_flat_verdict(&tri, &tri.h1_cycle_x, &Verdict::GlobalH1 { separator: static_z }).is_ok();
    // Flip edge 0 endpoint in D0.
    bit_toggle(&mut tri.d0_rows[0], 2);
    let after = verify_flat_verdict(&tri, &tri.h1_cycle_x, &Verdict::GlobalH1 { separator: static_z });
    let invalidated = valid_before && matches!(after, Err(RepairErr::Coded { code: "ForgedSeparatorNotInKernel", .. }));
    out.push(ControlResult {
        name: "falsification:finding_b5_static_witness_mutation",
        expect_code: "ForgedSeparatorNotInKernel",
        ok: invalidated,
        detail: if invalidated {
            "edge mutation invalidated static witness z=[1,1,1]".to_string()
        } else {
            "mutation was not detected".to_string()
        },
    });

    // 9. Finding B-5 positive repair + refusal: incremental rank-one D0 update matches scratch RREF.
    let tri0 = ComplexBoard::triangle_loop();
    let mut tri_d0_inc = IncrementalD0Basis::setup_from_d0(tri0.n_e, tri0.n_v, &tri0.d0_rows);
    let mut dummy_ops = 0u64;
    let oob_res = tri_d0_inc.update_row(tri0.n_e, [0u64; MAX_V_WORDS], &mut dummy_ops);
    let oob_ok = matches!(oob_res, Err(RepairErr::Coded { code: "RowIndexOutOfBounds", .. }));

    let mut mutated_row0 = tri0.d0_rows[0];
    bit_toggle(&mut mutated_row0, 2);
    let tri_rep_ok = tri_d0_inc.update_row(0, mutated_row0, &mut dummy_ops).is_ok()
        && tri_d0_inc.verify_rref_invariant().is_ok()
        && tri_d0_inc.rank() == 3;

    // 4-edge diamond matrix (`b1 = 2 -> 1` under entry toggle (0, 2)): kernel basis must preserve z1+z2=[0,1,1,1].
    let mut diamond = vec![[0u64; MAX_V_WORDS]; 4];
    for (r, bits) in [
        [1usize, 1, 0],
        [0, 1, 1],
        [1, 0, 1],
        [1, 1, 0],
    ]
    .iter()
    .enumerate()
    {
        for (c, &b) in bits.iter().enumerate() {
            if b == 1 {
                bit_toggle(&mut diamond[r], c);
            }
        }
    }
    let mut dia_inc = IncrementalD0Basis::setup_from_d0(4, 3, &diamond);
    let mut dia_row0 = diamond[0];
    bit_toggle(&mut dia_row0, 2);
    let dia_ok = dia_inc.update_row(0, dia_row0, &mut dummy_ops).is_ok()
        && dia_inc.verify_rref_invariant().is_ok()
        && dia_inc.rank() == 3
        && {
            let mut sep = [0u64; MAX_E_WORDS];
            bit_toggle(&mut sep, 1);
            bit_toggle(&mut sep, 2);
            bit_toggle(&mut sep, 3);
            matches!(dia_inc.solve_or_separate(&sep), Verdict::GlobalH1 { .. })
        };

    out.push(ControlResult {
        name: "repair:finding_b5_woodbury_d0_update",
        expect_code: "RowIndexOutOfBounds+UpdatedRREF",
        ok: oob_ok && tri_rep_ok && dia_ok,
        detail: format!("oob_ok={oob_ok} tri_rank3={tri_rep_ok} diamond_repaired={dia_ok}"),
    });

    out
}

// ------------------------------------------------------------------ Wave 2: Coupled (D0, D1) Chain-Law Preservation & Incremental Repair

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CoupledRepairError {
    ChainLawViolation { cell: usize, vertex: usize },
    IndexOutOfBounds { kind: &'static str, index: usize, limit: usize },
    DegenerateShear { edge: usize },
    NonFlatCochain { cell: usize },
}

impl CoupledRepairError {
    fn to_repair_err(self) -> RepairErr {
        match self {
            CoupledRepairError::ChainLawViolation { cell, vertex } => RepairErr::Coded {
                code: "ChainLawViolation",
                detail: format!("D1*D0 != 0 at cell={cell}, vertex={vertex}"),
            },
            CoupledRepairError::IndexOutOfBounds { kind, index, limit } => RepairErr::Coded {
                code: "CoupledIndexOutOfBounds",
                detail: format!("{kind} index {index} >= limit {limit}"),
            },
            CoupledRepairError::DegenerateShear { edge } => RepairErr::Coded {
                code: "DegenerateShear",
                detail: format!("dst_edge == src_edge == {edge}"),
            },
            CoupledRepairError::NonFlatCochain { cell } => RepairErr::Coded {
                code: "NonFlatCochain",
                detail: format!("non-zero D1*A syndrome at cell={cell}"),
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RepairVerdict {
    verdict: Verdict,
    rank: usize,
    chain_law_ok: bool,
}

fn find_first_chain_law_violation(
    n_v: usize,
    n_e: usize,
    n_f: usize,
    e_words: usize,
    d0_rows: &[[u64; MAX_V_WORDS]],
    d1_rows: &[[u64; MAX_E_WORDS]],
    ops: &mut u64,
) -> Option<(usize, usize)> {
    let mut best: Option<(usize, usize)> = None;
    let mut col = [0u64; MAX_E_WORDS];
    for v in 0..n_v {
        for word in col.iter_mut().take(e_words) {
            *word = 0;
        }
        for (e, row) in d0_rows.iter().enumerate().take(n_e) {
            *ops += 1;
            if bit_get(row, v) == 1 {
                bit_toggle(&mut col, e);
            }
        }
        for (f, d1_row) in d1_rows.iter().enumerate().take(n_f) {
            if dot_parity(d1_row, &col, e_words, ops) != 0 {
                let candidate = (f, v);
                if best.is_none_or(|cur| candidate < cur) {
                    best = Some(candidate);
                }
            }
        }
    }
    best
}

#[allow(clippy::too_many_arguments)]
fn verify_coupled_verdict_against(
    n_v: usize,
    n_e: usize,
    v_words: usize,
    e_words: usize,
    d0_rows: &[[u64; MAX_V_WORDS]],
    d1_rows: &[[u64; MAX_E_WORDS]],
    n_f: usize,
    a: &[u64; MAX_E_WORDS],
    verdict: &Verdict,
) -> Result<(), &'static str> {
    for d1_row in d1_rows.iter().take(n_f) {
        let mut dummy = 0u64;
        if dot_parity(d1_row, a, e_words, &mut dummy) != 0 {
            return Err("cochain not flat under current D1");
        }
    }
    match verdict {
        Verdict::GaugeExact { lambda } => {
            for (e, row) in d0_rows.iter().enumerate().take(n_e) {
                let mut dummy = 0u64;
                if dot_parity(row, lambda, v_words, &mut dummy) != bit_get(a, e) {
                    return Err("D0 * lambda != a");
                }
            }
            Ok(())
        }
        Verdict::GlobalH1 { separator } => {
            for v in 0..n_v {
                let mut acc = 0u8;
                for (e, row) in d0_rows.iter().enumerate().take(n_e) {
                    if bit_get(row, v) == 1 && bit_get(separator, e) == 1 {
                        acc ^= 1;
                    }
                }
                if acc != 0 {
                    return Err("separator not in ker(D0^T)");
                }
            }
            let mut dummy = 0u64;
            if dot_parity(separator, a, e_words, &mut dummy) != 1 {
                return Err("<separator, a> != 1");
            }
            Ok(())
        }
    }
}

#[derive(Clone)]
struct CoupledRepairWorkspace {
    n_v: usize,
    n_e: usize,
    n_f: usize,
    v_words: usize,
    e_words: usize,
    f_words: usize,
    d1_rows: Vec<[u64; MAX_E_WORDS]>,
    d1_cols: Vec<[u64; MAX_F_WORDS]>,
    basis: IncrementalD0Basis,
}

impl CoupledRepairWorkspace {
    fn setup_from_mats(
        n_v: usize,
        n_e: usize,
        n_f: usize,
        d0_rows: &[[u64; MAX_V_WORDS]],
        d1_rows: &[[u64; MAX_E_WORDS]],
    ) -> Result<Self, CoupledRepairError> {
        if d0_rows.len() != n_e {
            return Err(CoupledRepairError::IndexOutOfBounds {
                kind: "d0_rows.len",
                index: d0_rows.len(),
                limit: n_e,
            });
        }
        if d1_rows.len() != n_f {
            return Err(CoupledRepairError::IndexOutOfBounds {
                kind: "d1_rows.len",
                index: d1_rows.len(),
                limit: n_f,
            });
        }
        if n_v > MAX_V_WORDS * 64 {
            return Err(CoupledRepairError::IndexOutOfBounds {
                kind: "n_v",
                index: n_v,
                limit: MAX_V_WORDS * 64,
            });
        }
        if n_e > MAX_E_WORDS * 64 {
            return Err(CoupledRepairError::IndexOutOfBounds {
                kind: "n_e",
                index: n_e,
                limit: MAX_E_WORDS * 64,
            });
        }
        if n_f > MAX_F_WORDS * 64 {
            return Err(CoupledRepairError::IndexOutOfBounds {
                kind: "n_f",
                index: n_f,
                limit: MAX_F_WORDS * 64,
            });
        }
        let v_words = n_v.div_ceil(64);
        let e_words = n_e.div_ceil(64);
        let f_words = n_f.div_ceil(64);

        let mut d1_cols = vec![[0u64; MAX_F_WORDS]; n_e];
        for (f, row) in d1_rows.iter().enumerate().take(n_f) {
            for (e, col) in d1_cols.iter_mut().enumerate().take(n_e) {
                if bit_get(row, e) == 1 {
                    bit_toggle(col, f);
                }
            }
        }

        let mut init_ops = 0u64;
        if let Some((cell, vertex)) =
            find_first_chain_law_violation(n_v, n_e, n_f, e_words, d0_rows, d1_rows, &mut init_ops)
        {
            return Err(CoupledRepairError::ChainLawViolation { cell, vertex });
        }

        let basis = IncrementalD0Basis::setup_from_d0(n_e, n_v, d0_rows);
        Ok(Self {
            n_v,
            n_e,
            n_f,
            v_words,
            e_words,
            f_words,
            d1_rows: d1_rows.to_vec(),
            d1_cols,
            basis,
        })
    }

    fn setup_from_board(board: &ComplexBoard) -> Result<Self, CoupledRepairError> {
        Self::setup_from_mats(board.n_v, board.n_e, board.n_f, &board.d0_rows, &board.d1_rows)
    }

    fn apply_coupled_shear(
        &mut self,
        dst_edge: usize,
        src_edge: usize,
        a: &mut [u64; MAX_E_WORDS],
        ops: &mut u64,
    ) -> Result<RepairVerdict, CoupledRepairError> {
        self.apply_checked_coupled_edit(dst_edge, src_edge, Some((src_edge, dst_edge)), a, ops)
    }

    #[allow(clippy::too_many_arguments)]
    fn rollback_d0_d1_a(
        &mut self,
        d0_dst: usize,
        old_d0_dst: [u64; MAX_V_WORDS],
        a: &mut [u64; MAX_E_WORDS],
        old_a_bit: u8,
        d1_shear: Option<(usize, usize)>,
        old_d1_col_cdst: Option<[u64; MAX_F_WORDS]>,
        delta_c: &[u64; MAX_F_WORDS],
    ) {
        self.basis.d0_rows[d0_dst] = old_d0_dst;
        if bit_get(a, d0_dst) != old_a_bit {
            bit_toggle(a, d0_dst);
        }
        if let (Some((c_dst, _)), Some(old_col)) = (d1_shear, old_d1_col_cdst) {
            self.d1_cols[c_dst] = old_col;
            for (w, &cw) in delta_c.iter().enumerate().take(self.f_words) {
                let mut mask = cw;
                while mask != 0 {
                    let tz = mask.trailing_zeros() as usize;
                    mask &= mask - 1;
                    let f = w * 64 + tz;
                    if f >= self.n_f {
                        break;
                    }
                    bit_toggle(&mut self.d1_rows[f], c_dst);
                }
            }
        }
    }

    /// Applies `rowAdd(D0, d0_dst, d0_src)`, `vecAddBit(a, d0_dst, d0_src)`, and optional
    /// `colAdd(D1, d1_dst, d1_src)` (the matching adjoint pair is `Some((d0_src, d0_dst))`).
    /// Performs an incremental `(D1' * D0')` diff check across touched cells plus exact flatness
    /// checking (`D1' * A' == 0`) using fixed stack buffers (`0` heap allocations). On any refusal
    /// (`ChainLawViolation` or `NonFlatCochain`), workspace matrices, pivot basis, and `a` are
    /// atomically restored prior to returning `Err`.
    fn apply_checked_coupled_edit(
        &mut self,
        d0_dst: usize,
        d0_src: usize,
        d1_shear: Option<(usize, usize)>,
        a: &mut [u64; MAX_E_WORDS],
        ops: &mut u64,
    ) -> Result<RepairVerdict, CoupledRepairError> {
        if d0_dst >= self.n_e {
            return Err(CoupledRepairError::IndexOutOfBounds {
                kind: "d0_dst",
                index: d0_dst,
                limit: self.n_e,
            });
        }
        if d0_src >= self.n_e {
            return Err(CoupledRepairError::IndexOutOfBounds {
                kind: "d0_src",
                index: d0_src,
                limit: self.n_e,
            });
        }
        if d0_dst == d0_src {
            return Err(CoupledRepairError::DegenerateShear { edge: d0_dst });
        }
        if let Some((c_dst, c_src)) = d1_shear {
            if c_dst >= self.n_e {
                return Err(CoupledRepairError::IndexOutOfBounds {
                    kind: "d1_dst",
                    index: c_dst,
                    limit: self.n_e,
                });
            }
            if c_src >= self.n_e {
                return Err(CoupledRepairError::IndexOutOfBounds {
                    kind: "d1_src",
                    index: c_src,
                    limit: self.n_e,
                });
            }
            if c_dst == c_src {
                return Err(CoupledRepairError::DegenerateShear { edge: c_dst });
            }
        }

        // Snapshot touched entries in stack buffers (`0` heap allocations) for atomic rollback.
        let old_d0_dst = self.basis.d0_rows[d0_dst];
        let delta_r = self.basis.d0_rows[d0_src];
        let old_d1_col_d0_dst = self.d1_cols[d0_dst];
        let old_d1_col_cdst = d1_shear.map(|(c_dst, _)| self.d1_cols[c_dst]);
        let delta_c = match d1_shear {
            Some((_, c_src)) => self.d1_cols[c_src],
            None => [0u64; MAX_F_WORDS],
        };
        let old_a_bit = bit_get(a, d0_dst);
        let a_src_bit = bit_get(a, d0_src);

        // Mutate D0 row `d0_dst`, A bit `d0_dst`, and optional D1 column `c_dst`.
        for (w, &delta_word) in delta_r.iter().enumerate().take(self.v_words) {
            self.basis.d0_rows[d0_dst][w] ^= delta_word;
        }
        *ops += self.v_words as u64;

        if a_src_bit == 1 {
            bit_toggle(a, d0_dst);
        }
        *ops += 2;

        if let Some((c_dst, _)) = d1_shear {
            for (w, &delta_word) in delta_c.iter().enumerate().take(self.f_words) {
                self.d1_cols[c_dst][w] ^= delta_word;
                let mut mask = delta_word;
                while mask != 0 {
                    let tz = mask.trailing_zeros() as usize;
                    mask &= mask - 1;
                    let f = w * 64 + tz;
                    if f >= self.n_f {
                        break;
                    }
                    bit_toggle(&mut self.d1_rows[f], c_dst);
                    *ops += 1;
                }
            }
            *ops += self.f_words as u64;
        }

        // Incremental `(D1' * D0')` check assuming `D1 * D0 == 0` prior to edit:
        // `(D1' * D0')[f, v] = (old_d1_col_d0_dst[f] & delta_r[v]) xor (delta_c[f] & d0_new[c_dst, v])`.
        let c_dst_row = match d1_shear {
            Some((c_dst, _)) => self.basis.d0_rows[c_dst],
            None => [0u64; MAX_V_WORDS],
        };
        let mut violation: Option<(usize, usize)> = None;
        for w_f in 0..self.f_words {
            let mut touched_f = old_d1_col_d0_dst[w_f] | delta_c[w_f];
            *ops += 1;
            while touched_f != 0 {
                let tz_f = touched_f.trailing_zeros() as usize;
                touched_f &= touched_f - 1;
                let f = w_f * 64 + tz_f;
                if f >= self.n_f {
                    break;
                }
                let lhs_on = bit_get(&old_d1_col_d0_dst, f) == 1;
                let rhs_on = bit_get(&delta_c, f) == 1;
                for w_v in 0..self.v_words {
                    let mut diff = 0u64;
                    if lhs_on {
                        diff ^= delta_r[w_v];
                    }
                    if rhs_on {
                        diff ^= c_dst_row[w_v];
                    }
                    *ops += 2;
                    if diff != 0 {
                        let v = w_v * 64 + diff.trailing_zeros() as usize;
                        if v < self.n_v {
                            violation = Some((f, v));
                            break;
                        }
                    }
                }
                if violation.is_some() {
                    break;
                }
            }
            if violation.is_some() {
                break;
            }
        }

        if let Some((cell, vertex)) = violation {
            // Atomic rollback of D0, D1, and A before returning `ChainLawViolation`.
            self.rollback_d0_d1_a(
                d0_dst,
                old_d0_dst,
                a,
                old_a_bit,
                d1_shear,
                old_d1_col_cdst,
                &delta_c,
            );
            return Err(CoupledRepairError::ChainLawViolation { cell, vertex });
        }

        // Verify exact flatness `D1' * A' == 0` BEFORE mutating `self.basis`, so any
        // `NonFlatCochain` refusal atomically restores `D0`, `D1`, and `A` with zero
        // basis corruption and zero heap allocations (matching `scratch_coupled_check`).
        for f in 0..self.n_f {
            if dot_parity(&self.d1_rows[f], a, self.e_words, ops) != 0 {
                self.rollback_d0_d1_a(
                    d0_dst,
                    old_d0_dst,
                    a,
                    old_a_bit,
                    d1_shear,
                    old_d1_col_cdst,
                    &delta_c,
                );
                return Err(CoupledRepairError::NonFlatCochain { cell: f });
            }
        }

        // Update D0 incremental RREF basis (`0` heap allocations).
        if d1_shear == Some((d0_src, d0_dst)) {
            // Adjoint identity: `L = U * D0 = (U * E_{dst,src}) * (E_{dst,src} * D0)`,
            // so `L` stays in exact RREF while column `d0_src` of `U` (`aug`) XORs column `d0_dst`.
            for r in 0..self.n_e {
                *ops += 1;
                if bit_get(&self.basis.aug[r], d0_dst) == 1 {
                    bit_toggle(&mut self.basis.aug[r], d0_src);
                    *ops += 1;
                }
            }
        } else {
            // General chain-law-preserving row replacement fallback via Woodbury rank-1 updater.
            let new_row = self.basis.d0_rows[d0_dst];
            self.basis.d0_rows[d0_dst] = old_d0_dst;
            if self.basis.update_row(d0_dst, new_row, ops).is_err() {
                self.rollback_d0_d1_a(
                    d0_dst,
                    old_d0_dst,
                    a,
                    old_a_bit,
                    d1_shear,
                    old_d1_col_cdst,
                    &delta_c,
                );
                return Err(CoupledRepairError::IndexOutOfBounds {
                    kind: "woodbury_row",
                    index: d0_dst,
                    limit: self.n_e,
                });
            }
        }

        let verdict = self.basis.solve_or_separate_counted(a, ops);
        Ok(RepairVerdict {
            verdict,
            rank: self.basis.rank(),
            chain_law_ok: true,
        })
    }

    /// Applies an exact gauge coboundary shift `a <- a ^ (D0 * lambda_delta)` using fixed
    /// workspace buffers (`0` heap allocations), then solves or separates against the cached basis.
    fn apply_gauge_shift(
        &self,
        lambda_delta: &[u64; MAX_V_WORDS],
        a: &mut [u64; MAX_E_WORDS],
        ops: &mut u64,
    ) -> RepairVerdict {
        for e in 0..self.n_e {
            if dot_parity(&self.basis.d0_rows[e], lambda_delta, self.v_words, ops) == 1 {
                bit_toggle(a, e);
                *ops += 1;
            }
        }
        RepairVerdict {
            verdict: self.basis.solve_or_separate_counted(a, ops),
            rank: self.basis.rank(),
            chain_law_ok: true,
        }
    }

    /// Checks `D1 * delta == 0 mod 2` first (`0` heap allocations); on non-zero syndrome returns
    /// `Err(NonFlatCochain { cell })` leaving `a` unmodified, else updates `a <- a ^ delta` and solves.
    fn apply_checked_cochain_delta(
        &self,
        delta: &[u64; MAX_E_WORDS],
        a: &mut [u64; MAX_E_WORDS],
        ops: &mut u64,
    ) -> Result<RepairVerdict, CoupledRepairError> {
        for f in 0..self.n_f {
            if dot_parity(&self.d1_rows[f], delta, self.e_words, ops) != 0 {
                return Err(CoupledRepairError::NonFlatCochain { cell: f });
            }
        }
        xor_words(a, delta, self.e_words, ops);
        Ok(RepairVerdict {
            verdict: self.basis.solve_or_separate_counted(a, ops),
            rank: self.basis.rank(),
            chain_law_ok: true,
        })
    }

    fn verify_all_invariants(
        &self,
        a: &[u64; MAX_E_WORDS],
        verdict: &RepairVerdict,
    ) -> Result<(), &'static str> {
        let mut dummy = 0u64;
        if find_first_chain_law_violation(
            self.n_v,
            self.n_e,
            self.n_f,
            self.e_words,
            &self.basis.d0_rows,
            &self.d1_rows,
            &mut dummy,
        )
        .is_some()
        {
            return Err("full D1 * D0 != 0");
        }
        for e in 0..self.n_e {
            for f in 0..self.n_f {
                if bit_get(&self.d1_cols[e], f) != bit_get(&self.d1_rows[f], e) {
                    return Err("d1_cols != d1_rows^T");
                }
            }
        }
        if self.basis.verify_rref_invariant().is_err() {
            return Err("RREF factor invariant failed");
        }
        verify_coupled_verdict_against(
            self.n_v,
            self.n_e,
            self.v_words,
            self.e_words,
            &self.basis.d0_rows,
            &self.d1_rows,
            self.n_f,
            a,
            &verdict.verdict,
        )
    }
}

fn scratch_coupled_check(
    n_v: usize,
    n_e: usize,
    n_f: usize,
    e_words: usize,
    d0_rows: &[[u64; MAX_V_WORDS]],
    d1_rows: &[[u64; MAX_E_WORDS]],
    a: &[u64; MAX_E_WORDS],
) -> (Result<RepairVerdict, CoupledRepairError>, u64) {
    let mut ops = 0u64;
    if let Some((cell, vertex)) =
        find_first_chain_law_violation(n_v, n_e, n_f, e_words, d0_rows, d1_rows, &mut ops)
    {
        return (Err(CoupledRepairError::ChainLawViolation { cell, vertex }), ops);
    }
    for (f, row) in d1_rows.iter().enumerate().take(n_f) {
        if dot_parity(row, a, e_words, &mut ops) != 0 {
            return (Err(CoupledRepairError::NonFlatCochain { cell: f }), ops);
        }
    }
    let (scr_basis, rref_ops) = scratch_d0_rref(n_e, n_v, d0_rows);
    ops += rref_ops;
    let verdict = scr_basis.solve_or_separate_counted(a, &mut ops);
    (
        Ok(RepairVerdict {
            verdict,
            rank: scr_basis.rank(),
            chain_law_ok: true,
        }),
        ops,
    )
}

struct CoupledRowMetrics {
    n_vertices: usize,
    n_edges: usize,
    n_faces: usize,
    steps: usize,
    flat_steps: usize,
    obstructed_steps: usize,
    inc_word_ops_total: u64,
    scratch_word_ops_total: u64,
    inc_alloc_calls: u64,
    inc_alloc_bytes: u64,
    chain_law_failures: usize,
    verdict_mismatches: usize,
    witness_failures: usize,
    uncoupled_refused_and_rolled_back: bool,
}

impl CoupledRowMetrics {
    fn ratio_bps(&self) -> u64 {
        if self.scratch_word_ops_total == 0 {
            return 10_000;
        }
        (self.inc_word_ops_total.saturating_mul(10_000) + self.scratch_word_ops_total / 2)
            / self.scratch_word_ops_total
    }

    fn to_json(&self) -> J {
        obj(vec![
            ("n", J::Int(self.n_vertices as i64)),
            ("n_vertices", J::Int(self.n_vertices as i64)),
            ("n_edges", J::Int(self.n_edges as i64)),
            ("n_faces", J::Int(self.n_faces as i64)),
            ("steps", J::Int(self.steps as i64)),
            ("flat_steps", J::Int(self.flat_steps as i64)),
            ("obstructed_steps", J::Int(self.obstructed_steps as i64)),
            ("inc_word_ops_total", J::Int(self.inc_word_ops_total as i64)),
            ("scratch_word_ops_total", J::Int(self.scratch_word_ops_total as i64)),
            ("ratio_bps", J::Int(self.ratio_bps() as i64)),
            ("passes_20pct_gate", J::Bool(self.ratio_bps() < 2000)),
            ("inc_alloc_calls", J::Int(self.inc_alloc_calls as i64)),
            ("inc_alloc_bytes", J::Int(self.inc_alloc_bytes as i64)),
            ("chain_law_failures", J::Int(self.chain_law_failures as i64)),
            ("verdict_mismatches", J::Int(self.verdict_mismatches as i64)),
            ("witness_failures", J::Int(self.witness_failures as i64)),
            (
                "uncoupled_refused_and_rolled_back",
                J::Bool(self.uncoupled_refused_and_rolled_back),
            ),
        ])
    }
}

fn run_coupled_d0_d1_grid(quick: bool) -> Result<Vec<CoupledRowMetrics>, RepairErr> {
    // 2-torus sizes with N in {16, 32, 64, 128, 256, 512} vertices (`2N` edges, `N` plaquettes).
    // Square tori `l x l` occur at N in {16, 64, 256} (`l in {4, 8, 16}`), paired with `2l x l` tori.
    let dims: &[(usize, usize)] = &[(4, 4), (8, 4), (8, 8), (16, 8), (16, 16), (32, 16)];
    let steps_per_regime = if quick { 3 } else { 8 };
    let mut out = Vec::with_capacity(dims.len());
    let mut rng = SplitMix64(0xCAFE_BABE_F201_2026);

    for &(lx, ly) in dims {
        let board = ComplexBoard::torus(lx, ly);
        let mut ws = CoupledRepairWorkspace::setup_from_board(&board)
            .map_err(|e| e.to_repair_err())?;

        // Build initial flat coboundary `a_flat = D0 * lambda_0` (`GaugeExact`).
        let mut lambda0 = [0u64; MAX_V_WORDS];
        bit_toggle(&mut lambda0, 0);
        bit_toggle(&mut lambda0, (board.n_v / 3).max(1));
        let mut a_flat = [0u64; MAX_E_WORDS];
        for (e, row) in ws.basis.d0_rows.iter().enumerate().take(board.n_e) {
            let mut dummy = 0u64;
            if dot_parity(row, &lambda0, board.v_words, &mut dummy) == 1 {
                bit_toggle(&mut a_flat, e);
            }
        }

        let mut inc_ops_total = 0u64;
        let mut scratch_ops_total = 0u64;
        let mut alloc_calls_total = 0u64;
        let mut alloc_bytes_total = 0u64;
        let mut chain_law_failures = 0usize;
        let mut verdict_mismatches = 0usize;
        let mut witness_failures = 0usize;
        let mut flat_steps = 0usize;
        let mut obstructed_steps = 0usize;

        for step_idx in 0..(2 * steps_per_regime) {
            // Switch from flat regime to H1-obstructed regime halfway through.
            if step_idx == steps_per_regime {
                // Find a non-exact H1 cycle in current complex: at boundary step_idx,
                // start cleanly or XOR `h1_cycle_x` from `board` after resetting to a fresh complex.
                ws = CoupledRepairWorkspace::setup_from_board(&board)
                    .map_err(|e| e.to_repair_err())?;
                a_flat = board.h1_cycle_x;
                for (e, row) in ws.basis.d0_rows.iter().enumerate().take(board.n_e) {
                    let mut dummy = 0u64;
                    if dot_parity(row, &lambda0, board.v_words, &mut dummy) == 1 {
                        bit_toggle(&mut a_flat, e);
                    }
                }
            }
            let expect_h1 = step_idx >= steps_per_regime;
            let dst_edge = rng.next_usize(board.n_e);
            let mut src_edge = rng.next_usize(board.n_e);
            if src_edge == dst_edge {
                src_edge = (dst_edge + 1) % board.n_e;
            }

            let mut step_ops = 0u64;
            let (inc_res, calls, bytes) =
                with_alloc_counter(|| ws.apply_coupled_shear(dst_edge, src_edge, &mut a_flat, &mut step_ops));
            inc_ops_total += step_ops;
            alloc_calls_total += calls;
            alloc_bytes_total += bytes;

            let inc_verdict = match inc_res {
                Ok(v) => v,
                Err(_) => {
                    chain_law_failures += 1;
                    continue;
                }
            };
            if ws.verify_all_invariants(&a_flat, &inc_verdict).is_err() {
                chain_law_failures += 1;
                witness_failures += 1;
            }
            if expect_h1 {
                obstructed_steps += 1;
                if inc_verdict.verdict.sector_name() != "GLOBAL_H1_OBSTRUCTION" {
                    verdict_mismatches += 1;
                }
            } else {
                flat_steps += 1;
                if inc_verdict.verdict.sector_name() != "GAUGE_EXACT" {
                    verdict_mismatches += 1;
                }
            }

            let (scr_res, scr_ops) = scratch_coupled_check(
                ws.n_v,
                ws.n_e,
                ws.n_f,
                ws.e_words,
                &ws.basis.d0_rows,
                &ws.d1_rows,
                &a_flat,
            );
            scratch_ops_total += scr_ops;
            match scr_res {
                Ok(sv) => {
                    if sv.verdict.sector_name() != inc_verdict.verdict.sector_name()
                        || sv.rank != inc_verdict.rank
                    {
                        verdict_mismatches += 1;
                    }
                }
                Err(_) => {
                    chain_law_failures += 1;
                }
            }
        }

        // Negative control on live workspace: uncoupled D0 edit (`d1_shear = None`) must fail
        // with `ChainLawViolation { cell, vertex }` matching full matrix product and roll back atomically.
        let mut uncoupled_refused_and_rolled_back = true;
        let dst_edge = 0usize;
        let src_edge = 3usize.min(board.n_e - 1);
        let snap_d0 = ws.basis.d0_rows.clone();
        let snap_d1_rows = ws.d1_rows.clone();
        let snap_d1_cols = ws.d1_cols.clone();
        let snap_aug = ws.basis.aug.clone();
        let snap_left = ws.basis.left.clone();
        let snap_a = a_flat;

        let mut expected_d0 = snap_d0.clone();
        for (dst_w, &src_w) in snap_d0[src_edge].iter().enumerate().take(ws.v_words) {
            expected_d0[dst_edge][dst_w] ^= src_w;
        }
        let mut dummy_ops = 0u64;
        let expected_viol = find_first_chain_law_violation(
            ws.n_v,
            ws.n_e,
            ws.n_f,
            ws.e_words,
            &expected_d0,
            &snap_d1_rows,
            &mut dummy_ops,
        );
        let mut check_ops = 0u64;
        let (uncoupled_res, u_calls, u_bytes) = with_alloc_counter(|| {
            ws.apply_checked_coupled_edit(dst_edge, src_edge, None, &mut a_flat, &mut check_ops)
        });
        alloc_calls_total += u_calls;
        alloc_bytes_total += u_bytes;
        match (uncoupled_res, expected_viol) {
            (Err(CoupledRepairError::ChainLawViolation { cell, vertex }), Some((ec, ev)))
                if cell == ec && vertex == ev => {}
            _ => {
                uncoupled_refused_and_rolled_back = false;
            }
        }
        if ws.basis.d0_rows != snap_d0
            || ws.d1_rows != snap_d1_rows
            || ws.d1_cols != snap_d1_cols
            || ws.basis.aug != snap_aug
            || ws.basis.left != snap_left
            || a_flat != snap_a
        {
            uncoupled_refused_and_rolled_back = false;
        }

        // Also test mismatched coupled edit (swapped `(dst_edge, src_edge)` instead of `(src_edge, dst_edge)`).
        let (mismatch_res, m_calls, m_bytes) = with_alloc_counter(|| {
            ws.apply_checked_coupled_edit(
                dst_edge,
                src_edge,
                Some((dst_edge, src_edge)),
                &mut a_flat,
                &mut check_ops,
            )
        });
        alloc_calls_total += m_calls;
        alloc_bytes_total += m_bytes;
        if !matches!(mismatch_res, Err(CoupledRepairError::ChainLawViolation { .. })) {
            uncoupled_refused_and_rolled_back = false;
        }
        if ws.basis.d0_rows != snap_d0
            || ws.d1_rows != snap_d1_rows
            || ws.d1_cols != snap_d1_cols
            || ws.basis.aug != snap_aug
            || ws.basis.left != snap_left
            || a_flat != snap_a
        {
            uncoupled_refused_and_rolled_back = false;
        }

        out.push(CoupledRowMetrics {
            n_vertices: board.n_v,
            n_edges: board.n_e,
            n_faces: board.n_f,
            steps: flat_steps + obstructed_steps,
            flat_steps,
            obstructed_steps,
            inc_word_ops_total: inc_ops_total,
            scratch_word_ops_total: scratch_ops_total,
            inc_alloc_calls: alloc_calls_total,
            inc_alloc_bytes: alloc_bytes_total,
            chain_law_failures,
            verdict_mismatches,
            witness_failures,
            uncoupled_refused_and_rolled_back,
        });
    }

    Ok(out)
}

fn transport_cycle_shear(
    cycle: &mut [u64; MAX_E_WORDS],
    dst_edge: usize,
    src_edge: usize,
    ops: &mut u64,
) {
    *ops += 1;
    if bit_get(cycle, src_edge) == 1 {
        bit_toggle(cycle, dst_edge);
        *ops += 1;
    }
}

struct CoupledSnapshot {
    d0_rows: Vec<[u64; MAX_V_WORDS]>,
    d1_rows: Vec<[u64; MAX_E_WORDS]>,
    d1_cols: Vec<[u64; MAX_F_WORDS]>,
    aug: Vec<[u64; MAX_E_WORDS]>,
    left: Vec<[u64; MAX_V_WORDS]>,
    row_pivot_col: Vec<Option<usize>>,
    col_pivot_row: Vec<Option<usize>>,
}

impl CoupledSnapshot {
    fn from_ws(ws: &CoupledRepairWorkspace) -> Self {
        Self {
            d0_rows: ws.basis.d0_rows.clone(),
            d1_rows: ws.d1_rows.clone(),
            d1_cols: ws.d1_cols.clone(),
            aug: ws.basis.aug.clone(),
            left: ws.basis.left.clone(),
            row_pivot_col: ws.basis.row_pivot_col.clone(),
            col_pivot_row: ws.basis.col_pivot_row.clone(),
        }
    }

    fn capture(&mut self, ws: &CoupledRepairWorkspace) {
        self.d0_rows.copy_from_slice(&ws.basis.d0_rows);
        self.d1_rows.copy_from_slice(&ws.d1_rows);
        self.d1_cols.copy_from_slice(&ws.d1_cols);
        self.aug.copy_from_slice(&ws.basis.aug);
        self.left.copy_from_slice(&ws.basis.left);
        self.row_pivot_col.copy_from_slice(&ws.basis.row_pivot_col);
        self.col_pivot_row.copy_from_slice(&ws.basis.col_pivot_row);
    }

    fn matches(
        &self,
        ws: &CoupledRepairWorkspace,
        a_before: &[u64; MAX_E_WORDS],
        a_after: &[u64; MAX_E_WORDS],
    ) -> bool {
        ws.basis.d0_rows == self.d0_rows
            && ws.d1_rows == self.d1_rows
            && ws.d1_cols == self.d1_cols
            && ws.basis.aug == self.aug
            && ws.basis.left == self.left
            && ws.basis.row_pivot_col == self.row_pivot_col
            && ws.basis.col_pivot_row == self.col_pivot_row
            && a_before == a_after
    }
}

struct CoupledFuzzRowMetrics {
    n_vertices: usize,
    n_edges: usize,
    n_faces: usize,
    steps: usize,
    accepted_shears: usize,
    gauge_shifts: usize,
    cocycle_shifts: usize,
    refused_edits: usize,
    flat_steps: usize,
    obstructed_steps: usize,
    inc_word_ops_total: u64,
    scratch_word_ops_total: u64,
    inc_alloc_calls: u64,
    inc_alloc_bytes: u64,
    chain_law_failures: usize,
    verdict_mismatches: usize,
    witness_failures: usize,
    rollback_failures: usize,
}

impl CoupledFuzzRowMetrics {
    fn ratio_bps(&self) -> u64 {
        if self.scratch_word_ops_total == 0 {
            return 10_000;
        }
        (self.inc_word_ops_total.saturating_mul(10_000) + self.scratch_word_ops_total / 2)
            / self.scratch_word_ops_total
    }

    fn to_json(&self) -> J {
        obj(vec![
            ("n", J::Int(self.n_vertices as i64)),
            ("n_vertices", J::Int(self.n_vertices as i64)),
            ("n_edges", J::Int(self.n_edges as i64)),
            ("n_faces", J::Int(self.n_faces as i64)),
            ("steps", J::Int(self.steps as i64)),
            ("accepted_shears", J::Int(self.accepted_shears as i64)),
            ("gauge_shifts", J::Int(self.gauge_shifts as i64)),
            ("cocycle_shifts", J::Int(self.cocycle_shifts as i64)),
            ("refused_edits", J::Int(self.refused_edits as i64)),
            ("flat_steps", J::Int(self.flat_steps as i64)),
            ("obstructed_steps", J::Int(self.obstructed_steps as i64)),
            ("inc_word_ops_total", J::Int(self.inc_word_ops_total as i64)),
            ("scratch_word_ops_total", J::Int(self.scratch_word_ops_total as i64)),
            ("ratio_bps", J::Int(self.ratio_bps() as i64)),
            ("inc_alloc_calls", J::Int(self.inc_alloc_calls as i64)),
            ("inc_alloc_bytes", J::Int(self.inc_alloc_bytes as i64)),
            ("chain_law_failures", J::Int(self.chain_law_failures as i64)),
            ("verdict_mismatches", J::Int(self.verdict_mismatches as i64)),
            ("witness_failures", J::Int(self.witness_failures as i64)),
            ("rollback_failures", J::Int(self.rollback_failures as i64)),
        ])
    }
}

fn find_nonzero_col_and_row(ws: &CoupledRepairWorkspace) -> Option<(usize, usize)> {
    let col_e = (0..ws.n_e).find(|&e| {
        ws.d1_cols[e]
            .iter()
            .take(ws.f_words)
            .any(|&w| w != 0)
    })?;
    let row_e = (0..ws.n_e).find(|&e| {
        e != col_e
            && ws.basis.d0_rows[e]
                .iter()
                .take(ws.v_words)
                .any(|&w| w != 0)
    })?;
    Some((col_e, row_e))
}

#[allow(clippy::too_many_arguments)]
fn verify_fuzz_accepted_step(
    ws: &CoupledRepairWorkspace,
    a_flat: &[u64; MAX_E_WORDS],
    verdict: &RepairVerdict,
    par_x: bool,
    par_y: bool,
    flat_steps: &mut usize,
    obstructed_steps: &mut usize,
    chain_law_failures: &mut usize,
    witness_failures: &mut usize,
    verdict_mismatches: &mut usize,
    scratch_ops_total: &mut u64,
) {
    let expect_sector = if par_x || par_y {
        *obstructed_steps += 1;
        "GLOBAL_H1_OBSTRUCTION"
    } else {
        *flat_steps += 1;
        "GAUGE_EXACT"
    };
    if verdict.verdict.sector_name() != expect_sector {
        *verdict_mismatches += 1;
    }
    if ws.verify_all_invariants(a_flat, verdict).is_err() {
        *chain_law_failures += 1;
        *witness_failures += 1;
    }
    let (scr_res, scr_ops) = scratch_coupled_check(
        ws.n_v,
        ws.n_e,
        ws.n_f,
        ws.e_words,
        &ws.basis.d0_rows,
        &ws.d1_rows,
        a_flat,
    );
    *scratch_ops_total += scr_ops;
    match scr_res {
        Ok(sv)
            if sv.verdict.sector_name() == verdict.verdict.sector_name()
                && sv.rank == verdict.rank => {}
        _ => *verdict_mismatches += 1,
    }
}

fn run_coupled_fuzz_grid(quick: bool) -> Result<Vec<CoupledFuzzRowMetrics>, RepairErr> {
    let dims: &[(usize, usize)] = &[(4, 4), (8, 4), (8, 8), (16, 8), (16, 16)];
    let steps_per_size = if quick { 64 } else { 256 };
    let mut out = Vec::with_capacity(dims.len());
    let mut rng = SplitMix64(0x5A17_C0DE_D0D1_2026);

    for &(lx, ly) in dims {
        let board = ComplexBoard::torus(lx, ly);
        let mut ws = CoupledRepairWorkspace::setup_from_board(&board)
            .map_err(|e| e.to_repair_err())?;
        let mut snap = CoupledSnapshot::from_ws(&ws);

        let mut lambda0 = [0u64; MAX_V_WORDS];
        bit_toggle(&mut lambda0, 0);
        bit_toggle(&mut lambda0, (board.n_v / 3).max(1));
        let mut a_flat = [0u64; MAX_E_WORDS];
        for (e, row) in ws.basis.d0_rows.iter().enumerate().take(board.n_e) {
            let mut dummy = 0u64;
            if dot_parity(row, &lambda0, board.v_words, &mut dummy) == 1 {
                bit_toggle(&mut a_flat, e);
            }
        }
        let mut cur_cycle_x = board.h1_cycle_x;
        let mut cur_cycle_y = board.h1_cycle_y;
        let mut par_x = false;
        let mut par_y = false;

        let mut accepted_shears = 0usize;
        let mut gauge_shifts = 0usize;
        let mut cocycle_shifts = 0usize;
        let mut refused_edits = 0usize;
        let mut flat_steps = 0usize;
        let mut obstructed_steps = 0usize;
        let mut inc_ops_total = 0u64;
        let mut scratch_ops_total = 0u64;
        let mut alloc_calls_total = 0u64;
        let mut alloc_bytes_total = 0u64;
        let mut chain_law_failures = 0usize;
        let mut verdict_mismatches = 0usize;
        let mut witness_failures = 0usize;
        let mut rollback_failures = 0usize;

        for step_idx in 0..steps_per_size {
            let kind = rng.next_usize(10);
            if kind <= 3 {
                // Coupled `(D0, D1, a)` shear + transported `H^1` cycles.
                let dst_edge = rng.next_usize(board.n_e);
                let mut src_edge = rng.next_usize(board.n_e);
                if src_edge == dst_edge {
                    src_edge = (dst_edge + 1) % board.n_e;
                }
                let mut step_ops = 0u64;
                let (inc_res, calls, bytes) = with_alloc_counter(|| {
                    ws.apply_coupled_shear(dst_edge, src_edge, &mut a_flat, &mut step_ops)
                });
                alloc_calls_total += calls;
                alloc_bytes_total += bytes;
                inc_ops_total += step_ops;
                match inc_res {
                    Ok(v) => {
                        accepted_shears += 1;
                        let mut cyc_ops = 0u64;
                        transport_cycle_shear(&mut cur_cycle_x, dst_edge, src_edge, &mut cyc_ops);
                        transport_cycle_shear(&mut cur_cycle_y, dst_edge, src_edge, &mut cyc_ops);
                        verify_fuzz_accepted_step(
                            &ws,
                            &a_flat,
                            &v,
                            par_x,
                            par_y,
                            &mut flat_steps,
                            &mut obstructed_steps,
                            &mut chain_law_failures,
                            &mut witness_failures,
                            &mut verdict_mismatches,
                            &mut scratch_ops_total,
                        );
                    }
                    Err(_) => chain_law_failures += 1,
                }
            } else if kind <= 5 {
                // Zero-alloc gauge coboundary shift `a ^= D0 * lambda_delta`.
                let mut lambda_delta = [0u64; MAX_V_WORDS];
                let flips = 1 + rng.next_usize(3);
                for _ in 0..flips {
                    bit_toggle(&mut lambda_delta, rng.next_usize(board.n_v));
                }
                let mut step_ops = 0u64;
                let (v, calls, bytes) = with_alloc_counter(|| {
                    ws.apply_gauge_shift(&lambda_delta, &mut a_flat, &mut step_ops)
                });
                alloc_calls_total += calls;
                alloc_bytes_total += bytes;
                inc_ops_total += step_ops;
                gauge_shifts += 1;
                verify_fuzz_accepted_step(
                    &ws,
                    &a_flat,
                    &v,
                    par_x,
                    par_y,
                    &mut flat_steps,
                    &mut obstructed_steps,
                    &mut chain_law_failures,
                    &mut witness_failures,
                    &mut verdict_mismatches,
                    &mut scratch_ops_total,
                );
            } else if kind <= 7 {
                // Checked cocycle delta across transported `H^1` basis + random coboundary.
                let mode = (step_idx + rng.next_usize(3)) % 3;
                let (use_x, use_y) = match mode {
                    0 => (true, false),
                    1 => (false, true),
                    _ => (true, true),
                };
                let mut delta = [0u64; MAX_E_WORDS];
                if use_x {
                    let mut dummy = 0u64;
                    xor_words(&mut delta, &cur_cycle_x, ws.e_words, &mut dummy);
                }
                if use_y {
                    let mut dummy = 0u64;
                    xor_words(&mut delta, &cur_cycle_y, ws.e_words, &mut dummy);
                }
                let cob_v = rng.next_usize(board.n_v);
                for (e, row) in ws.basis.d0_rows.iter().enumerate().take(ws.n_e) {
                    if bit_get(row, cob_v) == 1 {
                        bit_toggle(&mut delta, e);
                    }
                }
                let mut step_ops = 0u64;
                let (res, calls, bytes) = with_alloc_counter(|| {
                    ws.apply_checked_cochain_delta(&delta, &mut a_flat, &mut step_ops)
                });
                alloc_calls_total += calls;
                alloc_bytes_total += bytes;
                inc_ops_total += step_ops;
                match res {
                    Ok(v) => {
                        cocycle_shifts += 1;
                        par_x ^= use_x;
                        par_y ^= use_y;
                        verify_fuzz_accepted_step(
                            &ws,
                            &a_flat,
                            &v,
                            par_x,
                            par_y,
                            &mut flat_steps,
                            &mut obstructed_steps,
                            &mut chain_law_failures,
                            &mut witness_failures,
                            &mut verdict_mismatches,
                            &mut scratch_ops_total,
                        );
                    }
                    Err(_) => chain_law_failures += 1,
                }
            } else if kind == 8 {
                // Adversarial uncoupled, OOB, or degenerate shear refusal + rollback check.
                snap.capture(&ws);
                let snap_a = a_flat;
                let sub = step_idx % 3;
                let mut step_ops = 0u64;
                let (adv_res, calls, bytes) = if sub == 0 {
                    if let Some((col_e, row_e)) = find_nonzero_col_and_row(&ws) {
                        with_alloc_counter(|| {
                            ws.apply_checked_coupled_edit(
                                col_e,
                                row_e,
                                None,
                                &mut a_flat,
                                &mut step_ops,
                            )
                        })
                    } else {
                        with_alloc_counter(|| {
                            ws.apply_checked_coupled_edit(
                                board.n_e,
                                0,
                                None,
                                &mut a_flat,
                                &mut step_ops,
                            )
                        })
                    }
                } else if sub == 1 {
                    let mut dummy = 0u64;
                    let res_oob = with_alloc_counter(|| {
                        ws.apply_checked_coupled_edit(
                            board.n_e,
                            0,
                            None,
                            &mut a_flat,
                            &mut dummy,
                        )
                    });
                    step_ops = dummy;
                    res_oob
                } else {
                    let e_deg = rng.next_usize(board.n_e);
                    with_alloc_counter(|| {
                        ws.apply_checked_coupled_edit(
                            e_deg,
                            e_deg,
                            None,
                            &mut a_flat,
                            &mut step_ops,
                        )
                    })
                };
                alloc_calls_total += calls;
                alloc_bytes_total += bytes;
                inc_ops_total += step_ops;
                if adv_res.is_err() {
                    refused_edits += 1;
                } else {
                    rollback_failures += 1;
                }
                if !snap.matches(&ws, &snap_a, &a_flat) {
                    rollback_failures += 1;
                }
            } else {
                // Adversarial non-flat 1-cochain delta refusal + zero-mutation check.
                let bad_e = (0..ws.n_e)
                    .find(|&e| ws.d1_cols[e].iter().take(ws.f_words).any(|&w| w != 0))
                    .unwrap_or(0);
                let mut bad_delta = [0u64; MAX_E_WORDS];
                bit_toggle(&mut bad_delta, bad_e);
                snap.capture(&ws);
                let snap_a = a_flat;
                let mut step_ops = 0u64;
                let (adv_res, calls, bytes) = with_alloc_counter(|| {
                    ws.apply_checked_cochain_delta(&bad_delta, &mut a_flat, &mut step_ops)
                });
                alloc_calls_total += calls;
                alloc_bytes_total += bytes;
                inc_ops_total += step_ops;
                match adv_res {
                    Err(CoupledRepairError::NonFlatCochain { .. }) => refused_edits += 1,
                    _ => rollback_failures += 1,
                }
                if !snap.matches(&ws, &snap_a, &a_flat) {
                    rollback_failures += 1;
                }
            }
        }

        out.push(CoupledFuzzRowMetrics {
            n_vertices: board.n_v,
            n_edges: board.n_e,
            n_faces: board.n_f,
            steps: steps_per_size,
            accepted_shears,
            gauge_shifts,
            cocycle_shifts,
            refused_edits,
            flat_steps,
            obstructed_steps,
            inc_word_ops_total: inc_ops_total,
            scratch_word_ops_total: scratch_ops_total,
            inc_alloc_calls: alloc_calls_total,
            inc_alloc_bytes: alloc_bytes_total,
            chain_law_failures,
            verdict_mismatches,
            witness_failures,
            rollback_failures,
        });
    }

    Ok(out)
}

// ------------------------------------------------------------------ full report builder

struct BenchmarkReport {
    total_trials: usize,
    zero_heap_allocations_verified: bool,
    crossover_steady_n: Option<usize>,
    crossover_amortized_n: Option<usize>,
    woodbury_crossover_n: Option<usize>,
    coupled_crossover_n: Option<usize>,
    coupled_zero_alloc: bool,
    coupled_controls_ok: bool,
    coupled_fuzz_zero_alloc: bool,
    coupled_fuzz_exact: bool,
    rows: Vec<RowMetrics>,
    woodbury_d0_updates: Vec<WoodburyRowMetrics>,
    coupled_d0_d1_runs: Vec<CoupledRowMetrics>,
    coupled_fuzz_runs: Vec<CoupledFuzzRowMetrics>,
    controls: Vec<ControlResult>,
    ok: bool,
}

fn run_benchmark(quick: bool) -> Result<BenchmarkReport, RepairErr> {
    let schedule = if quick {
        &DEFAULT_SCHEDULE[..6]
    } else {
        &DEFAULT_SCHEDULE[..]
    };
    let mut rows = Vec::with_capacity(schedule.len() * 3);
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for cfg in schedule {
        let board = ComplexBoard::torus(cfg.lx, cfg.ly);
        assert_eq!(board.n_e, cfg.n_edges);
        let base_inc = IncrementalDualBasis::setup(&board)?;
        assert_eq!(base_inc.b_1, 2);
        for (wi, &w) in [1usize, 2, 3].iter().enumerate() {
            let trials = if quick { 6 } else { cfg.trials_per_w[wi] };
            seed = seed.wrapping_add(0xD6E8_FEB8_6659_FD93);
            rows.push(run_grid_row(cfg, &board, &base_inc, w, trials, seed)?);
        }
    }

    let total_trials: usize = rows.iter().map(|r| r.trials).sum();
    let zero_alloc = rows
        .iter()
        .all(|r| r.inc_alloc_calls == 0 && r.inc_alloc_bytes == 0);
    let zero_mismatches = rows
        .iter()
        .all(|r| r.verdict_mismatches == 0 && r.witness_failures == 0);

    // Compute crossover N where all w in {1, 2, 3} at N meet < 20% (2000 bps).
    let n_values: BTreeSet<usize> = rows.iter().map(|r| r.n_edges).collect();
    let crossover_steady_n = n_values
        .iter()
        .copied()
        .find(|&n| rows.iter().filter(|r| r.n_edges == n).all(|r| r.steady_ratio_bps() < 2000));
    let crossover_amortized_n = n_values
        .iter()
        .copied()
        .find(|&n| rows.iter().filter(|r| r.n_edges == n).all(|r| r.amortized_ratio_bps() < 2000));

    let controls = run_adversarial_controls(&rows);
    let all_controls_ok = controls.iter().all(|c| c.ok);
    let both_sectors_at_each_n = n_values.iter().all(|&n| {
        let g: usize = rows.iter().filter(|r| r.n_edges == n).map(|r| r.gauge_exact_count).sum();
        let h: usize = rows.iter().filter(|r| r.n_edges == n).map(|r| r.global_h1_count).sum();
        g > 0 && h > 0
    });

    let woodbury_d0_updates = run_woodbury_d0_grid(quick)?;
    let woodbury_zero_alloc = woodbury_d0_updates
        .iter()
        .all(|w| w.inc_alloc_calls == 0 && w.inc_alloc_bytes == 0);
    let woodbury_exact = woodbury_d0_updates
        .iter()
        .all(|w| w.rref_failures == 0 && w.solve_mismatches == 0);
    let woodbury_crossover_n = woodbury_d0_updates
        .iter()
        .find(|w| w.ratio_bps() < 2000)
        .map(|w| w.n_edges);

    let coupled_d0_d1_runs = run_coupled_d0_d1_grid(quick)?;
    let coupled_zero_alloc = coupled_d0_d1_runs
        .iter()
        .all(|c| c.inc_alloc_calls == 0 && c.inc_alloc_bytes == 0);
    let coupled_exact = coupled_d0_d1_runs.iter().all(|c| {
        c.chain_law_failures == 0
            && c.verdict_mismatches == 0
            && c.witness_failures == 0
            && c.flat_steps > 0
            && c.obstructed_steps > 0
    });
    let coupled_controls_ok = coupled_d0_d1_runs
        .iter()
        .all(|c| c.uncoupled_refused_and_rolled_back);
    let coupled_crossover_n = coupled_d0_d1_runs
        .iter()
        .find(|c| c.ratio_bps() < 2000)
        .map(|c| c.n_vertices);
    let coupled_gate_128_plus = coupled_d0_d1_runs
        .iter()
        .filter(|c| c.n_vertices >= 128)
        .all(|c| c.ratio_bps() < 2000);

    let coupled_fuzz_runs = run_coupled_fuzz_grid(quick)?;
    let coupled_fuzz_zero_alloc = coupled_fuzz_runs
        .iter()
        .all(|c| c.inc_alloc_calls == 0 && c.inc_alloc_bytes == 0);
    let coupled_fuzz_exact = coupled_fuzz_runs.iter().all(|c| {
        c.chain_law_failures == 0
            && c.verdict_mismatches == 0
            && c.witness_failures == 0
            && c.rollback_failures == 0
            && c.flat_steps > 0
            && c.obstructed_steps > 0
            && c.accepted_shears > 0
            && c.gauge_shifts > 0
            && c.cocycle_shifts > 0
            && c.refused_edits > 0
    });

    let ok = zero_alloc
        && woodbury_zero_alloc
        && woodbury_exact
        && woodbury_crossover_n.is_some()
        && coupled_zero_alloc
        && coupled_exact
        && coupled_controls_ok
        && coupled_crossover_n.is_some()
        && coupled_gate_128_plus
        && coupled_fuzz_zero_alloc
        && coupled_fuzz_exact
        && zero_mismatches
        && all_controls_ok
        && both_sectors_at_each_n
        && crossover_steady_n.is_some();

    Ok(BenchmarkReport {
        total_trials,
        zero_heap_allocations_verified: zero_alloc
            && woodbury_zero_alloc
            && coupled_zero_alloc
            && coupled_fuzz_zero_alloc,
        crossover_steady_n,
        crossover_amortized_n,
        woodbury_crossover_n,
        coupled_crossover_n,
        coupled_zero_alloc,
        coupled_controls_ok,
        coupled_fuzz_zero_alloc,
        coupled_fuzz_exact,
        rows,
        woodbury_d0_updates,
        coupled_d0_d1_runs,
        coupled_fuzz_runs,
        controls,
        ok,
    })
}

impl BenchmarkReport {
    fn to_json(&self) -> J {
        obj(vec![
            ("label", s("FINITE_COMPUTATION")),
            ("hypothesis", s("HYP-B2")),
            ("gate_threshold_bps", J::Int(2000)),
            ("total_trials", J::Int(self.total_trials as i64)),
            ("zero_heap_allocations_verified", J::Bool(self.zero_heap_allocations_verified)),
            (
                "crossover_steady_n",
                match self.crossover_steady_n {
                    Some(n) => J::Int(n as i64),
                    None => J::Null,
                },
            ),
            (
                "crossover_amortized_n",
                match self.crossover_amortized_n {
                    Some(n) => J::Int(n as i64),
                    None => J::Null,
                },
            ),
            (
                "woodbury_crossover_n",
                match self.woodbury_crossover_n {
                    Some(n) => J::Int(n as i64),
                    None => J::Null,
                },
            ),
            (
                "coupled_crossover_n",
                match self.coupled_crossover_n {
                    Some(n) => J::Int(n as i64),
                    None => J::Null,
                },
            ),
            ("coupled_zero_alloc", J::Bool(self.coupled_zero_alloc)),
            ("coupled_controls_ok", J::Bool(self.coupled_controls_ok)),
            ("coupled_fuzz_zero_alloc", J::Bool(self.coupled_fuzz_zero_alloc)),
            ("coupled_fuzz_exact", J::Bool(self.coupled_fuzz_exact)),
            ("grid_rows", J::Arr(self.rows.iter().map(RowMetrics::to_json).collect())),
            (
                "woodbury_d0_updates",
                J::Arr(
                    self.woodbury_d0_updates
                        .iter()
                        .map(WoodburyRowMetrics::to_json)
                        .collect(),
                ),
            ),
            (
                "coupled_d0_d1_runs",
                J::Arr(
                    self.coupled_d0_d1_runs
                        .iter()
                        .map(CoupledRowMetrics::to_json)
                        .collect(),
                ),
            ),
            (
                "coupled_fuzz_runs",
                J::Arr(
                    self.coupled_fuzz_runs
                        .iter()
                        .map(CoupledFuzzRowMetrics::to_json)
                        .collect(),
                ),
            ),
            ("adversarial_controls", J::Arr(self.controls.iter().map(ControlResult::to_json).collect())),
            ("ok", J::Bool(self.ok)),
        ])
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut json = false;
    let mut quick = false;
    for a in &args {
        match a.as_str() {
            "--json" => json = true,
            "--quick" => quick = true,
            "-h" | "--help" => {
                println!(
                    "usage: bench_incremental_repair [-h] [--json] [--quick]\n\n\
                     Exact F2 incremental repair and witness benchmark (HYP-B2 / Workload Family 3)."
                );
                std::process::exit(0);
            }
            other => {
                eprintln!(
                    "usage: bench_incremental_repair [-h] [--json] [--quick]\n\
                     bench_incremental_repair: error: unrecognized argument: {other}"
                );
                std::process::exit(2);
            }
        }
    }

    match run_benchmark(quick) {
        Ok(report) => {
            if json {
                println!("{}", dumps(&report.to_json(), indent(1)));
            } else {
                for r in &report.rows {
                    println!(
                        "N={:4} w={} trials={:3} setup_ops={:9} inc_mean={:5} scratch_mean={:9} steady_bps={:5} amort_bps={:5} be_k={:?} allocs={}",
                        r.n_edges,
                        r.w,
                        r.trials,
                        r.setup_word_ops,
                        r.inc_word_ops_total / (r.trials as u64),
                        r.scratch_word_ops_total / (r.trials as u64),
                        r.steady_ratio_bps(),
                        r.amortized_ratio_bps(),
                        r.breakeven_20pct_queries(),
                        r.inc_alloc_calls
                    );
                }
                for w in &report.woodbury_d0_updates {
                    println!(
                        "woodbury N={:4} V={:4} updates={:2} inc_ops={:7} scratch_ops={:9} ratio_bps={:5} allocs={}",
                        w.n_edges,
                        w.n_vertices,
                        w.updates,
                        w.inc_word_ops_total,
                        w.scratch_word_ops_total,
                        w.ratio_bps(),
                        w.inc_alloc_calls
                    );
                }
                for c in &report.coupled_d0_d1_runs {
                    println!(
                        "coupled N={:4} E={:4} F={:4} steps={:2} inc_ops={:7} scratch_ops={:9} ratio_bps={:5} allocs={} rollback_ok={}",
                        c.n_vertices,
                        c.n_edges,
                        c.n_faces,
                        c.steps,
                        c.inc_word_ops_total,
                        c.scratch_word_ops_total,
                        c.ratio_bps(),
                        c.inc_alloc_calls,
                        c.uncoupled_refused_and_rolled_back
                    );
                }
                for fz in &report.coupled_fuzz_runs {
                    println!(
                        "coupled_fuzz N={:4} steps={:3} shears={:3} gauge={:2} cocycle={:2} refused={:2} inc_ops={:8} scratch_ops={:10} ratio_bps={:5} allocs={}",
                        fz.n_vertices,
                        fz.steps,
                        fz.accepted_shears,
                        fz.gauge_shifts,
                        fz.cocycle_shifts,
                        fz.refused_edits,
                        fz.inc_word_ops_total,
                        fz.scratch_word_ops_total,
                        fz.ratio_bps(),
                        fz.inc_alloc_calls
                    );
                }
                for c in &report.controls {
                    println!("{} {} ({})", if c.ok { "ok  " } else { "FAIL" }, c.name, c.detail);
                }
                println!(
                    "summary: trials={} zero_alloc={} crossover_steady_n={:?} crossover_amortized_n={:?} woodbury_crossover_n={:?} coupled_crossover_n={:?} FINITE_COMPUTATION: {}",
                    report.total_trials,
                    report.zero_heap_allocations_verified,
                    report.crossover_steady_n,
                    report.crossover_amortized_n,
                    report.woodbury_crossover_n,
                    report.coupled_crossover_n,
                    if report.ok { "PASS" } else { "FAIL" }
                );
            }
            std::process::exit(if report.ok { 0 } else { 1 });
        }
        Err(e) => {
            eprintln!("bench_incremental_repair failed: {:?}", e);
            std::process::exit(1);
        }
    }
}

// ------------------------------------------------------------------ unit tests

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_canonical_repair_controls_and_quick_exactness() {
        // On a 4x4 torus (`L_x = 4 >= 3`), every edge has a distinct pair of incident faces,
        // so flipping 1 edge yields unique minimum repair weight 1.
        let board = ComplexBoard::torus(4, 4);
        let mut ops = 0u64;
        let mut cochain = [0u64; MAX_E_WORDS];
        bit_toggle(&mut cochain, 3);
        let s_vec = board.syndrome_full(&cochain, &mut ops);
        let rep = canonical_min_repair(&board, &s_vec, &mut ops).unwrap();
        assert_eq!(rep.len, 1);
        assert_eq!(rep.edges[0], 3);

        // Multi-threaded `libtest` background/coordinator threads share the process-wide
        // `#[global_allocator]` counter; strict zero-allocation enforcement runs in the
        // single-threaded CLI process tested by `tests/test_bench_incremental_repair.rs`.
        let report = run_benchmark(true).expect("quick benchmark");
        assert_eq!(report.total_trials, 108);
        assert_eq!(report.rows.len(), 18);
        let n_values: BTreeSet<usize> = report.rows.iter().map(|r| r.n_edges).collect();
        for n in n_values {
            let g: usize = report
                .rows
                .iter()
                .filter(|r| r.n_edges == n)
                .map(|r| r.gauge_exact_count)
                .sum();
            let h: usize = report
                .rows
                .iter()
                .filter(|r| r.n_edges == n)
                .map(|r| r.global_h1_count)
                .sum();
            assert!(g > 0 && h > 0, "N={n} lacked sector coverage");
        }
        for r in &report.rows {
            assert_eq!(r.verdict_mismatches, 0);
            assert_eq!(r.witness_failures, 0);
        }
        assert!(report.crossover_steady_n.is_some());
        assert_eq!(report.controls.len(), 9);
        for c in &report.controls {
            assert!(c.ok, "{}: {}", c.name, c.detail);
        }
        assert!(report.woodbury_crossover_n.is_some());
        for w in &report.woodbury_d0_updates {
            assert_eq!(w.rref_failures, 0);
            assert_eq!(w.solve_mismatches, 0);
        }
        assert!(report.coupled_fuzz_exact);
        assert_eq!(report.coupled_fuzz_runs.len(), 5);
        for fz in &report.coupled_fuzz_runs {
            assert_eq!(fz.chain_law_failures, 0);
            assert_eq!(fz.verdict_mismatches, 0);
            assert_eq!(fz.witness_failures, 0);
            assert_eq!(fz.rollback_failures, 0);
            assert!(fz.flat_steps > 0);
            assert!(fz.obstructed_steps > 0);
        }
    }

    #[test]
    fn test_woodbury_basis_update_vs_scratch() {
        // Test arbitrary dense/sparse F2 incidence updates (rank up, rank down, rank preserving)
        // on rectangular matrices (m=18, n=12) and match every updated step against scratch RREF.
        let m = 18usize;
        let n = 12usize;
        let mut rng = SplitMix64(0xDEAD_BEEF_CAFE_BABEu64);
        let mut d0 = vec![[0u64; MAX_V_WORDS]; m];
        for d0_row in d0.iter_mut().take(m) {
            for c in 0..n {
                if rng.next_u64().is_multiple_of(4) {
                    bit_toggle(d0_row, c);
                }
            }
        }
        let mut inc = IncrementalD0Basis::setup_from_d0(m, n, &d0);
        inc.verify_rref_invariant().expect("initial rref");

        for step in 0..64 {
            let e0 = rng.next_usize(m);
            let mut new_row = d0[e0];
            if step % 5 == 0 {
                // Zero-delta step must be a clean no-op.
            } else if step % 7 == 0 {
                // Wipe row completely to test rank drop.
                new_row = [0u64; MAX_V_WORDS];
            } else {
                let flips = 1 + rng.next_usize(4);
                for _ in 0..flips {
                    bit_toggle(&mut new_row, rng.next_usize(n));
                }
            }
            d0[e0] = new_row;
            let mut ops = 0u64;
            inc.update_row(e0, new_row, &mut ops).expect("update_row");
            inc.verify_rref_invariant().expect("rref invariant after update");

            let (scr, _) = scratch_d0_rref(m, n, &d0);
            assert_eq!(inc.rank(), scr.rank(), "rank mismatch at step {step}");

            for _ in 0..6 {
                let mut a = [0u64; MAX_E_WORDS];
                for _ in 0..4 {
                    bit_toggle(&mut a, rng.next_usize(m));
                }
                let iv = inc.solve_or_separate(&a);
                let sv = scr.solve_or_separate(&a);
                assert_eq!(iv.sector_name(), sv.sector_name(), "sector mismatch at step {step}");
            }
        }
    }

    #[test]
    fn test_update_row_rejects_out_of_bounds_vertex_bits() {
        let m = 8usize;
        let n = 12usize;
        let mut d0 = vec![[0u64; MAX_V_WORDS]; m];
        d0[0][0] = 0b101;
        d0[1][0] = 0b110;
        let mut inc = IncrementalD0Basis::setup_from_d0(m, n, &d0);
        let rank_before = inc.rank();
        let mut ops = 0u64;

        // Padding bit inside active word 0 (`q = n_v = 12`) must be refused without OOB panic.
        let mut bad_padding = [0u64; MAX_V_WORDS];
        bad_padding[0] = 1u64 << n;
        let err_pad = inc.update_row(0, bad_padding, &mut ops).unwrap_err();
        assert_eq!(err_pad.code(), "VertexBitOutOfBounds");

        // Bit in a higher word (`q = 64 >= n_v`) must also be refused.
        let mut bad_word = [0u64; MAX_V_WORDS];
        bad_word[1] = 1u64;
        let err_word = inc.update_row(0, bad_word, &mut ops).unwrap_err();
        assert_eq!(err_word.code(), "VertexBitOutOfBounds");

        // Row index >= n_e must be refused cleanly.
        let err_row = inc.update_row(m, [0u64; MAX_V_WORDS], &mut ops).unwrap_err();
        assert_eq!(err_row.code(), "RowIndexOutOfBounds");

        // Prior basis state must remain intact and valid after refused updates.
        inc.verify_rref_invariant().expect("rref intact after refused updates");
        assert_eq!(inc.rank(), rank_before);
    }

    #[test]
    fn test_step_rejects_bad_inputs_cleanly_and_handles_large_cycles() {
        let board = ComplexBoard::torus(4, 4);
        let mut inc = IncrementalDualBasis::setup(&board).expect("setup torus(4,4)");
        let mut scr = ScratchWorkspace::new(board.n_e, board.n_v);
        let mut a = [0u64; MAX_E_WORDS];

        // 1. Partial slice containing a valid edge followed by an out-of-bounds edge
        // must fail cleanly with EdgeIndexOutOfBounds and leave inc.syndrome uncorrupted.
        let err_oob = inc.step(&board, &[0, board.n_e]).unwrap_err();
        assert_eq!(err_oob.code(), "EdgeIndexOutOfBounds");
        assert_eq!(inc.syndrome, [0u64; MAX_F_WORDS]);

        // 2. Out-of-radius weight-4 perturbation (8 distinct faces) must fail cleanly
        // and roll back inc.syndrome so subsequent valid steps still match scratch.
        let far_apart = [0usize, 4, 16, 20]; // h(0,0), h(2,0), h(0,2), h(2,2)
        let err_rad = inc.step(&board, &far_apart).unwrap_err();
        assert_eq!(err_rad.code(), "LocalRepairExceedsRadius");
        assert_eq!(inc.syndrome, [0u64; MAX_F_WORDS]);

        // Valid step after refused calls must agree with scratch.
        bit_toggle(&mut a, 2);
        let (inc_v1, rep1, _, _, _) = inc.step(&board, &[2]).expect("valid step after refusals");
        for i in 0..rep1.len {
            bit_toggle(&mut a, rep1.edges[i]);
        }
        let (scr_v1, scr_a1, _, _) = scr.step(&board, &a).expect("scratch step 1");
        assert_eq!(scr_a1, a);
        assert_eq!(inc_v1.sector_name(), scr_v1.sector_name());
        assert!(verify_flat_verdict(&board, &a, &inc_v1).is_ok());

        // 3. A 7-edge delta (`D_0 (e_0 xor e_1)` = 6-edge exact vertex-star cycle around vertices 0 and 1,
        // plus 1 disjoint edge `extra`) has a 1-edge repair `[extra]`; net closed difference is the 6-edge
        // coboundary, which previously panicked indexing `net[6] = ...` in a `[usize; 6]` stack buffer.
        // (`with_alloc_counter` is process-global and runs single-threaded in CLI benchmarks; see line 2169.)
        let mut seven_edges: Vec<usize> = (0..board.n_e)
            .filter(|&e| bit_get(&board.d0_rows[e], 0) ^ bit_get(&board.d0_rows[e], 1) == 1)
            .collect();
        assert_eq!(seven_edges.len(), 6);
        let extra = (0..board.n_e)
            .find(|e| !seven_edges.contains(e))
            .expect("extra edge");
        seven_edges.push(extra);
        let (inc_v2, rep2, _, _, _) = inc
            .step(&board, &seven_edges)
            .expect("7-edge step with weight-1 syndrome");
        assert_eq!(inc.syndrome, [0u64; MAX_F_WORDS]);
        for &e in &seven_edges {
            bit_toggle(&mut a, e);
        }
        for i in 0..rep2.len {
            bit_toggle(&mut a, rep2.edges[i]);
        }
        let (scr_v2, scr_a2, _, _) = scr.step(&board, &a).expect("scratch step 2");
        assert_eq!(scr_a2, a);
        assert_eq!(inc_v2.sector_name(), scr_v2.sector_name());
        assert!(verify_flat_verdict(&board, &a, &inc_v2).is_ok());
    }

    #[test]
    fn test_coupled_diamond_shears_and_atomic_rollback() {
        // Mirror Lean Part 6 `diamondD0 : 5x4` (`e0=(0,1), e1=(1,2), e2=(0,2), e3=(0,3), e4=(2,3)`)
        // and `diamondD1 : 2x5` (`t0=(0,1,2), t1=(2,3,4)`).
        let mut d0 = vec![[0u64; MAX_V_WORDS]; 5];
        d0[0][0] = 0b0011;
        d0[1][0] = 0b0110;
        d0[2][0] = 0b0101;
        d0[3][0] = 0b1001;
        d0[4][0] = 0b1100;

        let mut d1 = vec![[0u64; MAX_E_WORDS]; 2];
        d1[0][0] = 0b00111;
        d1[1][0] = 0b11100;

        let mut ws = CoupledRepairWorkspace::setup_from_mats(4, 5, 2, &d0, &d1)
            .expect("diamond chain law holds initially");
        // Flat coboundary `a = D0 * [1, 0, 1, 0]` (`= [1, 1, 0, 1, 1]`).
        let mut a = [0u64; MAX_E_WORDS];
        a[0] = 0b11011;

        let snap_d0 = ws.basis.d0_rows.clone();
        let snap_d1_rows = ws.d1_rows.clone();
        let snap_d1_cols = ws.d1_cols.clone();
        let snap_aug = ws.basis.aug.clone();
        let snap_a = a;

        // 1. Uncoupled `rowAdd(D0, 0, 3)` without `colAdd(D1, 3, 0)` must break at `(cell: 0, vertex: 0)` and roll back.
        let mut ops = 0u64;
        let err = ws
            .apply_checked_coupled_edit(0, 3, None, &mut a, &mut ops)
            .unwrap_err();
        assert_eq!(err, CoupledRepairError::ChainLawViolation { cell: 0, vertex: 0 });
        assert_eq!(ws.basis.d0_rows, snap_d0);
        assert_eq!(ws.d1_rows, snap_d1_rows);
        assert_eq!(ws.d1_cols, snap_d1_cols);
        assert_eq!(ws.basis.aug, snap_aug);
        assert_eq!(a, snap_a);

        // 2. Coupled shear `rowAdd(D0, 0, 3)` + `colAdd(D1, 3, 0)` + `vecAddBit(a, 0, 3)` preserves ChainLaw and GaugeExact verdict.
        let res = ws
            .apply_coupled_shear(0, 3, &mut a, &mut ops)
            .expect("coupled shear preserves ChainLaw");
        assert!(res.chain_law_ok);
        assert_eq!(res.verdict.sector_name(), "GAUGE_EXACT");
        ws.verify_all_invariants(&a, &res)
            .expect("full ChainLaw + RREF + witness invariants");

        // 3. Coupled shear sequence across torus in both flat and H1 regimes.
        let torus = ComplexBoard::torus(4, 4);
        let mut tws = CoupledRepairWorkspace::setup_from_board(&torus).expect("torus setup");
        let mut h1_a = torus.h1_cycle_x;
        let v1 = tws
            .apply_coupled_shear(2, 7, &mut h1_a, &mut ops)
            .expect("torus shear 1");
        assert_eq!(v1.verdict.sector_name(), "GLOBAL_H1_OBSTRUCTION");
        tws.verify_all_invariants(&h1_a, &v1)
            .expect("torus invariants after shear 1");

        let v2 = tws
            .apply_coupled_shear(7, 2, &mut h1_a, &mut ops)
            .expect("torus shear 2");
        assert_eq!(v2.verdict.sector_name(), "GLOBAL_H1_OBSTRUCTION");
        tws.verify_all_invariants(&h1_a, &v2)
            .expect("torus invariants after shear 2");
    }

    #[test]
    fn test_coupled_non_flat_refusal_and_atomic_rollback() {
        // 1. Chain-law-preserving edit (`D1' * D0' == 0`) that breaks cochain flatness (`D1' * A' != 0`)
        // must return `Err(NonFlatCochain { cell: 0 })` and atomically roll back D0, D1, basis, and A.
        let mut d0 = vec![[0u64; MAX_V_WORDS]; 4];
        for row in &mut d0 {
            row[0] = 0b1;
        }
        let mut d1 = vec![[0u64; MAX_E_WORDS]; 1];
        d1[0][0] = 0b1111;

        let mut ws = CoupledRepairWorkspace::setup_from_mats(1, 4, 1, &d0, &d1)
            .expect("initial chain law holds");
        let mut a = [0u64; MAX_E_WORDS];
        a[0] = 0b0011; // Flat under D1 = [1,1,1,1] (`1^1 = 0`)

        let snap_d0 = ws.basis.d0_rows.clone();
        let snap_d1_rows = ws.d1_rows.clone();
        let snap_d1_cols = ws.d1_cols.clone();
        let snap_aug = ws.basis.aug.clone();
        let snap_left = ws.basis.left.clone();
        let snap_rpc = ws.basis.row_pivot_col.clone();
        let snap_cpr = ws.basis.col_pivot_row.clone();
        let snap_rank = ws.basis.rank();
        let snap_a = a;

        let mut ops = 0u64;
        // `rowAdd(D0, 0, 1)` zeroes `D0'[0]` while `colAdd(D1, 2, 3)` zeroes `D1'[0, 2]`;
        // `D1' * D0' == 0` holds, while `D1' * A' = [1,1,0,1] . [0,1,0,0] = [1] != 0`.
        let err = ws
            .apply_checked_coupled_edit(0, 1, Some((2, 3)), &mut a, &mut ops)
            .unwrap_err();
        assert_eq!(err, CoupledRepairError::NonFlatCochain { cell: 0 });
        assert_eq!(ws.basis.d0_rows, snap_d0);
        assert_eq!(ws.d1_rows, snap_d1_rows);
        assert_eq!(ws.d1_cols, snap_d1_cols);
        assert_eq!(ws.basis.aug, snap_aug);
        assert_eq!(ws.basis.left, snap_left);
        assert_eq!(ws.basis.row_pivot_col, snap_rpc);
        assert_eq!(ws.basis.col_pivot_row, snap_cpr);
        assert_eq!(ws.basis.rank(), snap_rank);
        assert_eq!(a, snap_a);

        // 2. Pre-existing non-flat `A` passed to `apply_coupled_shear` must also be refused with atomic rollback,
        // matching `scratch_coupled_check`.
        let mut non_flat_a = [0u64; MAX_E_WORDS];
        non_flat_a[0] = 0b0001; // `D1 * A = [1] != 0`
        let snap_nf_a = non_flat_a;
        let err2 = ws
            .apply_coupled_shear(0, 1, &mut non_flat_a, &mut ops)
            .unwrap_err();
        assert_eq!(err2, CoupledRepairError::NonFlatCochain { cell: 0 });
        assert_eq!(ws.basis.d0_rows, snap_d0);
        assert_eq!(ws.d1_rows, snap_d1_rows);
        assert_eq!(ws.d1_cols, snap_d1_cols);
        assert_eq!(ws.basis.aug, snap_aug);
        assert_eq!(ws.basis.left, snap_left);
        assert_eq!(ws.basis.row_pivot_col, snap_rpc);
        assert_eq!(ws.basis.col_pivot_row, snap_cpr);
        assert_eq!(ws.basis.rank(), snap_rank);
        assert_eq!(non_flat_a, snap_nf_a);
    }

    #[test]
    fn test_diamond_non_commuting_shears_and_mixed_edits() {
        // Matches `diamondD0 : F2Mat 5 4`, `diamondD1 : F2Mat 2 5`, and `diamond_shears_noncommuting`
        // (`shear 0 3` vs `shear 3 2`) in `WitnessedDifference/IncrementalF2Repair.lean`.
        let mut d0 = vec![[0u64; MAX_V_WORDS]; 5];
        d0[0][0] = 0b0011; // (0, 1)
        d0[1][0] = 0b0110; // (1, 2)
        d0[2][0] = 0b0101; // (0, 2)
        d0[3][0] = 0b1001; // (0, 3)
        d0[4][0] = 0b1100; // (2, 3)

        let mut d1 = vec![[0u64; MAX_E_WORDS]; 2];
        d1[0][0] = 0b00111; // {0, 1, 2}
        d1[1][0] = 0b11100; // {2, 3, 4}

        let mut ws12 = CoupledRepairWorkspace::setup_from_mats(4, 5, 2, &d0, &d1)
            .expect("diamond setup 12");
        let mut ws21 = ws12.clone();
        let mut a12 = [0u64; MAX_E_WORDS];
        let mut a21 = [0u64; MAX_E_WORDS];
        let mut ops = 0u64;

        // Order 1: [shear(0, 3), shear(3, 2)]
        let v12_a = ws12.apply_coupled_shear(0, 3, &mut a12, &mut ops).expect("s03");
        ws12.verify_all_invariants(&a12, &v12_a).expect("inv s03");
        let v12_b = ws12.apply_coupled_shear(3, 2, &mut a12, &mut ops).expect("s32");
        ws12.verify_all_invariants(&a12, &v12_b).expect("inv s32");

        // Order 2: [shear(3, 2), shear(0, 3)]
        let v21_a = ws21.apply_coupled_shear(3, 2, &mut a21, &mut ops).expect("s32_first");
        ws21.verify_all_invariants(&a21, &v21_a).expect("inv s32_first");
        let v21_b = ws21.apply_coupled_shear(0, 3, &mut a21, &mut ops).expect("s03_second");
        ws21.verify_all_invariants(&a21, &v21_b).expect("inv s03_second");

        assert_ne!(ws12.basis.d0_rows, ws21.basis.d0_rows, "shears must not commute");

        // Gauge shift stays exact and flat; flat cocycle keeps `D1 * a == 0`; non-flat delta refuses cleanly.
        let mut lambda = [0u64; MAX_V_WORDS];
        lambda[0] = 0b0101;
        let vg = ws12.apply_gauge_shift(&lambda, &mut a12, &mut ops);
        assert_eq!(vg.verdict.sector_name(), "GAUGE_EXACT");
        ws12.verify_all_invariants(&a12, &vg).expect("inv gauge");

        let mut cycle_face0 = [0u64; MAX_E_WORDS];
        cycle_face0[0] = d1[0][0]; // On 5-edge closed diamond, face boundary is flat: D1 * cycle_face0 == 0
        let _ = cycle_face0;
        let mut flat_delta = [0u64; MAX_E_WORDS];
        for (e, row) in ws12.basis.d0_rows.iter().enumerate().take(ws12.n_e) {
            if (row[0] & 0b0010) != 0 {
                bit_toggle(&mut flat_delta, e);
            }
        }
        let vc = ws12
            .apply_checked_cochain_delta(&flat_delta, &mut a12, &mut ops)
            .expect("flat delta ok");
        ws12.verify_all_invariants(&a12, &vc).expect("inv flat delta");

        let mut bad_delta = [0u64; MAX_E_WORDS];
        bad_delta[0] = 1; // e0 belongs to transformed face
        let a_snap = a12;
        assert_eq!(
            ws12.apply_checked_cochain_delta(&bad_delta, &mut a12, &mut ops)
                .unwrap_err(),
            CoupledRepairError::NonFlatCochain { cell: 0 }
        );
        assert_eq!(a12, a_snap);

        assert_eq!(
            ws12.apply_coupled_shear(5, 0, &mut a12, &mut ops).unwrap_err(),
            CoupledRepairError::IndexOutOfBounds {
                kind: "d0_dst",
                index: 5,
                limit: 5,
            }
        );
        assert_eq!(
            ws12.apply_coupled_shear(1, 1, &mut a12, &mut ops).unwrap_err(),
            CoupledRepairError::DegenerateShear { edge: 1 }
        );
    }
}
