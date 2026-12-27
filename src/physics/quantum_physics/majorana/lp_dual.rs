//! Exact rational odd-parity-cut LP relaxation and dual witness verification
//! for the GF(2) minimal-weight coset problem $\Phi_1([r])$.
//!
//! Why odd-parity cuts rather than the naive unconstrained $\ell^1$ dual ($d_0^\top z = 0$):
//! over $\mathbb{Q}$, $\min_{\alpha \in \mathbb{Q}^V} \|r - d_0 \alpha\|_1$ can exceed
//! $\Phi_1^{\mathbb{F}_2}([r])$ on coboundaries $r \equiv d_0 \alpha \pmod 2$.
//! Instead, for any dual cycle $c \in \ker_{\mathbb{F}_2}(d_0^\top)$ with
//! $\langle c, r \rangle \equiv 1 \pmod 2$ and any coset representative
//! $\omega = r + d_0 \alpha \pmod 2$, $\langle c, \omega \rangle \equiv 1 \pmod 2$,
//! so $\sum_{e: c_e = 1} \omega_e \ge 1$. Collecting these cuts in $C$ gives the
//! fractional packing dual $\max_{y \ge 0} \sum_i y_i$ s.t. $z = C^\top y \le \mathbf{1}$
//! ($\|z\|_\infty \le 1$, each row $c_i \in \ker_{\mathbb{F}_2}(d_0^\top)$), whose exact
//! rational value $\Phi_1^{\mathrm{LP}} \le \Phi_1^{\mathbb{F}_2}([r])$ unconditionally.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeSet, VecDeque};

use engine_number_theory::rational::{ri, Rational};
use num_traits::{Signed, ToPrimitive, Zero};

use crate::complexes::ChainComplexGf2;
use crate::gf2_terminalizer::GF2Matrix;
use crate::harmonic::l1_harmonic_projection;

/// Exact rational LP lower bound and dual witness receipt for $\Phi_1([r])$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Phi1LpDualReceipt {
    pub lp_lower_bound: Rational,
    pub lp_ceiling: usize,
    pub coset_upper_bound: usize,
    pub coset_search_exact: bool,
    pub lp_certifies_exact: bool,
    pub exact_gap: Rational,
    pub duality_gap: Rational,
    pub dual_y: Vec<Rational>,
    pub dual_edge_weights: Vec<Rational>,
    pub cut_cycles: Vec<Vec<u8>>,
    pub primal_omega: Vec<Rational>,
    pub dual_verified: bool,
    pub authority_effect: String,
}

fn rational_ceil(val: &Rational) -> Result<usize, String> {
    if !val.is_positive() {
        return Ok(0);
    }
    let ceil_r = val.ceil();
    ceil_r
        .numer()
        .to_usize()
        .ok_or_else(|| "LP lower bound ceiling overflows usize".to_string())
}

fn gf2_dot(a: &[u8], b: &[u8]) -> u8 {
    let mut acc = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc ^= (x & 1) & (y & 1);
    }
    acc & 1
}

fn gf2_mat_vec(mat: &GF2Matrix, vec: &[u8]) -> Vec<u8> {
    mat.data
        .iter()
        .map(|row| gf2_dot(row, vec))
        .collect()
}

fn shortest_odd_cycle_for_edge(
    edge_idx: usize,
    endpoints: &[(usize, usize)],
    adj: &[Vec<(usize, usize)>],
    bits: &[u8],
    num_edges: usize,
) -> Option<Vec<u8>> {
    let (u, v) = endpoints[edge_idx];
    let target_parity = 1 ^ bits[edge_idx];
    let num_v = adj.len();
    let mut visited = vec![[false; 2]; num_v];
    let mut parent: Vec<[Option<(usize, usize, usize)>; 2]> = vec![[None, None]; num_v];
    visited[u][0] = true;
    let mut queue = VecDeque::new();
    queue.push_back((u, 0usize));

    while let Some((curr, par)) = queue.pop_front() {
        if curr == v && par == target_parity as usize {
            let mut cycle = vec![0u8; num_edges];
            cycle[edge_idx] = 1;
            let mut node = curr;
            let mut p = par;
            while node != u || p != 0 {
                let (prev_node, prev_p, e_id) = parent[node][p]?;
                cycle[e_id] ^= 1;
                node = prev_node;
                p = prev_p;
            }
            return Some(cycle);
        }
        for &(nxt, e_id) in &adj[curr] {
            if e_id == edge_idx {
                continue;
            }
            let nxt_p = par ^ (bits[e_id] as usize);
            if !visited[nxt][nxt_p] {
                visited[nxt][nxt_p] = true;
                parent[nxt][nxt_p] = Some((curr, par, e_id));
                queue.push_back((nxt, nxt_p));
            }
        }
    }
    None
}

/// Collects GF(2) dual-kernel cycles $c \in \ker(d_0^\top)$ with $\langle c, r \rangle \equiv 1 \pmod 2$.
pub fn extract_odd_parity_cycles(
    d0: &GF2Matrix,
    residual: &[u8],
    d1: Option<&GF2Matrix>,
) -> Result<Vec<Vec<u8>>, String> {
    if residual.len() != d0.rows {
        return Err(format!(
            "residual length {} does not match d0 rows {}",
            residual.len(),
            d0.rows
        ));
    }
    let bits: Vec<u8> = residual.iter().map(|&b| b & 1).collect();
    let d0_t = d0.transpose();
    let kernel_basis = d0_t.kernel_basis();
    let mut seen: BTreeSet<Vec<u8>> = BTreeSet::new();
    let mut cycles: Vec<Vec<u8>> = Vec::new();

    let mut maybe_add = |vec: &[u8]| {
        if vec.len() != d0.rows {
            return;
        }
        let t: Vec<u8> = vec.iter().map(|&b| b & 1).collect();
        if !t.iter().any(|&b| b == 1) {
            return;
        }
        if gf2_dot(&t, &bits) != 1 {
            return;
        }
        if gf2_mat_vec(&d0_t, &t).into_iter().any(|b| b != 0) {
            return;
        }
        if seen.insert(t.clone()) {
            cycles.push(t);
        }
    };

    if let Some(d1_mat) = d1 {
        if d1_mat.cols == d0.rows {
            for row in &d1_mat.data {
                maybe_add(row);
            }
        }
    }

    let mut odd_anchor: Option<Vec<u8>> = None;
    for b in &kernel_basis {
        if gf2_dot(b, &bits) == 1 {
            if odd_anchor.is_none() {
                odd_anchor = Some(b.clone());
            }
            maybe_add(b);
        }
    }
    if let Some(ref anchor) = odd_anchor {
        for b in &kernel_basis {
            if gf2_dot(b, &bits) == 0 {
                let comb: Vec<u8> = b.iter().zip(anchor.iter()).map(|(&x, &y)| x ^ y).collect();
                maybe_add(&comb);
            }
        }
    }

    if d0.rows > 0
        && d0
            .data
            .iter()
            .all(|row| row.iter().map(|&b| usize::from(b & 1)).sum::<usize>() == 2)
    {
        let mut endpoints = Vec::with_capacity(d0.rows);
        let mut adj = vec![Vec::new(); d0.cols];
        for (e_idx, row) in d0.data.iter().enumerate() {
            let verts: Vec<usize> = row
                .iter()
                .enumerate()
                .filter_map(|(idx, &val)| if (val & 1) == 1 { Some(idx) } else { None })
                .collect();
            let (u, v) = (verts[0], verts[1]);
            endpoints.push((u, v));
            adj[u].push((v, e_idx));
            adj[v].push((u, e_idx));
        }
        for e_idx in 0..d0.rows {
            if let Some(cyc) = shortest_odd_cycle_for_edge(e_idx, &endpoints, &adj, &bits, d0.rows)
            {
                maybe_add(&cyc);
            }
        }
    }

    if kernel_basis.len() <= 7 {
        let k_dim = kernel_basis.len();
        for mask in 1..(1usize << k_dim) {
            let mut comb = vec![0u8; d0.rows];
            for (bit_idx, row_b) in kernel_basis.iter().enumerate() {
                if (mask >> bit_idx) & 1 == 1 {
                    for e in 0..d0.rows {
                        comb[e] ^= row_b[e];
                    }
                }
            }
            maybe_add(&comb);
        }
    }

    Ok(cycles)
}

fn simplex_pivot(
    tableau: &mut [Vec<Rational>],
    cost: &mut [Rational],
    basis: &mut [usize],
    row: usize,
    col: usize,
) {
    let inv = Rational::from_integer(1.into()) / &tableau[row][col];
    for entry in &mut tableau[row] {
        *entry = &*entry * &inv;
    }
    let piv_row = tableau[row].clone();
    for (i, target) in tableau.iter_mut().enumerate() {
        if i != row && !target[col].is_zero() {
            let factor = target[col].clone();
            for (dst, src) in target.iter_mut().zip(piv_row.iter()) {
                *dst -= &factor * src;
            }
        }
    }
    if !cost[col].is_zero() {
        let factor = cost[col].clone();
        for (dst, src) in cost.iter_mut().zip(piv_row.iter()) {
            *dst -= &factor * src;
        }
    }
    basis[row] = col;
}

fn run_simplex(
    tableau: &mut [Vec<Rational>],
    cost: &mut [Rational],
    basis: &mut [usize],
    eligible: usize,
) -> Result<(), String> {
    let rhs = cost.len() - 1;
    loop {
        let entering = (0..eligible).find(|&j| cost[j].is_negative());
        let Some(enter_col) = entering else {
            return Ok(());
        };
        let mut best: Option<(usize, Rational)> = None;
        for (i, row) in tableau.iter().enumerate() {
            if !row[enter_col].is_positive() {
                continue;
            }
            let ratio = &row[rhs] / &row[enter_col];
            let replace = match &best {
                None => true,
                Some((cur_leave, cur_best)) => {
                    ratio < *cur_best || (ratio == *cur_best && basis[i] < basis[*cur_leave])
                }
            };
            if replace {
                best = Some((i, ratio));
            }
        }
        let (leave_row, _) = best.ok_or_else(|| "Linear program is unbounded".to_string())?;
        simplex_pivot(tableau, cost, basis, leave_row, enter_col);
    }
}

fn solve_standard_min_lp(
    objective: &[Rational],
    constraints: &[Vec<Rational>],
    rhs: &[Rational],
) -> Result<(Rational, Vec<Rational>), String> {
    let n = objective.len();
    let m = constraints.len();
    if m == 0 {
        return Ok((Rational::zero(), vec![Rational::zero(); n]));
    }
    let mut tableau: Vec<Vec<Rational>> = Vec::with_capacity(m);
    for i in 0..m {
        let mut b = rhs[i].clone();
        let mut row: Vec<Rational> = if b.is_negative() {
            b = -b;
            constraints[i].iter().map(|x| -x).collect()
        } else {
            constraints[i].clone()
        };
        row.resize(n + m, Rational::zero());
        row[n + i] = ri(1);
        row.push(b);
        tableau.push(row);
    }
    let mut basis: Vec<usize> = (n..n + m).collect();

    let mut phase1_cost = vec![Rational::zero(); n + m + 1];
    for row in &tableau {
        for j in 0..n {
            phase1_cost[j] -= &row[j];
        }
        phase1_cost[n + m] -= &row[n + m];
    }
    run_simplex(&mut tableau, &mut phase1_cost, &mut basis, n + m)?;
    if !phase1_cost[n + m].is_zero() {
        return Err("Linear program is infeasible".into());
    }

    let mut r = 0usize;
    while r < tableau.len() {
        if basis[r] >= n {
            if let Some(piv_col) = (0..n).find(|&j| !tableau[r][j].is_zero()) {
                simplex_pivot(&mut tableau, &mut phase1_cost, &mut basis, r, piv_col);
            } else {
                tableau.remove(r);
                basis.remove(r);
                continue;
            }
        }
        r += 1;
    }

    for row in &mut tableau {
        let b_val = row
            .pop()
            .ok_or_else(|| "Simplex tableau row unexpectedly empty".to_string())?;
        row.truncate(n);
        row.push(b_val);
    }

    let mut phase2_cost = objective.to_vec();
    phase2_cost.push(Rational::zero());
    for (row, &basic) in tableau.iter().zip(basis.iter()) {
        if !phase2_cost[basic].is_zero() {
            let factor = phase2_cost[basic].clone();
            for (dst, src) in phase2_cost.iter_mut().zip(row.iter()) {
                *dst -= &factor * src;
            }
        }
    }
    run_simplex(&mut tableau, &mut phase2_cost, &mut basis, n)?;
    let mut sol = vec![Rational::zero(); n];
    for (row, &basic) in tableau.iter().zip(basis.iter()) {
        sol[basic] = row[n].clone();
    }
    Ok((-phase2_cost[n].clone(), sol))
}

/// Independently verifies an exact rational primal-dual witness for the GF(2) odd-cut LP.
pub fn verify_phi1_lp_dual_witness(
    d0: &GF2Matrix,
    residual: &[u8],
    cut_cycles: &[Vec<u8>],
    dual_y: &[Rational],
    primal_omega: &[Rational],
) -> (bool, Rational, Vec<Rational>) {
    let num_edges = d0.rows;
    if residual.len() != num_edges
        || primal_omega.len() != num_edges
        || cut_cycles.len() != dual_y.len()
    {
        return (false, Rational::zero(), Vec::new());
    }
    let bits: Vec<u8> = residual.iter().map(|&b| b & 1).collect();
    if primal_omega.iter().any(Signed::is_negative) {
        return (false, Rational::zero(), Vec::new());
    }

    let d0_t = d0.transpose();
    let mut z_vec = vec![Rational::zero(); num_edges];
    let one = ri(1);

    for (c_row, y_val) in cut_cycles.iter().zip(dual_y.iter()) {
        if y_val.is_negative() || c_row.len() != num_edges {
            return (false, Rational::zero(), Vec::new());
        }
        if c_row.iter().any(|&v| v > 1) {
            return (false, Rational::zero(), Vec::new());
        }
        if gf2_mat_vec(&d0_t, c_row).into_iter().any(|b| b != 0) {
            return (false, Rational::zero(), Vec::new());
        }
        if gf2_dot(c_row, &bits) != 1 {
            return (false, Rational::zero(), Vec::new());
        }
        let mut cut_lhs = Rational::zero();
        for e in 0..num_edges {
            if c_row[e] == 1 {
                cut_lhs += &primal_omega[e];
                z_vec[e] += y_val;
            }
        }
        if cut_lhs < one {
            return (false, Rational::zero(), Vec::new());
        }
    }

    if z_vec.iter().any(|ze| ze.is_negative() || *ze > one) {
        return (false, Rational::zero(), Vec::new());
    }

    let primal_obj: Rational = primal_omega.iter().fold(Rational::zero(), |a, b| a + b);
    let dual_obj: Rational = dual_y.iter().fold(Rational::zero(), |a, b| a + b);
    if primal_obj != dual_obj {
        return (false, primal_obj - dual_obj, z_vec);
    }
    (true, Rational::zero(), z_vec)
}

/// Solves the exact rational odd-parity-cut LP relaxation for $\Phi_1([r])$ and compares
/// $\lceil \Phi_1^{\mathrm{LP}} \rceil$ against the capped Gray-code coset upper bound.
pub fn certify_coset_weight_lp_dual(
    complex: &ChainComplexGf2,
    residual: &[u8],
    budget: u64,
) -> Result<Phi1LpDualReceipt, String> {
    if !complex.verify_boundary() {
        return Err("Complex is not nilpotent (d1 * d0 != 0)".into());
    }
    if residual.len() != complex.num_edges {
        return Err(format!(
            "residual length {} does not match complex edges {}",
            residual.len(),
            complex.num_edges
        ));
    }
    if budget == 0 {
        return Err("Coset search budget must be >= 1".into());
    }
    let bits: Vec<u8> = residual.iter().map(|&b| b & 1).collect();
    let proj = l1_harmonic_projection(&complex.d0, &bits, budget)?;
    let cycles = extract_odd_parity_cycles(&complex.d0, &bits, Some(&complex.d1))?;
    let num_edges = complex.num_edges;

    let (lp_val, dual_y, primal_omega, z_vec, verified, duality_gap) = if cycles.is_empty() {
        (
            Rational::zero(),
            Vec::new(),
            vec![Rational::zero(); num_edges],
            vec![Rational::zero(); num_edges],
            true,
            Rational::zero(),
        )
    } else {
        let num_cuts = cycles.len();
        let mut p_obj = vec![ri(1); num_edges];
        p_obj.extend(vec![Rational::zero(); num_cuts]);
        let mut p_rows = Vec::with_capacity(num_cuts);
        let p_rhs = vec![ri(1); num_cuts];
        for (i, cyc) in cycles.iter().enumerate() {
            let mut row: Vec<Rational> = cyc.iter().map(|&b| ri(i64::from(b))).collect();
            row.resize(num_edges + num_cuts, Rational::zero());
            row[num_edges + i] = ri(-1);
            p_rows.push(row);
        }
        let (primal_obj, p_sol) = solve_standard_min_lp(&p_obj, &p_rows, &p_rhs)?;
        let primal_omega = p_sol[..num_edges].to_vec();

        let mut d_obj = vec![ri(-1); num_cuts];
        d_obj.extend(vec![Rational::zero(); num_edges]);
        let mut d_rows = Vec::with_capacity(num_edges);
        let d_rhs = vec![ri(1); num_edges];
        for e in 0..num_edges {
            let mut row: Vec<Rational> = cycles.iter().map(|c| ri(i64::from(c[e]))).collect();
            row.resize(num_cuts + num_edges, Rational::zero());
            row[num_cuts + e] = ri(1);
            d_rows.push(row);
        }
        let (neg_dual_obj, d_sol) = solve_standard_min_lp(&d_obj, &d_rows, &d_rhs)?;
        let dual_obj = -neg_dual_obj;
        let dual_y = d_sol[..num_cuts].to_vec();
        if primal_obj != dual_obj {
            return Err(format!(
                "Exact rational LP duality gap nonzero: {primal_obj} vs {dual_obj}"
            ));
        }
        let (verified, duality_gap, z_vec) =
            verify_phi1_lp_dual_witness(&complex.d0, &bits, &cycles, &dual_y, &primal_omega);
        if !verified {
            return Err("Constructed LP dual witness failed independent verification".into());
        }
        (dual_obj, dual_y, primal_omega, z_vec, verified, duality_gap)
    };

    let lp_ceiling = rational_ceil(&lp_val)?;
    let lp_certifies_exact = lp_ceiling == proj.weight;
    let weight_i64 = i64::try_from(proj.weight)
        .map_err(|_| "Coset upper bound overflows i64".to_string())?;
    let exact_gap = ri(weight_i64) - &lp_val;

    Ok(Phi1LpDualReceipt {
        lp_lower_bound: lp_val,
        lp_ceiling,
        coset_upper_bound: proj.weight,
        coset_search_exact: proj.exact,
        lp_certifies_exact,
        exact_gap,
        duality_gap,
        dual_y,
        dual_edge_weights: z_vec,
        cut_cycles: cycles,
        primal_omega,
        dual_verified: verified,
        authority_effect: "None".into(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::harmonic::DEFAULT_BUDGET;
    use crate::tetron::{build_tetron_array, logical_class_representative, Axis, Topology};

    #[test]
    fn lp_dual_certifies_3x4_torus_and_coboundary() {
        let (complex, report) = build_tetron_array(3, 4, Topology::Torus).unwrap();
        let col = logical_class_representative(&report, Axis::Column, 0);
        let col_rcpt = certify_coset_weight_lp_dual(&complex, &col, DEFAULT_BUDGET).unwrap();
        assert!(col_rcpt.dual_verified);
        assert_eq!(col_rcpt.duality_gap, Rational::zero());
        assert_eq!(col_rcpt.lp_lower_bound, ri(3));
        assert_eq!(col_rcpt.lp_ceiling, 3);
        assert_eq!(col_rcpt.coset_upper_bound, 3);
        assert!(col_rcpt.lp_certifies_exact);
        assert_eq!(col_rcpt.exact_gap, Rational::zero());

        let row = logical_class_representative(&report, Axis::Row, 0);
        let row_rcpt = certify_coset_weight_lp_dual(&complex, &row, DEFAULT_BUDGET).unwrap();
        assert!(row_rcpt.dual_verified);
        assert_eq!(row_rcpt.lp_lower_bound, ri(4));
        assert_eq!(row_rcpt.coset_upper_bound, 4);
        assert!(row_rcpt.lp_certifies_exact);

        let coboundary: Vec<u8> = complex
            .d0
            .data
            .iter()
            .map(|r| r[0] ^ r[2])
            .collect();
        let zero_rcpt =
            certify_coset_weight_lp_dual(&complex, &coboundary, DEFAULT_BUDGET).unwrap();
        assert!(zero_rcpt.dual_verified);
        assert_eq!(zero_rcpt.lp_lower_bound, Rational::zero());
        assert_eq!(zero_rcpt.coset_upper_bound, 0);
        assert!(zero_rcpt.lp_certifies_exact);
    }

    #[test]
    fn lp_dual_certifies_6x6_torus_beyond_budget() {
        let (complex, report) = build_tetron_array(6, 6, Topology::Torus).unwrap();
        let col = logical_class_representative(&report, Axis::Column, 0);
        let rcpt = certify_coset_weight_lp_dual(&complex, &col, 16).unwrap();
        assert!(!rcpt.coset_search_exact);
        assert!(rcpt.dual_verified);
        assert_eq!(rcpt.duality_gap, Rational::zero());
        assert_eq!(rcpt.lp_lower_bound, ri(6));
        assert_eq!(rcpt.lp_ceiling, 6);
        assert_eq!(rcpt.coset_upper_bound, 6);
        assert!(rcpt.lp_certifies_exact);
        assert_eq!(rcpt.exact_gap, Rational::zero());
    }

    #[test]
    fn lp_dual_negative_control_rejects_corrupted_witness() {
        let (complex, report) = build_tetron_array(3, 3, Topology::Torus).unwrap();
        let col = logical_class_representative(&report, Axis::Column, 0);
        let rcpt = certify_coset_weight_lp_dual(&complex, &col, DEFAULT_BUDGET).unwrap();
        let bad_cycles = vec![vec![1u8; complex.num_edges]];
        let (ok, _, _) = verify_phi1_lp_dual_witness(
            &complex.d0,
            &col,
            &bad_cycles,
            &[rcpt.lp_lower_bound],
            &rcpt.primal_omega,
        );
        assert!(!ok);
        assert!(certify_coset_weight_lp_dual(&complex, &col, 0).is_err());
    }
}
