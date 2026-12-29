//! The exact sequence 0 -> H1 -> Q1 -> im d1 -> 0, its splitting freedom and the bound Gamma2 <= ||d1|| Phi1.
//!
//! Exact BigRational replay of `code/python/src/qm/pfp_wdp_quotient_sequence.py` for PFP batch 01, node
//! PG-WDP-QUOTIENT-EXACT-SEQUENCE. Scope: graph windows with non-negative integer weights (weight 0 is a
//! hypothesis-violating seminorm control), integer d1 rows, integer cochain. ||d1|| is the J-to-L1 operator norm
//! (largest column sum over weight). No other norms, no complex coefficients, no derivation of the window.
//! AuthorityEffect: None.
pub use crate::pfp_wdp_degree1_window::{
    cochain_defect, d0_rows, diag_class, dual_y, gamma2, parse_window, phi1, phi1_x, rank, witness,
    Window,
};
use crate::pfp_wdp_degree1_window::fs;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

/// Is h in the column space of d0? (rank of the augmented matrix equals rank d0)
fn class_zero(nv: usize, edges: &[(usize, usize)], h: &[i64]) -> bool {
    let d0 = d0_rows(nv, edges);
    let aug: Vec<Vec<i64>> = d0
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.push(h[i]);
            r
        })
        .collect();
    rank(&aug) == rank(&d0)
}

/// Least c with ||d1 v||_1 <= c ||v||_J: largest column-sum/weight ratio; None when a null-weight edge has a nonzero column.
fn opnorm(d1: &[Vec<i64>], w: &[i64]) -> Option<BigRational> {
    let mut best = BigRational::zero();
    for (e, &we) in w.iter().enumerate() {
        let col: i64 = d1.iter().map(|row| row[e].abs()).sum();
        if we == 0 {
            if col > 0 {
                return None;
            }
        } else {
            let ratio = BigRational::new(BigInt::from(col), BigInt::from(we));
            if ratio > best {
                best = ratio;
            }
        }
    }
    Some(best)
}

fn cell(b: bool) -> String {
    (b as i32).to_string()
}

fn opt_cell(b: Option<bool>) -> String {
    b.map_or("-".to_string(), cell)
}

/// Wire line for one window, identical to the Python `wire_lines` format.
pub fn line(c: &Window) -> String {
    let m = c.edges.len();
    let r0 = rank(&d0_rows(c.nv, &c.edges));
    let r1 = if c.d1.is_empty() { 0 } else { rank(&c.d1) };
    let ok = cochain_defect(c.nv, &c.edges, &c.d1).is_none();
    let (phi, wit) = witness(c.nv, &c.edges, &c.w, &c.h);
    let gam = gamma2(&c.d1, &c.h);
    let zero = class_zero(c.nv, &c.edges, &c.h);
    let dim_h1 = if ok { Some(m - r1 - r0) } else { None };
    let section = dim_h1.map(|d| d * r1);
    let op = opnorm(&c.d1, &c.w);
    let classes = [phi.is_zero(), phi > BigRational::zero() && gam.is_zero(), phi > BigRational::zero() && !gam.is_zero()];
    let hit = classes.iter().filter(|&&x| x).count();
    let diag = if ok { diag_class(&phi, &gam) } else { "NotAWindow" };
    let bound = if ok { op.as_ref().map(|o| gam <= o.clone() * phi.clone()) } else { None };
    let cols: Vec<String> = vec![
        "seq".to_string(),
        c.id.clone(),
        cell(ok),
        m.to_string(),
        r0.to_string(),
        r1.to_string(),
        (m - r0).to_string(),
        dim_h1.map_or("-".to_string(), |d| d.to_string()),
        r1.to_string(),
        opt_cell(if ok { Some(m - r0 == dim_h1.unwrap() + r1) } else { None }),
        section.map_or("-".to_string(), |s| s.to_string()),
        opt_cell(section.map(|s| s == 0)),
        cell(zero),
        cell(c.w.iter().all(|&x| x > 0)),
        fs(&phi),
        if ok { fs(&gam) } else { "-".to_string() },
        diag.to_string(),
        if ok { hit.to_string() } else { "-".to_string() },
        op.as_ref().map_or("-".to_string(), fs),
        opt_cell(bound),
        cell(phi.is_zero() == zero),
        wit,
    ];
    cols.join("\t")
}

/// Replay one tab-separated public-input line `window\tid\tnv\tedges\tw\td1\th`.
pub fn replay(input: &str) -> Option<String> {
    let mut parts = input.split('\t');
    if parts.next()? != "window" {
        return None;
    }
    let c = parse_window(parts)?;
    if c.nv == 0 || c.edges.is_empty() || c.edges.iter().any(|&(s, t)| s >= c.nv || t >= c.nv) || c.d1.iter().any(|r| r.len() != c.edges.len()) || c.w.iter().any(|&x| x < 0) {
        return None;
    }
    Some(line(&c))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pfp_wdp_quotient_sequence_filled_triangle_row() {
        let l = replay("window\tt\t3\t0>1,1>2,0>2\t1,1,1\t1,1,-1\t1,1,0").unwrap();
        assert_eq!(l, "seq\tt\t1\t3\t2\t1\t1\t0\t1\t1\t0\t1\t0\t1\t2\t2\tActiveClosureFailure\t1\t1\t1\t1\tx=-2,-1,0|y=1,1,-1");
    }

    #[test]
    fn pfp_wdp_quotient_sequence_splitting_freedom_and_bound() {
        // two disjoint triangles, one filled: dim H1 = dim im d1 = 1, one-parameter family of sections
        let l = replay("window\tm\t6\t0>1,1>2,0>2,3>4,4>5,3>5\t1,1,1,1,1,1\t1,1,-1,0,0,0\t1,1,0,1,0,0").unwrap();
        let cols: Vec<&str> = l.split('\t').collect();
        assert_eq!((cols[7], cols[8], cols[10], cols[11]), ("1", "1", "1", "0"));
        // the column (1,1,1) has largest entry 1 but J-to-L1 norm 3: the bound is tight, not violated
        let loop3 = replay("window\tl\t1\t0>0\t1\t1;1;1\t1").unwrap();
        let cols: Vec<&str> = loop3.split('\t').collect();
        assert_eq!((cols[14], cols[15], cols[18], cols[19]), ("1", "3", "3", "1"));
    }

    #[test]
    fn pfp_wdp_quotient_sequence_refusal_seminorm_and_malformed() {
        let refused = replay("window\tv\t2\t0>1\t1\t1\t2").unwrap();
        assert_eq!(refused, "seq\tv\t0\t1\t1\t1\t0\t-\t1\t-\t-\t-\t1\t1\t0\t-\tNotAWindow\t-\t1\t-\t1\tx=-2,0|y=0");
        let semi = replay("window\ts\t3\t0>1,1>2,0>2\t0,1,1\t-\t1,0,0").unwrap();
        assert!(semi.contains("\tExactClass\t"));
        let cols: Vec<&str> = semi.split('\t').collect();
        assert_eq!((cols[12], cols[13], cols[20]), ("0", "0", "0"));
        assert!(replay("window\tbad\t2\t0>1\t-1\t-\t1").is_none());
        assert!(replay("seq\tx").is_none());
    }

    #[test]
    fn pfp_wdp_quotient_sequence_weighted_norm_is_column_over_weight() {
        let heavy = replay("window\th\t3\t0>1,1>2,0>2\t3,3,3\t1,1,-1\t1,1,0").unwrap();
        let cols: Vec<&str> = heavy.split('\t').collect();
        assert_eq!((cols[14], cols[15], cols[18]), ("6", "2", "1/3"));
        assert_eq!(opnorm(&[vec![1, 1, -1]], &[3, 3, 3]), Some(BigRational::new(BigInt::from(1), BigInt::from(3))));
        assert_eq!(opnorm(&[vec![1, 1, -1]], &[0, 1, 1]), None);
    }
}
