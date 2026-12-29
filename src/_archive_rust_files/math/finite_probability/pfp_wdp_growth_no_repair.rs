//! Growth does not repair a quotient residual: restriction, attachment and edits on small graph windows.
//!
//! Exact BigRational replay of `code/python/src/qm/pfp_wdp_growth_no_repair.py` for PFP batch 01, node
//! PG-WDP-GROWTH-NO-REPAIR. Scope: weighted-L1 graph windows with positive integer weights; the operations are
//! restrict (edge subset, optional new weights), attach (2-cell rows), edit_h, edit_w. No other norms, no equal-weight
//! subdivision, no complex coefficients. AuthorityEffect: None.
pub use crate::pfp_wdp_degree1_window::{
    cochain_defect, d0_rows, diag_class, dual_y, gamma2, parse_window, phi1, phi1_x, rank, witness,
    Window,
};
use crate::pfp_wdp_degree1_window::{fs, ints};
use num_rational::BigRational;

/// A window plus one operation.
pub struct Pair {
    pub a: Window,
    pub kind: String,
    pub arg: String,
}

/// Parse `id nv edges w d1 h kind arg` (the fields after the `pair` token).
pub fn parse_pair<'a>(parts: impl Iterator<Item = &'a str>) -> Option<Pair> {
    let fields: Vec<&str> = parts.collect();
    if fields.len() != 8 {
        return None;
    }
    let a = parse_window(fields[..6].iter().copied())?;
    Some(Pair { a, kind: fields[6].to_string(), arg: fields[7].to_string() })
}

/// The second window of a pair: (nv, edges, w, d1, h).
pub fn derive_b(p: &Pair) -> Option<(usize, Vec<(usize, usize)>, Vec<i64>, Vec<Vec<i64>>, Vec<i64>)> {
    let a = &p.a;
    match p.kind.as_str() {
        "restrict" => {
            let (keep_s, neww) = p.arg.split_once('|')?;
            let keep: Vec<usize> = keep_s.split(',').map(|x| x.parse().ok()).collect::<Option<Vec<_>>>()?;
            if keep.iter().any(|&i| i >= a.edges.len()) {
                return None;
            }
            let rows: Vec<Vec<i64>> = a
                .d1
                .iter()
                .filter(|row| (0..a.edges.len()).all(|e| keep.contains(&e) || row[e] == 0))
                .map(|row| keep.iter().map(|&i| row[i]).collect())
                .collect();
            let wb = if neww == "-" { keep.iter().map(|&i| a.w[i]).collect() } else { ints(neww)? };
            Some((a.nv, keep.iter().map(|&i| a.edges[i]).collect(), wb, rows, keep.iter().map(|&i| a.h[i]).collect()))
        }
        "attach" => {
            let mut d1 = a.d1.clone();
            for r in p.arg.split(';') {
                d1.push(ints(r)?);
            }
            Some((a.nv, a.edges.clone(), a.w.clone(), d1, a.h.clone()))
        }
        "edit_h" => Some((a.nv, a.edges.clone(), a.w.clone(), a.d1.clone(), ints(&p.arg)?)),
        "edit_w" => Some((a.nv, a.edges.clone(), ints(&p.arg)?, a.d1.clone(), a.h.clone())),
        _ => None,
    }
}

struct Side {
    ok: bool,
    phi: BigRational,
    gam: Option<BigRational>,
    cls: &'static str,
    wit: String,
}

fn side(nv: usize, edges: &[(usize, usize)], w: &[i64], d1: &[Vec<i64>], h: &[i64]) -> Side {
    let ok = cochain_defect(nv, edges, d1).is_none();
    let (phi, wit) = witness(nv, edges, w, h);
    let gam = gamma2(d1, h);
    let cls = if ok { diag_class(&phi, &gam) } else { "NotAWindow" };
    Side { ok, phi, gam: if ok { Some(gam) } else { None }, cls, wit }
}

fn verdict(kind: &str, b: &Side, a: &Side) -> &'static str {
    match kind {
        "restrict" => {
            if b.phi <= a.phi {
                "sub_phi_le"
            } else {
                "sub_phi_gt"
            }
        }
        "attach" => {
            if !b.ok {
                "attach_not_a_window"
            } else if b.phi != a.phi {
                "attach_phi_changed"
            } else if b.gam > a.gam {
                "phi_equal_gamma_up"
            } else {
                "phi_equal_gamma_same"
            }
        }
        _ => {
            if b.phi < a.phi {
                "phi_lower"
            } else if b.phi == a.phi {
                "phi_same"
            } else {
                "phi_higher"
            }
        }
    }
}

fn opt_fs(x: &Option<BigRational>) -> String {
    x.as_ref().map_or("-".to_string(), fs)
}

/// Wire line for one pair, identical to the Python `wire_lines` format.
pub fn line(p: &Pair) -> Option<String> {
    let a = &p.a;
    let sa = side(a.nv, &a.edges, &a.w, &a.d1, &a.h);
    let (nvb, eb, wb, db, hb) = derive_b(p)?;
    let sb = side(nvb, &eb, &wb, &db, &hb);
    Some(format!(
        "pair\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        a.id,
        p.kind,
        a.edges.len(),
        eb.len(),
        a.d1.len(),
        db.len(),
        sa.ok as i32,
        sb.ok as i32,
        fs(&sa.phi),
        fs(&sb.phi),
        opt_fs(&sa.gam),
        opt_fs(&sb.gam),
        sa.cls,
        sb.cls,
        verdict(&p.kind, &sb, &sa),
        sa.wit,
        sb.wit
    ))
}

/// Replay one tab-separated public-input line `pair\tid\tnv\tedges\tw\td1\th\tkind\targ`.
pub fn replay(input: &str) -> Option<String> {
    let mut parts = input.split('\t');
    if parts.next()? != "pair" {
        return None;
    }
    let p = parse_pair(parts)?;
    let a = &p.a;
    if a.nv == 0 || a.edges.iter().any(|&(s, t)| s >= a.nv || t >= a.nv) || a.d1.iter().any(|r| r.len() != a.edges.len()) || a.w.iter().any(|&x| x <= 0) {
        return None;
    }
    let (_, eb, wb, db, hb) = derive_b(&p)?;
    if eb.is_empty() || wb.len() != eb.len() || hb.len() != eb.len() || db.iter().any(|r| r.len() != eb.len()) || wb.iter().any(|&x| x <= 0) {
        return None;
    }
    line(&p)
}

#[cfg(test)]
mod tests {
    use super::*;

    const TRI: &str = "3\t0>1,1>2,0>2\t1,1,1";

    #[test]
    fn pfp_wdp_growth_no_repair_attachment_keeps_phi1_and_raises_gamma2() {
        let l = replay(&format!("pair\tt\t{}\t-\t1,0,0\tattach\t1,1,-1", TRI)).unwrap();
        assert_eq!(
            l,
            "pair\tt\tattach\t3\t3\t0\t1\t1\t1\t1\t1\t0\t1\tClosedResidual\tActiveClosureFailure\tphi_equal_gamma_up\tx=-1,0,0|y=1,1,-1\tx=-1,0,0|y=1,1,-1"
        );
    }

    #[test]
    fn pfp_wdp_growth_no_repair_rescaled_weights_obstruction() {
        let tsv = "pair\tp\t2\t0>1,0>1,0>1\t2,2,2\t1,-1,0\t1,-1,0\trestrict\t0,1|3,3";
        let l = replay(tsv).unwrap();
        assert!(l.contains("\t4\t6\t2\t2\tActiveClosureFailure\tActiveClosureFailure\tsub_phi_gt\t"), "{}", l);
        let ok = replay("pair\tp\t2\t0>1,0>1,0>1\t2,2,2\t1,-1,0\t1,-1,0\trestrict\t0,1|-").unwrap();
        assert!(ok.contains("\tsub_phi_le\t"));
    }

    #[test]
    fn pfp_wdp_growth_no_repair_restriction_monotone_on_all_k4_edge_subsets() {
        let edges = "0>1,0>2,0>3,1>2,1>3,2>3";
        let d1 = "1,-1,0,1,0,0;1,0,-1,0,1,0;0,1,-1,0,0,1;0,0,0,1,-1,1";
        let hs = ["1,0,2,1,0,1", "2,-1,0,1,1,-1", "0,0,1,-1,0,0"];
        for h in hs {
            for mask in 1u32..64 {
                let keep: Vec<String> = (0..6).filter(|i| mask & (1 << i) != 0).map(|i| i.to_string()).collect();
                let tsv = format!("pair\tk\t4\t{}\t1,1,1,1,1,1\t{}\t{}\trestrict\t{}|-", edges, d1, h, keep.join(","));
                let l = replay(&tsv).unwrap();
                let cols: Vec<&str> = l.split('\t').collect();
                assert_eq!(cols[15], "sub_phi_le", "{} {}", h, mask);
            }
        }
    }

    #[test]
    fn pfp_wdp_growth_no_repair_invalid_row_and_malformed_input() {
        let l = replay(&format!("pair\tt\t{}\t-\t1,0,0\tattach\t1,0,0", TRI)).unwrap();
        let cols: Vec<&str> = l.split('\t').collect();
        assert_eq!((cols[12], cols[14], cols[15]), ("-", "NotAWindow", "attach_not_a_window"));
        assert!(replay("pair\tbad").is_none());
        assert!(replay(&format!("pair\tt\t{}\t-\t1,0,0\trestrict\t7|-", TRI)).is_none());
        assert!(replay("window\tx").is_none());
    }
}
