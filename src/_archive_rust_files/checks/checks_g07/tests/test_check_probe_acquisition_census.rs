//! Tests for the probe-acquisition census (former tests/test_check_probe_acquisition_census.py).
//! FINITE_COMPUTATION, n <= 6.

use checks_g07::check_probe_acquisition_census as m;
use std::sync::OnceLock;

fn result() -> &'static m::Report {
    static R: OnceLock<m::Report> = OnceLock::new();
    R.get_or_init(|| m::run_checks(&m::expected()))
}

#[test]
fn control_n3() {
    let ps = m::partitions(3);
    let allp: Vec<usize> = (0..ps.len()).collect();
    assert_eq!(ps.len(), 5);
    assert!(ps.iter().all(|p| m::acquires(3, &allp, &m::complete_table(3, p))));
    assert_eq!(m::value_masks(3, &allp).0, 3);
    assert_eq!(m::value_transcripts(3, &allp).0, 3);
}

#[test]
fn negative_cases_all_refused() {
    for (name, ok) in m::negative_cases() {
        assert!(ok, "{name}");
    }
}

#[test]
fn short_table_leaves_two() {
    let (missing, _tr, cons) = m::short_table_case(3);
    assert_eq!(missing, (1, 2));
    assert_eq!(cons.len(), 2);
}

#[test]
fn counts_equal_expected() {
    let r = result();
    let e = m::expected();
    assert!(r.ok, "{:?}", r.mismatches);
    assert_eq!(r.census.unpromised, e.unpromised);
    assert_eq!(r.census.exactly, e.exactly);
    assert_eq!(r.census.at_most, e.at_most);
    assert!(r.census.path2_disagreements.is_empty());
}

#[test]
fn half_square() {
    for n in 1..7i64 {
        assert_eq!(result().census.unpromised[&n.to_string()], n * (n - 1) / 2);
    }
}

#[test]
fn diagonal_zero_vs_promised() {
    for n in 2..7usize {
        assert_eq!(result().census.exactly[&format!("{n},{n}")], 0);
        assert!(m::promised_count(n, n) > 0);
    }
}

#[test]
fn main_prints_pass() {
    let (text, code) = m::run_main();
    assert_eq!(code, 0);
    assert!(text.contains("PASS"));
    assert!(text.contains("FINITE_COMPUTATION"));
}

#[test]
fn mutation() {
    for (tab, key) in [("unpromised", "4"), ("exactly", "5,3"), ("at_most", "6,4")] {
        let mut e = m::expected();
        let t = match tab {
            "unpromised" => &mut e.unpromised,
            "exactly" => &mut e.exactly,
            _ => &mut e.at_most,
        };
        *t.get_mut(key).unwrap() += 1;
        let r = m::run_checks(&e);
        assert!(!r.ok);
        assert!(r.mismatches.iter().any(|x| x.count == format!("{tab}[{key}]")));
    }
    for key in ["cost", "cost_path2", "at_most_cells_equal_promised"] {
        let mut e = m::expected();
        match key {
            "cost" => e.cost += 1,
            "cost_path2" => e.cost_path2 += 1,
            _ => e.at_most_cells_equal_promised += 1,
        }
        let r = m::run_checks(&e);
        assert!(!r.ok);
        assert!(r.mismatches.iter().any(|x| x.count == key));
    }
}

// ---------------------------------------------------------------- Wave-7 extensions (OWE-18 & OWE-19)

fn closure_eval_pair(transcript: &[((usize, usize), bool)], x: usize, y: usize) -> bool {
    if x == y {
        return true;
    }
    let max_idx = transcript
        .iter()
        .map(|&((a, b), _)| a.max(b))
        .max()
        .unwrap_or(0)
        .max(x.max(y));
    let mut parent: Vec<usize> = (0..=max_idx).collect();
    for _ in 0..transcript.len() {
        for &((a, b), same) in transcript {
            if same {
                let pa = parent[a];
                let pb = parent[b];
                if pa != pb {
                    let target = pb;
                    for v in &mut parent {
                        if *v == pa {
                            *v = target;
                        }
                    }
                }
            }
        }
    }
    parent[x] == parent[y]
}

fn same_t_pair(transcript: &[((usize, usize), bool)], x: usize, y: usize) -> bool {
    if x == y {
        return true;
    }
    transcript
        .iter()
        .any(|&((a, b), same)| same && ((a == x && b == y) || (a == y && b == x)))
}

fn is_sharp_partition(
    n: usize,
    eval_fn: impl Fn(usize, usize) -> bool,
    partition: &[u8],
) -> bool {
    for x in 0..n {
        for y in 0..n {
            if eval_fn(x, y) != (partition[x] == partition[y]) {
                return false;
            }
        }
    }
    true
}

#[test]
fn closure_eval_characterizes_fixes_and_separates_same_t() {
    // 1. Transitive chain fixture matching `sameT_not_sharp_on_transitive_chain`
    let chain = vec![((0, 1), true), ((1, 2), true)];
    let ps3 = m::partitions(3);
    let all3: Vec<usize> = (0..ps3.len()).collect();
    let cons = m::consistent_members(&ps3, &all3, &chain);
    assert_eq!(cons.len(), 1);
    assert!(m::acquires(3, &all3, &chain));
    let unique_p = &ps3[cons[0]];
    assert!(is_sharp_partition(3, |x, y| closure_eval_pair(&chain, x, y), unique_p));
    assert!(!is_sharp_partition(3, |x, y| same_t_pair(&chain, x, y), unique_p));

    // 2. Exhaustive characterization across all 2-edge and selected incomplete transcripts for n = 3, 4
    for n in [3usize, 4usize] {
        let ps = m::partitions(n);
        let all: Vec<usize> = (0..ps.len()).collect();
        let pairs = m::pairs_of(n);
        let mut transcripts_to_check: Vec<m::Transcript> = vec![vec![]];
        for &pr1 in &pairs {
            for b1 in [true, false] {
                transcripts_to_check.push(vec![(pr1, b1)]);
                for &pr2 in &pairs {
                    if pr2 != pr1 {
                        for b2 in [true, false] {
                            transcripts_to_check.push(vec![(pr1, b1), (pr2, b2)]);
                        }
                    }
                }
            }
        }
        let (_missing, short_tr, _cons) = m::short_table_case(n);
        transcripts_to_check.push(short_tr);
        for p in &ps {
            transcripts_to_check.push(m::complete_table(n, p));
        }

        for tr in transcripts_to_check {
            let cons_tr = m::consistent_members(&ps, &all, &tr);
            let fixes = cons_tr.len() <= 1;
            let closure_sharp_all = cons_tr
                .iter()
                .all(|&idx| is_sharp_partition(n, |x, y| closure_eval_pair(&tr, x, y), &ps[idx]));
            assert_eq!(fixes, closure_sharp_all, "n={n}, tr={tr:?}");
        }
    }
}

fn run_promised_proto(n: usize, big_n: usize, partition: &[u8]) -> (Vec<usize>, usize) {
    assert!(1 <= big_n && big_n <= n);
    let mut reps: Vec<usize> = Vec::new();
    let mut cls = vec![0usize; n];
    let mut probes = 0usize;
    for m_idx in 0..n {
        let cands_len = if reps.len() < big_n { reps.len() } else { big_n - 1 };
        let mut matched: Option<usize> = None;
        for &r in &reps[..cands_len] {
            probes += 1;
            if partition[m_idx] == partition[r] {
                matched = Some(r);
                break;
            }
        }
        if let Some(r) = matched {
            cls[m_idx] = r;
        } else if reps.len() < big_n {
            reps.push(m_idx);
            cls[m_idx] = m_idx;
        } else {
            cls[m_idx] = reps[big_n - 1];
        }
    }
    (cls, probes)
}

#[test]
fn promised_proto_exhaustively_acquires_up_to_n7() {
    for n in 1..=7usize {
        let ps = m::partitions(n);
        if n == 7 {
            assert_eq!(ps.len(), 877);
        }
        for big_n in 1..=n {
            let budget = m::promised_count(n, big_n) as usize;
            let mut tested_promised = 0usize;
            for p in &ps {
                let nc = m::class_count(p);
                let (cls, probes) = run_promised_proto(n, big_n, p);
                assert!(probes <= budget, "n={n}, N={big_n}, probes={probes}, budget={budget}");
                let sharp = is_sharp_partition(n, |x, y| cls[x] == cls[y], p);
                if nc <= big_n {
                    tested_promised += 1;
                    assert!(sharp, "promised protocol failed for n={n}, N={big_n}, p={p:?}");
                }
            }
            assert!(tested_promised > 0);
        }
    }
    // Negative control: violating AtMostClasses (3 classes under N = 2 promise at n = 3)
    let p_three = vec![0u8, 1u8, 2u8];
    let (cls, _probes) = run_promised_proto(3, 2, &p_three);
    assert!(!is_sharp_partition(3, |x, y| cls[x] == cls[y], &p_three));
}

#[test]
fn n7_bitmask_minimax_matches_promised_for_small_n_classes() {
    use std::collections::HashMap;

    const WORDS: usize = 14; // 14 * 64 = 896 >= B_7 = 877
    type WideMask = [u64; WORDS];

    fn w_and(a: &WideMask, b: &WideMask) -> WideMask {
        let mut out = [0u64; WORDS];
        for i in 0..WORDS {
            out[i] = a[i] & b[i];
        }
        out
    }
    fn w_andnot(a: &WideMask, b: &WideMask) -> WideMask {
        let mut out = [0u64; WORDS];
        for i in 0..WORDS {
            out[i] = a[i] & !b[i];
        }
        out
    }
    fn w_count(a: &WideMask) -> u32 {
        a.iter().map(|w| w.count_ones()).sum()
    }
    fn val_wide(s: WideMask, same: &[WideMask], memo: &mut HashMap<WideMask, u32>) -> u32 {
        let count = w_count(&s);
        if count <= 1 {
            return 0;
        }
        if let Some(&v) = memo.get(&s) {
            return v;
        }
        let floor = 32 - (count - 1).leading_zeros();
        let mut best: Option<u32> = None;
        for m_mask in same {
            let a = w_and(&s, m_mask);
            let b = w_andnot(&s, m_mask);
            if w_count(&a) == 0 || w_count(&b) == 0 {
                continue;
            }
            let v = 1 + val_wide(a, same, memo).max(val_wide(b, same, memo));
            if best.is_none_or(|x| v < x) {
                best = Some(v);
                if v == floor {
                    break;
                }
            }
        }
        let res = best.expect("distinct partitions differ on some pair");
        memo.insert(s, res);
        res
    }

    let n = 7usize;
    let ps = m::partitions(n);
    assert_eq!(ps.len(), 877);
    let same: Vec<WideMask> = m::pairs_of(n)
        .into_iter()
        .map(|(x, y)| {
            let mut mask = [0u64; WORDS];
            for (idx, p) in ps.iter().enumerate() {
                if p[x] == p[y] {
                    mask[idx / 64] |= 1u64 << (idx % 64);
                }
            }
            mask
        })
        .collect();

    let mask_of = |pred: &dyn Fn(&[u8]) -> bool| -> (WideMask, usize) {
        let mut mask = [0u64; WORDS];
        let mut count = 0usize;
        for (idx, p) in ps.iter().enumerate() {
            if pred(p) {
                mask[idx / 64] |= 1u64 << (idx % 64);
                count += 1;
            }
        }
        (mask, count)
    };

    let (le1, c_le1) = mask_of(&|p| m::class_count(p) <= 1);
    let (le2, c_le2) = mask_of(&|p| m::class_count(p) <= 2);
    let (eq2, c_eq2) = mask_of(&|p| m::class_count(p) == 2);
    let (eq7, c_eq7) = mask_of(&|p| m::class_count(p) == 7);
    assert_eq!((c_le1, c_le2, c_eq2, c_eq7), (1, 64, 63, 1));

    let mut memo = HashMap::new();
    assert_eq!(val_wide(le1, &same, &mut memo) as i64, 0);
    assert_eq!(val_wide(le2, &same, &mut memo) as i64, 6);
    assert_eq!(6, m::promised_count(7, 2));
    assert_eq!(val_wide(eq2, &same, &mut memo) as i64, 6);
    assert_eq!(val_wide(eq7, &same, &mut memo) as i64, 0);
}
