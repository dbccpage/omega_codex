//! Finite computation: worst-case equality-probe cost of acquiring a partition, for the
//! family of all partitions, the family "exactly N classes" and the family "at most N
//! classes". Port of the former `scripts/check_probe_acquisition_census.py`.
//!
//! What is computed. An actor on n points is known only through equality probes: the
//! probe (i, j) answers whether the actor treats i and j as the same, and the actor's
//! capability is the partition of {0..n-1} it induces. A strategy is adaptive. A
//! transcript ACQUIRES the actor within a family when at most one partition of the family
//! is consistent with the answers. TASK: determine the partition. COMPARISON CLASS: all
//! adaptive equality-probe strategies. COST MEASURE of the reported value: the number of
//! probes in the worst case over the actors of the family (the game value).
//!
//! Each value is computed by two code paths: (i) memoised minimax over bitmask sets of
//! still-consistent partitions (n <= 6); (ii) a recursion over explicit transcripts that
//! recomputes the consistent members from the partitions themselves (n <= 5). Every
//! disagreement is reported. The independence is of the search only: both paths share the
//! generator [`partitions`], so an error there would affect both.
//!
//! Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
//! research/actor_institution/{model.py, verify.py, CLAIMS.md, RECEIPT.md, input.json,
//! tests/test_model.py}; written anew from what those files compute.
//!
//! The reported `cost` is the number of distinct consistent-family states visited by
//! path (i), summed over all families and all n; `cost_path2` is the same for path (ii).
//! Neither is a bound on any strategy's probe count.
//!
//! A pass shows, at the bound only: the game value of the family of all partitions equals
//! n(n-1)/2 for n = 1..6; the exactly-N value is 0 on the diagonal n = N (a one-member
//! family), which differs from the promised count N(N-1)/2 for N = 2..6; the stated
//! tables, including that the at-most-N table equals N(N-1)/2 + (n-N)(N-1) in all 21
//! cells with n <= 6 (an observation, no closed form asserted); the two paths agree for
//! n <= 5; the negative cases are refused. The n = 3 negative case covers fixed
//! (non-adaptive) probe orders only.
//! A pass does not show: any value for n >= 7; any closed form for the "at most N" or the
//! "exactly N, N < n" families; the statement for every n; anything about probe grammars
//! other than pair-equality probes.
//!
//! Omega Lean module: fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean (node DER-122). The
//! module states Sharp evaluators over actors Nat -> Nat; here the actor is its induced
//! partition and acquisition is the module's Fixes reading. The values n(n-1)/2 agree
//! numerically with acquisition_cost_exact, and the n = N = 2 value 0 with
//! promised_count_refuted; this check does not instantiate those theorems.
//!
//! AuthorityEffect: None; finite integer check.

use crate::pyjson::{obj, Style, J};
use std::collections::{BTreeMap, HashMap};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOUND_PATH1: usize = 6;
pub const BOUND_PATH2: usize = 5;
pub const BOUND: &str = "n <= 6 points for the minimax over consistent-partition sets; n <= 5 for the \
transcript recursion; negative cases at n <= 4";

pub type Partition = Vec<u8>;
pub type Pair = (usize, usize);
pub type Transcript = Vec<(Pair, bool)>;

/// All set partitions of 0..n-1 as restricted growth strings.
pub fn partitions(n: usize) -> Vec<Partition> {
    fn go(n: usize, prefix: &mut Vec<u8>, used: u8, out: &mut Vec<Partition>) {
        if prefix.len() == n {
            out.push(prefix.clone());
            return;
        }
        for c in 0..=used {
            prefix.push(c);
            go(n, prefix, used.max(c + 1), out);
            prefix.pop();
        }
    }
    let mut out = Vec::new();
    go(n, &mut Vec::new(), 0, &mut out);
    out
}

pub fn pairs_of(n: usize) -> Vec<Pair> {
    let mut out = Vec::new();
    for x in 0..n {
        for y in x + 1..n {
            out.push((x, y));
        }
    }
    out
}

pub fn class_count(p: &[u8]) -> usize {
    let mut seen: Vec<u8> = p.to_vec();
    seen.sort_unstable();
    seen.dedup();
    seen.len()
}

/// A named family of partitions of n points.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FamKey {
    All,
    Eq(usize),
    Le(usize),
}

impl FamKey {
    /// The key as the Python script printed it (`all`, `('eq', 3)`).
    pub fn py_str(&self) -> String {
        match self {
            FamKey::All => "all".to_string(),
            FamKey::Eq(n) => format!("('eq', {n})"),
            FamKey::Le(n) => format!("('le', {n})"),
        }
    }
}

/// The partitions of n points and the named families as lists of partition indices.
pub fn families(n: usize) -> (Vec<Partition>, Vec<(FamKey, Vec<usize>)>) {
    let ps = partitions(n);
    let mut fam = vec![(FamKey::All, (0..ps.len()).collect::<Vec<_>>())];
    for big_n in 1..=n {
        fam.push((FamKey::Eq(big_n), (0..ps.len()).filter(|&i| class_count(&ps[i]) == big_n).collect()));
        fam.push((FamKey::Le(big_n), (0..ps.len()).filter(|&i| class_count(&ps[i]) <= big_n).collect()));
    }
    (ps, fam)
}

pub fn family(n: usize, key: FamKey) -> Vec<usize> {
    families(n).1.into_iter().find(|(k, _)| *k == key).map(|(_, m)| m).unwrap_or_default()
}

pub fn promised_count(n: usize, big_n: usize) -> i64 {
    (big_n * (big_n - 1) / 2 + (n - big_n) * (big_n - 1)) as i64
}

// ---------------------------------------------------------------- path (i): bitmask minimax

type Mask = [u64; 4];

fn m_and(a: &Mask, b: &Mask) -> Mask {
    [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]]
}
fn m_andnot(a: &Mask, b: &Mask) -> Mask {
    [a[0] & !b[0], a[1] & !b[1], a[2] & !b[2], a[3] & !b[3]]
}
fn m_count(a: &Mask) -> u32 {
    a.iter().map(|w| w.count_ones()).sum()
}
fn m_set(a: &mut Mask, i: usize) {
    a[i / 64] |= 1u64 << (i % 64);
}

fn val_masks(s: Mask, same: &[Mask], memo: &mut HashMap<Mask, u32>) -> u32 {
    let count = m_count(&s);
    if count <= 1 {
        return 0;
    }
    if let Some(&v) = memo.get(&s) {
        return v;
    }
    // each probe splits into at most two parts
    let floor = 32 - (count - 1).leading_zeros();
    let mut best: Option<u32> = None;
    for m in same {
        let a = m_and(&s, m);
        let b = m_andnot(&s, m);
        if m_count(&a) == 0 || m_count(&b) == 0 {
            continue;
        }
        let v = 1 + val_masks(a, same, memo).max(val_masks(b, same, memo));
        if best.is_none_or(|x| v < x) {
            best = Some(v);
            if v == floor {
                break;
            }
        }
    }
    let best = best.expect("two distinct partitions differ on some pair");
    memo.insert(s, best);
    best
}

/// Game value for the family `members` (partition indices). Returns (value, states).
pub fn value_masks(n: usize, members: &[usize]) -> (u32, usize) {
    let ps = partitions(n);
    assert!(ps.len() <= 256, "bitmask path supports at most 256 partitions");
    let same: Vec<Mask> = pairs_of(n)
        .iter()
        .map(|&(x, y)| {
            let mut m = [0u64; 4];
            for (i, p) in ps.iter().enumerate() {
                if p[x] == p[y] {
                    m_set(&mut m, i);
                }
            }
            m
        })
        .collect();
    let mut start = [0u64; 4];
    for &i in members {
        m_set(&mut start, i);
    }
    let mut memo = HashMap::new();
    let v = val_masks(start, &same, &mut memo);
    (v, memo.len())
}

// ---------------------------------------------------------------- path (ii): transcripts

/// Members whose own equalities agree with every (pair, answer) entry.
pub fn consistent_members(ps: &[Partition], members: &[usize], transcript: &[(Pair, bool)]) -> Vec<usize> {
    members
        .iter()
        .copied()
        .filter(|&i| transcript.iter().all(|&((x, y), ans)| (ps[i][x] == ps[i][y]) == ans))
        .collect()
}

struct TranscriptSearch<'a> {
    ps: &'a [Partition],
    prs: &'a [Pair],
    members: &'a [usize],
    /// key: the transcript as a set of (pair, answer) entries, sorted.
    memo: HashMap<Vec<(Pair, bool)>, u32>,
}

impl TranscriptSearch<'_> {
    fn val(&mut self, t: &Transcript) -> u32 {
        let mut key = t.clone();
        key.sort();
        if let Some(&v) = self.memo.get(&key) {
            return v;
        }
        let cons = consistent_members(self.ps, self.members, t);
        if cons.len() <= 1 {
            self.memo.insert(key, 0);
            return 0;
        }
        let mut best: Option<u32> = None;
        for &pr in self.prs {
            if t.iter().any(|&(p, _)| p == pr) {
                continue;
            }
            let outcomes: Vec<bool> = [true, false]
                .into_iter()
                .filter(|&ans| !consistent_members(self.ps, &cons, &[(pr, ans)]).is_empty())
                .collect();
            if outcomes.len() < 2 {
                continue; // an already decided pair: no progress
            }
            let mut worst = 0;
            for a in outcomes {
                let mut t2 = t.clone();
                t2.push((pr, a));
                worst = worst.max(self.val(&t2));
            }
            let v = 1 + worst;
            if best.is_none_or(|x| v < x) {
                best = Some(v);
            }
        }
        let best = best.expect("two distinct partitions differ on some unasked pair");
        self.memo.insert(key, best);
        best
    }
}

/// Game value by recursion on explicit transcripts. Returns (value, states).
pub fn value_transcripts(n: usize, members: &[usize]) -> (u32, usize) {
    let ps = partitions(n);
    let prs = pairs_of(n);
    let mut s = TranscriptSearch { ps: &ps, prs: &prs, members, memo: HashMap::new() };
    let v = s.val(&Vec::new());
    (v, s.memo.len())
}

// ---------------------------------------------------------------- acquisition / witnesses

pub fn acquires(n: usize, members: &[usize], transcript: &[(Pair, bool)]) -> bool {
    consistent_members(&partitions(n), members, transcript).len() <= 1
}

pub fn complete_table(n: usize, partition: &[u8]) -> Transcript {
    pairs_of(n).into_iter().map(|pr| (pr, partition[pr.0] == partition[pr.1])).collect()
}

/// Independent check: p and q are distinct partitions of the family and both agree with
/// the transcript, so the transcript does not fix the partition.
pub fn verify_unacquired_witness(n: usize, members: &[usize], transcript: &[(Pair, bool)], p: usize, q: usize) -> bool {
    let ps = partitions(n);
    p != q
        && ps[p] != ps[q]
        && members.contains(&p)
        && members.contains(&q)
        && [p, q].iter().all(|&i| transcript.iter().all(|&((x, y), a)| (ps[i][x] == ps[i][y]) == a))
}

/// All-apart answers on every pair but one: the missing pair leaves two partitions.
pub fn short_table_case(n: usize) -> (Pair, Transcript, Vec<usize>) {
    let ps = partitions(n);
    let prs = pairs_of(n);
    let missing = *prs.last().expect("n >= 2");
    let transcript: Transcript = prs[..prs.len() - 1].iter().map(|&pr| (pr, false)).collect();
    let allp: Vec<usize> = (0..ps.len()).collect();
    let cons = consistent_members(&ps, &allp, &transcript);
    (missing, transcript, cons)
}

fn relabel(classes: &[usize]) -> Partition {
    let mut lab: Vec<usize> = Vec::new();
    classes
        .iter()
        .map(|c| match lab.iter().position(|x| x == c) {
            Some(i) => i as u8,
            None => {
                lab.push(*c);
                (lab.len() - 1) as u8
            }
        })
        .collect()
}

fn index_of(ps: &[Partition], p: &[u8]) -> usize {
    ps.iter().position(|q| q.as_slice() == p).expect("a partition of the list")
}

/// Strategy "probe the pairs in `order`, then stop" run against the all-apart actor
/// leaves some pair unasked when the order is shorter than the pair list; returns
/// (unasked pair, all-apart index, merged index), the merge giving the same transcript.
pub fn adversary_pair_for_order(n: usize, order: &[Pair]) -> Option<(Pair, usize, usize)> {
    let ps = partitions(n);
    let (x, y) = pairs_of(n).into_iter().find(|pr| !order.contains(pr))?;
    let apart_p: Partition = (0..n as u8).collect();
    let apart = index_of(&ps, &apart_p);
    let mut merged: Vec<usize> = (0..n).collect();
    merged[y] = merged[x];
    Some(((x, y), apart, index_of(&ps, &relabel(&merged))))
}

// ---------------------------------------------------------------- the census

#[derive(Clone, Debug, Default)]
pub struct Census {
    pub unpromised: BTreeMap<String, i64>,
    pub exactly: BTreeMap<String, i64>,
    pub at_most: BTreeMap<String, i64>,
    /// (n, family key, value by path (i), value by path (ii))
    pub path2_disagreements: Vec<(usize, String, u32, u32)>,
    pub path2_checked: i64,
    pub cost: i64,
    pub cost_path2: i64,
}

pub fn census() -> Census {
    let mut res = Census::default();
    for n in 1..=BOUND_PATH1 {
        let (_, fam) = families(n);
        for (key, members) in &fam {
            let (v1, s1) = value_masks(n, members);
            res.cost += s1 as i64;
            if n <= BOUND_PATH2 {
                let (v2, s2) = value_transcripts(n, members);
                res.cost_path2 += s2 as i64;
                res.path2_checked += 1;
                if v1 != v2 {
                    res.path2_disagreements.push((n, key.py_str(), v1, v2));
                }
            }
            match key {
                FamKey::All => res.unpromised.insert(n.to_string(), v1 as i64),
                FamKey::Eq(big_n) => res.exactly.insert(format!("{n},{big_n}"), v1 as i64),
                FamKey::Le(big_n) => res.at_most.insert(format!("{n},{big_n}"), v1 as i64),
            };
        }
    }
    res
}

fn orders(prs: &[Pair], k: usize) -> Vec<Vec<Pair>> {
    // ordered selections of k distinct pairs
    let mut out: Vec<Vec<Pair>> = vec![Vec::new()];
    for _ in 0..k {
        let mut next = Vec::new();
        for o in &out {
            for pr in prs {
                if !o.contains(pr) {
                    let mut o2 = o.clone();
                    o2.push(*pr);
                    next.push(o2);
                }
            }
        }
        out = next;
    }
    out
}

/// Each entry is (name, refused). The check fails if any is not refused.
pub fn negative_cases() -> Vec<(String, bool)> {
    let mut out = Vec::new();
    // 1. transcript one probe short at n = 3 and n = 4 leaves two partitions: refused
    for n in [3usize, 4] {
        let (missing, tr, cons) = short_table_case(n);
        let allp: Vec<usize> = (0..partitions(n).len()).collect();
        let ok_refused =
            !acquires(n, &allp, &tr) && cons.len() == 2 && verify_unacquired_witness(n, &allp, &tr, cons[0], cons[1]);
        out.push((format!("short_table_n{}_missing_{}{}", n, missing.0, missing.1), ok_refused));
        let mut full = tr.clone();
        full.push((missing, false));
        out.push((format!("full_table_n{n}_acquires"), acquires(n, &allp, &full)));
    }
    // 2. strategies of cost < 3 at n = 3 (every ordered choice of up to 2 probes along the
    // all-apart run): the adversary exhibits two partitions with the same transcript
    let prs = pairs_of(3);
    let ps3 = partitions(3);
    let allp: Vec<usize> = (0..ps3.len()).collect();
    let mut refused_all = true;
    let mut count = 0;
    for k in 0..=2 {
        for order in orders(&prs, k) {
            let (pair, i_apart, i_merge) = adversary_pair_for_order(3, &order).expect("an unasked pair");
            let tr_of = |i: usize| -> Transcript { order.iter().map(|&pr| (pr, ps3[i][pr.0] == ps3[i][pr.1])).collect() };
            let (tr_a, tr_m) = (tr_of(i_apart), tr_of(i_merge));
            let same_tr = tr_a == tr_m;
            let differ = ps3[i_apart][pair.0] != ps3[i_apart][pair.1] && ps3[i_merge][pair.0] == ps3[i_merge][pair.1];
            refused_all =
                refused_all && same_tr && differ && verify_unacquired_witness(3, &allp, &tr_a, i_apart, i_merge);
            count += 1;
        }
    }
    out.push((format!("n3_strategies_cost_below_3_all_{count}_orders_refused"), refused_all));
    out.push(("n3_game_value_is_3_not_2".to_string(), value_masks(3, &allp).0 == 3));
    // 3. the fixed two-member family {all apart, merge 0 1} needs one probe at n = 2 and 4
    for n in [2usize, 4] {
        let ps = partitions(n);
        let apart_p: Partition = (0..n as u8).collect();
        let mut m: Vec<usize> = (0..n).collect();
        m[1] = 0;
        let two = vec![index_of(&ps, &apart_p), index_of(&ps, &relabel(&m))];
        let v = value_masks(n, &two).0;
        out.push((format!("fixed_family_n{n}_zero_probes_refused"), v == 1 && !acquires(n, &two, &[])));
        out.push((
            format!("fixed_family_n{n}_one_probe_acquires"),
            acquires(n, &two, &[((0, 1), true)]) && acquires(n, &two, &[((0, 1), false)]),
        ));
        if n == 4 {
            out.push(("fixed_family_n4_cheaper_than_all_partitions_6".to_string(), (v as usize) < n * (n - 1) / 2));
        }
    }
    // 4. the empty transcript fixes nothing at n = 2 (module fixture)
    out.push(("empty_transcript_n2_not_acquiring".to_string(), !acquires(2, &[0, 1], &[])));
    // 5. the promised count is not met on the diagonal n = N = 2..6 (value 0, count > 0)
    let mut diag = true;
    for big_n in 2..=BOUND_PATH1 {
        let v = value_masks(big_n, &family(big_n, FamKey::Eq(big_n))).0 as i64;
        let promised = promised_count(big_n, big_n);
        diag = diag && v == 0 && promised == (big_n * (big_n - 1) / 2) as i64 && promised > v;
    }
    out.push(("diagonal_value_0_below_promised_count_N2_to_6".to_string(), diag));
    out
}

/// The recorded values the census is compared with.
#[derive(Clone, Debug)]
pub struct Expected {
    pub unpromised: BTreeMap<String, i64>,
    pub exactly: BTreeMap<String, i64>,
    pub at_most: BTreeMap<String, i64>,
    pub partition_counts: BTreeMap<String, i64>,
    pub path2_disagreements: i64,
    pub path2_checked: i64,
    pub negative_refused: i64,
    pub at_most_cells_equal_promised: i64,
    pub cost: i64,
    pub cost_path2: i64,
}

fn table(rows: &[(&str, i64)]) -> BTreeMap<String, i64> {
    rows.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

pub fn expected() -> Expected {
    Expected {
        unpromised: table(&[("1", 0), ("2", 1), ("3", 3), ("4", 6), ("5", 10), ("6", 15)]),
        exactly: table(&[
            ("1,1", 0),
            ("2,1", 0), ("2,2", 0),
            ("3,1", 0), ("3,2", 2), ("3,3", 0),
            ("4,1", 0), ("4,2", 3), ("4,3", 5), ("4,4", 0),
            ("5,1", 0), ("5,2", 4), ("5,3", 7), ("5,4", 9), ("5,5", 0),
            ("6,1", 0), ("6,2", 5), ("6,3", 9), ("6,4", 12), ("6,5", 14), ("6,6", 0),
        ]),
        at_most: table(&[
            ("1,1", 0),
            ("2,1", 0), ("2,2", 1),
            ("3,1", 0), ("3,2", 2), ("3,3", 3),
            ("4,1", 0), ("4,2", 3), ("4,3", 5), ("4,4", 6),
            ("5,1", 0), ("5,2", 4), ("5,3", 7), ("5,4", 9), ("5,5", 10),
            ("6,1", 0), ("6,2", 5), ("6,3", 9), ("6,4", 12), ("6,5", 14), ("6,6", 15),
        ]),
        partition_counts: table(&[("1", 1), ("2", 2), ("3", 5), ("4", 15), ("5", 52), ("6", 203)]),
        path2_disagreements: 0,
        path2_checked: 35,
        negative_refused: 13,
        at_most_cells_equal_promised: 21,
        cost: 320200,
        cost_path2: 95571,
    }
}

#[derive(Clone, Debug)]
pub struct Mismatch {
    pub count: String,
    pub got: J,
    pub expected: J,
}

#[derive(Clone, Debug)]
pub struct Report {
    pub ok: bool,
    pub mismatches: Vec<Mismatch>,
    pub census: Census,
    pub negative_refused: i64,
    pub negative_total: i64,
    pub observation: Vec<(String, Vec<String>)>,
}

fn table_j(t: &BTreeMap<String, i64>) -> J {
    J::Obj(t.iter().map(|(k, v)| (k.clone(), J::from(*v))).collect())
}

impl Report {
    pub fn to_j(&self) -> J {
        let c = &self.census;
        obj(vec![
            ("ok", J::from(self.ok)),
            (
                "mismatches",
                J::Arr(
                    self.mismatches
                        .iter()
                        .map(|m| {
                            obj(vec![
                                ("count", J::from(&m.count)),
                                ("got", m.got.clone()),
                                ("expected", m.expected.clone()),
                            ])
                        })
                        .collect(),
                ),
            ),
            ("label", J::from(LABEL)),
            ("bound", J::from(BOUND)),
            ("cost", J::from(c.cost)),
            ("cost_path2", J::from(c.cost_path2)),
            ("unpromised", table_j(&c.unpromised)),
            ("exactly", table_j(&c.exactly)),
            ("at_most", table_j(&c.at_most)),
            (
                "path2_disagreements",
                J::Arr(
                    c.path2_disagreements
                        .iter()
                        .map(|(n, k, v1, v2)| J::Arr(vec![J::from(*n), J::from(k), J::from(*v1), J::from(*v2)]))
                        .collect(),
                ),
            ),
            ("path2_checked", J::from(c.path2_checked)),
            ("negative_refused", J::from(self.negative_refused)),
            ("negative_total", J::from(self.negative_total)),
            ("observation", J::Obj(self.observation.iter().map(|(k, v)| (k.clone(), J::from(v.clone()))).collect())),
        ])
    }
}

fn cell(key: &str) -> (usize, usize) {
    let (a, b) = key.split_once(',').expect("an n,N key");
    (a.parse().expect("n"), b.parse().expect("N"))
}

pub fn run_checks(expected: &Expected) -> Report {
    let c = census();
    let mut mism: Vec<Mismatch> = Vec::new();
    let mut cmp = |name: String, got: Option<i64>, exp: i64| {
        if got != Some(exp) {
            mism.push(Mismatch { count: name, got: J::from(got), expected: J::from(exp) });
        }
    };
    let tabs: [(&str, &BTreeMap<String, i64>, &BTreeMap<String, i64>); 3] = [
        ("unpromised", &c.unpromised, &expected.unpromised),
        ("exactly", &c.exactly, &expected.exactly),
        ("at_most", &c.at_most, &expected.at_most),
    ];
    let mut extra: Vec<Mismatch> = Vec::new();
    for (tab, got, exp) in tabs {
        for (k, e) in exp {
            cmp(format!("{tab}[{k}]"), got.get(k).copied(), *e);
        }
        for (k, v) in got {
            if !exp.contains_key(k) {
                extra.push(Mismatch { count: format!("{tab}[{k}]"), got: J::from(*v), expected: J::Null });
            }
        }
    }
    let pc: BTreeMap<String, i64> =
        (1..=BOUND_PATH1).map(|n| (n.to_string(), partitions(n).len() as i64)).collect();
    for (k, e) in &expected.partition_counts {
        cmp(format!("partition_counts[{k}]"), pc.get(k).copied(), *e);
    }
    cmp("path2_disagreements".into(), Some(c.path2_disagreements.len() as i64), expected.path2_disagreements);
    cmp("path2_checked".into(), Some(c.path2_checked), expected.path2_checked);
    // criteria against the module and the legacy text
    for n in 1..=BOUND_PATH1 {
        cmp(format!("unpromised_vs_half_square[{n}]"), c.unpromised.get(&n.to_string()).copied(), (n * (n - 1) / 2) as i64);
    }
    let neg = negative_cases();
    let neg_ok = neg.iter().filter(|(_, ok)| *ok).count() as i64;
    cmp("negative_refused".into(), Some(neg_ok), expected.negative_refused);
    cmp("cost".into(), Some(c.cost), expected.cost);
    cmp("cost_path2".into(), Some(c.cost_path2), expected.cost_path2);
    let equal_promised = c
        .at_most
        .iter()
        .filter(|(k, v)| {
            let (n, big_n) = cell(k);
            **v == promised_count(n, big_n)
        })
        .count() as i64;
    cmp("at_most_cells_equal_promised".into(), Some(equal_promised), expected.at_most_cells_equal_promised);
    mism.extend(extra);
    for (name, ok) in &neg {
        if !ok {
            mism.push(Mismatch {
                count: format!("negative:{name}"),
                got: J::from("not refused"),
                expected: J::from("refused"),
            });
        }
    }
    // valid control: n = 3 all partitions, complete table acquires every member, value 3
    let ps = partitions(3);
    let allp: Vec<usize> = (0..ps.len()).collect();
    let ctrl_ok = ps.iter().all(|p| acquires(3, &allp, &complete_table(3, p))) && value_masks(3, &allp).0 == 3;
    if !ctrl_ok {
        mism.push(Mismatch { count: "control_n3".into(), got: J::from(false), expected: J::from(true) });
    }
    // observation: where the legacy promised count differs from the computed values
    let mut observation = Vec::new();
    for (tab, t) in [("exactly", &c.exactly), ("at_most", &c.at_most)] {
        let differs: Vec<String> = t
            .iter()
            .filter(|(k, v)| {
                let (n, big_n) = cell(k);
                **v != promised_count(n, big_n)
            })
            .map(|(k, _)| k.clone())
            .collect();
        observation.push((format!("{tab}_differs_from_promised_count"), differs));
    }
    Report {
        ok: mism.is_empty(),
        mismatches: mism,
        negative_refused: neg_ok,
        negative_total: neg.len() as i64,
        census: c,
        observation,
    }
}

/// The text the check prints and its exit code.
pub fn run_main() -> (String, i32) {
    let r = run_checks(&expected());
    let text = format!(
        "{}\n{} bound: {}\n{}\n",
        r.to_j().dumps(Style::SORTED),
        LABEL,
        BOUND,
        if r.ok { "PASS" } else { "FAIL" }
    );
    (text, if r.ok { 0 } else { 1 })
}

pub fn main() -> i32 {
    let (text, code) = run_main();
    print!("{text}");
    code
}
