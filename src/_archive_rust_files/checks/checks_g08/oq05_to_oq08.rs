//! Executable definitions used by the orbit-decomposed L1 weight tests (DER-27 to DER-30).
//!
//! A port of the functions those tests call from
//! `dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/11_oq05_to_oq08_checks.py`: weighted L1 costs on edge
//! cochains, the guarded horizon world and the represented world with their step functions,
//! the pair-to-three-point quotients, and the triangle and tetrahedron coboundaries. The rest
//! of that audit file (its OQ-05 and OQ-06 sections and its own check runners) is not ported
//! here. These are plain definitions; the tests state what is compared.

// ---------------------------------------------------------------- OQ-07: L1 weights

pub fn weighted_l1(w: &[i64; 3], v: &[i64; 3]) -> i64 {
    w[0] * v[0].abs() + w[1] * v[1].abs() + w[2] * v[2].abs()
}

pub fn swap_edge23(v: &[i64; 3]) -> [i64; 3] {
    [v[0], v[2], v[1]]
}

pub fn swap_edge12(v: &[i64; 3]) -> [i64; 3] {
    [v[1], v[0], v[2]]
}

pub fn weighted_l1_gen(w: &[i64], v: &[i64], n: usize) -> i64 {
    (0..n).map(|k| w[k] * v[k].abs()).sum()
}

pub fn unweighted_l1_gen(v: &[i64], n: usize) -> i64 {
    (0..n).map(|k| v[k].abs()).sum()
}

pub fn unit_cochain(e: usize, n: usize) -> Vec<i64> {
    (0..n).map(|i| (i == e) as i64).collect()
}

// ---------------------------------------------------------------- OQ-08: worlds

pub type Pair = (i64, i64);
pub type View = Vec<i64>;

/// Horizon world: tokens, requirements, singleton views, budget.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HWorld {
    pub toks: Vec<i64>,
    pub reqs: Vec<Pair>,
    pub views: Vec<i64>,
    pub budget: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HEv {
    AdmitTok(i64),
    Require(i64, i64),
    AddView(i64),
    SetBudget(i64),
}

/// Represented world: data, views, requirements, refusals, budget, augmentation licence, notes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RWorld {
    pub data: Vec<i64>,
    pub views: Vec<View>,
    pub reqs: Vec<Pair>,
    pub refusals: Vec<Pair>,
    pub budget: i64,
    pub aug_licensed: bool,
    pub notes: Vec<i64>,
}

/// Full world: supplied tokens, admitted tokens, views, retained requirements, refusals,
/// ledger, augmentation licence, notes, receipts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FullWorld {
    pub sup: Vec<i64>,
    pub adm: Vec<i64>,
    pub views: Vec<View>,
    pub ret: Vec<Pair>,
    pub refusals: Vec<Pair>,
    pub ledger: i64,
    pub aug_licensed: bool,
    pub notes: Vec<i64>,
    pub receipts: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ev {
    AdmitTok(i64),
    Require(i64, i64),
    Mark(View, i64),
    AddView(View),
    Refuse(i64, i64),
    Note(i64),
    SetBudget(i64),
    SetAugLicense(bool),
}

fn with<T: Clone + PartialEq>(items: &[T], x: T) -> Vec<T> {
    let mut out = items.to_vec();
    if !out.contains(&x) {
        out.push(x);
    }
    out
}

pub fn step_hworld_guarded(w: &HWorld, ev: &HEv) -> HWorld {
    let n = w.toks.len() as i64;
    let mut out = w.clone();
    match ev {
        HEv::AdmitTok(t) => out.toks = with(&w.toks, *t),
        HEv::Require(i, j) => {
            if *i < n && *j < n && i != j {
                out.reqs = with(&w.reqs, (*i, *j));
            }
        }
        HEv::AddView(v) => {
            if w.budget >= 1 && *v < n {
                out.views = with(&w.views, *v);
                out.budget = w.budget - 1;
            }
        }
        HEv::SetBudget(b) => out.budget = *b,
    }
    out
}

pub fn sep_b(col: &[i64], i: i64, j: i64) -> bool {
    col.contains(&i) != col.contains(&j)
}

pub fn sat_b(views: &[View], req: Pair) -> bool {
    views.iter().any(|c| sep_b(c, req.0, req.1))
}

pub fn increase_b(data_len: i64, views: &[View], col: &[i64]) -> bool {
    (0..data_len).any(|i| (0..data_len).any(|j| i != j && sep_b(col, i, j) && !sat_b(views, (i, j))))
}

pub fn aug_ok_b(data_len: i64, views: &[View], col: &View) -> bool {
    col.iter().all(|p| *p < data_len) && !views.contains(col) && increase_b(data_len, views, col)
}

pub fn req_ok_b(data_len: i64, reqs: &[Pair], i: i64, j: i64) -> bool {
    i != j && i < data_len && j < data_len && !reqs.contains(&(i, j))
}

/// Put `p` in front of every view equal to `v`.
pub fn mark_apply_views(views: &[View], v: &View, p: i64) -> Vec<View> {
    views
        .iter()
        .map(|c| {
            if c == v {
                let mut marked = vec![p];
                marked.extend(c);
                marked
            } else {
                c.clone()
            }
        })
        .collect()
}

pub fn preserves_b(views: &[View], views_next: &[View], reqs: &[Pair]) -> bool {
    reqs.iter().all(|r| !sat_b(views, *r) || sat_b(views_next, *r))
}

pub fn discharges_some_b(views: &[View], views_next: &[View], reqs: &[Pair]) -> bool {
    reqs.iter().any(|r| !sat_b(views, *r) && sat_b(views_next, *r))
}

pub fn mark_ok_b(data_len: i64, views: &[View], reqs: &[Pair], v: &View, p: i64) -> bool {
    if !(views.contains(v) && p < data_len && !v.contains(&p)) {
        return false;
    }
    let next = mark_apply_views(views, v, p);
    discharges_some_b(views, &next, reqs) && preserves_b(views, &next, reqs)
}

pub fn obstructed_b(data_len: i64, views: &[View], reqs: &[Pair], r: Pair) -> bool {
    if !(reqs.contains(&r) && !sat_b(views, r)) {
        return false;
    }
    views.iter().all(|v| {
        (0..data_len).all(|p| !(mark_ok_b(data_len, views, reqs, v, p) && sat_b(&mark_apply_views(views, v, p), r)))
    })
}

pub fn step_represented_world(w: &RWorld, ev: &Ev) -> RWorld {
    let n = w.data.len() as i64;
    let mut out = w.clone();
    match ev {
        Ev::AdmitTok(t) => out.data = with(&w.data, *t),
        Ev::Require(i, j) => {
            if req_ok_b(n, &w.reqs, *i, *j) {
                out.reqs.push((*i, *j));
            }
        }
        Ev::Mark(v, p) => {
            if mark_ok_b(n, &w.views, &w.reqs, v, *p) && w.budget > 0 {
                out.views = mark_apply_views(&w.views, v, *p);
                out.budget = w.budget - 1;
            }
        }
        Ev::AddView(col) => {
            if aug_ok_b(n, &w.views, col) && w.aug_licensed && w.budget > 0 {
                out.views.push(col.clone());
                out.budget = w.budget - 1;
            }
        }
        Ev::Refuse(i, j) => {
            if obstructed_b(n, &w.views, &w.reqs, (*i, *j)) && !w.refusals.contains(&(*i, *j)) {
                out.refusals.push((*i, *j));
            }
        }
        Ev::Note(x) => out.notes.push(*x),
        Ev::SetBudget(b) => out.budget = *b,
        Ev::SetAugLicense(l) => out.aug_licensed = *l,
    }
    out
}

pub fn replay_represented_world(evs: &[Ev], w: &RWorld) -> RWorld {
    evs.iter().fold(w.clone(), |curr, ev| step_represented_world(&curr, ev))
}

pub fn proj_to_represented_world(w: &FullWorld) -> RWorld {
    RWorld {
        data: w.adm.clone(),
        views: w.views.clone(),
        reqs: w.ret.clone(),
        refusals: w.refusals.clone(),
        budget: w.ledger,
        aug_licensed: w.aug_licensed,
        notes: w.notes.clone(),
    }
}

/// `costs` = (supply, admit, retain, evidence).
pub fn step_full_wdp_world(costs: (i64, i64, i64, i64), w: &FullWorld, ev: &Ev) -> FullWorld {
    let (c_sup, c_adm, c_ret, c_ev) = costs;
    let n = w.adm.len() as i64;
    let mut out = w.clone();
    match ev {
        Ev::AdmitTok(t) => {
            let cost = c_sup + c_adm;
            if w.ledger >= cost {
                out.sup.push(*t);
                out.adm = with(&w.adm, *t);
                out.ledger = w.ledger - cost;
            }
        }
        Ev::Require(i, j) => {
            if w.ledger >= c_ret && req_ok_b(n, &w.ret, *i, *j) {
                out.ret.push((*i, *j));
                out.ledger = w.ledger - c_ret;
            }
        }
        Ev::Mark(v, p) => {
            if mark_ok_b(n, &w.views, &w.ret, v, *p) && w.ledger >= c_ev {
                out.views = mark_apply_views(&w.views, v, *p);
                out.ledger = w.ledger - c_ev;
                out.receipts = w.receipts + 1;
            }
        }
        Ev::AddView(c) => {
            if aug_ok_b(n, &w.views, c) && w.aug_licensed && w.ledger >= c_ev {
                out.views.push(c.clone());
                out.ledger = w.ledger - c_ev;
                out.receipts = w.receipts + 1;
            }
        }
        Ev::Refuse(i, j) => {
            if obstructed_b(n, &w.views, &w.ret, (*i, *j)) && !w.refusals.contains(&(*i, *j)) {
                out.refusals.push((*i, *j));
            }
        }
        Ev::Note(x) => out.notes.push(*x),
        Ev::SetBudget(b) => out.ledger = *b,
        Ev::SetAugLicense(l) => out.aug_licensed = *l,
    }
    out
}

pub fn embed_hworld(hw: &HWorld, licensed: bool) -> RWorld {
    RWorld {
        data: hw.toks.clone(),
        views: hw.views.iter().map(|v| vec![*v]).collect(),
        reqs: hw.reqs.clone(),
        refusals: Vec::new(),
        budget: hw.budget,
        aug_licensed: licensed,
        notes: Vec::new(),
    }
}

pub fn embed_hev(hev: &HEv) -> Ev {
    match hev {
        HEv::AdmitTok(t) => Ev::AdmitTok(*t),
        HEv::Require(i, j) => Ev::Require(*i, *j),
        HEv::AddView(v) => Ev::AddView(vec![*v]),
        HEv::SetBudget(b) => Ev::SetBudget(*b),
    }
}

// ---------------------------------------------------------------- DER-29: pair quotients

pub type BPair = (bool, bool);

pub fn diag_swap(p: BPair) -> BPair {
    (!p.0, !p.1)
}

pub fn transpose_pair(p: BPair) -> BPair {
    (p.1, p.0)
}

pub fn pair_to_fin3(p: BPair) -> u8 {
    match p {
        (false, false) | (true, true) => 0,
        (false, true) => 1,
        (true, false) => 2,
    }
}

pub fn pair_to_fin3_dual(p: BPair) -> u8 {
    match p {
        (false, true) | (true, false) => 0,
        (false, false) => 1,
        (true, true) => 2,
    }
}

pub fn swap3(k: u8) -> u8 {
    match k {
        0 => 0,
        1 => 2,
        _ => 1,
    }
}

pub fn offer12(k: u8) -> bool {
    k == 1 || k == 2
}

// ---------------------------------------------------------------- DER-30: coboundaries

pub type B3 = (bool, bool, bool);
pub type I3 = (i64, i64, i64);

pub fn d0_unsigned_f2(c: B3) -> B3 {
    (c.0 ^ c.1, c.1 ^ c.2, c.0 ^ c.2)
}

pub fn d1_unsigned_f2(h: B3) -> bool {
    (h.0 ^ h.1) ^ h.2
}

pub fn prim_triangle_f2(h: B3) -> B3 {
    (false, h.0, h.2)
}

pub fn d0_signed_int(c: I3) -> I3 {
    (c.1 - c.0, c.2 - c.1, c.2 - c.0)
}

pub fn d1_signed_cyc_int(h: I3) -> i64 {
    h.0 + h.1 - h.2
}

pub fn prim_triangle_int(h: I3) -> I3 {
    (0, h.0, h.2)
}

pub fn residual_cochain1_int(h: I3, c: I3) -> I3 {
    let d = d0_signed_int(c);
    (h.0 - d.0, h.1 - d.1, h.2 - d.2)
}

pub fn norm_l1(h: I3) -> i64 {
    h.0.abs() + h.1.abs() + h.2.abs()
}

/// Edges in the order e01, e02, e03, e12, e13, e23; faces f123, f023, f013, f012.
pub fn d1_tet_signed(h: &[i64; 6]) -> [i64; 4] {
    let [e01, e02, e03, e12, e13, e23] = *h;
    [e23 - e13 + e12, e23 - e03 + e02, e13 - e03 + e01, e12 - e02 + e01]
}

pub fn d2_tet_signed(f: &[i64; 4]) -> i64 {
    f[0] - f[1] + f[2] - f[3]
}

pub fn prim_tet1_int(f: &[i64; 4]) -> [i64; 6] {
    [0, 0, 0, f[3], f[2], f[1]]
}
