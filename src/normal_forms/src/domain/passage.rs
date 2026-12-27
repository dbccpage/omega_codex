//! AONF primitive passage state machine (`NF-19`).
//!
//! Mirrors `fm/lean/Aleph/1.1.0.0.137.PrimitivePassage.lean` and
//! `fm/lean/NormalForms/SnfRetirement/PassageAndFaceContracts.lean`
//! (`OWE-7100`–`OWE-7103`).
//!
//! AuthorityEffect: None.

/// Nine-store passage state (`WitnessedDifference.PrimitivePassage.PState`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PState {
    pub occ: Vec<usize>,
    pub asserted: Vec<(usize, usize)>,
    pub wit: Vec<(usize, usize)>,
    pub prot: Vec<(usize, usize)>,
    pub obs: Option<Vec<Vec<usize>>>,
    pub budget: usize,
    pub licensed: bool,
    pub refusals: Vec<(usize, usize)>,
    pub halted: bool,
}

impl PState {
    pub fn genesis() -> Self {
        Self {
            occ: Vec::new(),
            asserted: Vec::new(),
            wit: Vec::new(),
            prot: Vec::new(),
            obs: None,
            budget: 0,
            licensed: true,
            refusals: Vec::new(),
            halted: false,
        }
    }
}

/// Eleven passage events (`WitnessedDifference.PrimitivePassage.PEvent`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PEvent {
    AdmitOcc(usize),
    AssertWit(usize, usize),
    AdmitWit(usize, usize),
    Protect(usize, usize),
    DeclareObs,
    RefineCol(Vec<usize>, usize),
    AddCol(Vec<usize>),
    Refuse(usize, usize),
    SetBudget(usize),
    SetLicense(bool),
    Halt,
}

pub fn sep_col(c: &[usize], i: usize, j: usize) -> bool {
    c.contains(&i) != c.contains(&j)
}

pub fn sep_p(cols: &[Vec<usize>], i: usize, j: usize) -> bool {
    cols.iter().any(|c| sep_col(c, i, j))
}

pub fn zero_p(cols: &[Vec<usize>], i: usize, j: usize) -> bool {
    !sep_p(cols, i, j)
}

pub fn retained_p(s: &PState, i: usize, j: usize) -> bool {
    s.wit.contains(&(i, j))
}

pub fn protected_p(s: &PState, i: usize, j: usize) -> bool {
    s.prot.contains(&(i, j))
}

pub fn declared_p(s: &PState) -> bool {
    s.obs.is_some()
}

pub fn zero_decl_p(s: &PState, i: usize, j: usize) -> bool {
    match s.obs.as_deref() {
        None => true,
        Some(cols) => zero_p(cols, i, j),
    }
}

pub fn obst_p(s: &PState, i: usize, j: usize) -> bool {
    retained_p(s, i, j) && protected_p(s, i, j) && declared_p(s) && zero_decl_p(s, i, j)
}

pub fn wf_pair(s: &PState, i: usize, j: usize) -> bool {
    i != j && i < s.occ.len() && j < s.occ.len()
}

pub fn refine_cols(cols: &[Vec<usize>], v: &[usize], p: usize) -> Vec<Vec<usize>> {
    cols.iter()
        .map(|c| {
            if c.as_slice() == v {
                let mut next = Vec::with_capacity(c.len() + 1);
                next.push(p);
                next.extend_from_slice(c);
                next
            } else {
                c.clone()
            }
        })
        .collect()
}

pub fn refine_ok(s: &PState, v: &[usize], p: usize) -> bool {
    let Some(cols) = s.obs.as_deref() else {
        return false;
    };
    if !cols.iter().any(|c| c.as_slice() == v) || p >= s.occ.len() || v.contains(&p) {
        return false;
    }
    let mut refined_col = Vec::with_capacity(v.len() + 1);
    refined_col.push(p);
    refined_col.extend_from_slice(v);
    let separates_obstructed = s
        .prot
        .iter()
        .any(|&(a, b)| obst_p(s, a, b) && sep_col(&refined_col, a, b));
    if !separates_obstructed {
        return false;
    }
    let refined = refine_cols(cols, v, p);
    s.prot
        .iter()
        .all(|&(a, b)| !sep_p(cols, a, b) || sep_p(&refined, a, b))
}

pub fn col_ok(s: &PState, c: &[usize]) -> bool {
    let Some(cols) = s.obs.as_deref() else {
        return false;
    };
    c.iter().all(|&p| p < s.occ.len())
        && !cols.iter().any(|existing| existing.as_slice() == c)
        && s.prot
            .iter()
            .any(|&(a, b)| obst_p(s, a, b) && sep_col(c, a, b))
}

pub fn enabled_p(s: &PState, e: &PEvent) -> bool {
    match e {
        PEvent::Halt => true,
        PEvent::AdmitOcc(_) | PEvent::DeclareObs | PEvent::SetBudget(_) | PEvent::SetLicense(_) => {
            !s.halted
        }
        PEvent::AssertWit(i, j) => !s.halted && wf_pair(s, *i, *j),
        PEvent::AdmitWit(i, j) => !s.halted && wf_pair(s, *i, *j) && s.asserted.contains(&(*i, *j)),
        PEvent::Protect(i, j) => !s.halted && s.wit.contains(&(*i, *j)),
        PEvent::RefineCol(v, p) => !s.halted && refine_ok(s, v, *p) && s.budget > 0,
        PEvent::AddCol(c) => !s.halted && col_ok(s, c) && s.licensed && s.budget > 0,
        PEvent::Refuse(i, j) => !s.halted && obst_p(s, *i, *j),
    }
}

/// Guarded transition function matching `PrimitivePassage.step`.
pub fn step(s: &PState, e: &PEvent) -> PState {
    if let PEvent::Halt = e {
        let mut next = s.clone();
        next.halted = true;
        return next;
    }
    if s.halted {
        return s.clone();
    }
    let mut next = s.clone();
    match e {
        PEvent::AdmitOcc(t) => {
            if !next.occ.contains(t) {
                next.occ.push(*t);
            }
        }
        PEvent::AssertWit(i, j) => {
            if wf_pair(s, *i, *j) && !next.asserted.contains(&(*i, *j)) {
                next.asserted.push((*i, *j));
            }
        }
        PEvent::AdmitWit(i, j) => {
            if wf_pair(s, *i, *j)
                && next.asserted.contains(&(*i, *j))
                && !next.wit.contains(&(*i, *j))
            {
                next.wit.push((*i, *j));
            }
        }
        PEvent::Protect(i, j) => {
            if next.wit.contains(&(*i, *j)) && !next.prot.contains(&(*i, *j)) {
                next.prot.push((*i, *j));
            }
        }
        PEvent::DeclareObs => {
            if next.obs.is_none() {
                next.obs = Some(Vec::new());
            }
        }
        PEvent::RefineCol(v, p) => {
            if refine_ok(s, v, *p) && s.budget > 0 {
                if let Some(cols) = s.obs.as_deref() {
                    next.obs = Some(refine_cols(cols, v, *p));
                    next.budget -= 1;
                }
            }
        }
        PEvent::AddCol(c) => {
            if col_ok(s, c) && s.licensed && s.budget > 0 {
                if let Some(mut cols) = next.obs.take() {
                    cols.push(c.clone());
                    next.obs = Some(cols);
                    next.budget -= 1;
                }
            }
        }
        PEvent::Refuse(i, j) => {
            if obst_p(s, *i, *j) && !next.refusals.contains(&(*i, *j)) {
                next.refusals.push((*i, *j));
            }
        }
        PEvent::SetBudget(n) => {
            next.budget = *n;
        }
        PEvent::SetLicense(b) => {
            next.licensed = *b;
        }
        PEvent::Halt => {}
    }
    next
}

pub fn replay_p(events: &[PEvent], start: &PState) -> PState {
    events.iter().fold(start.clone(), |acc, ev| step(&acc, ev))
}

/// Same-level refinement candidates resolving an active obstruction at `(i, j)`.
pub fn repair_family(s: &PState, i: usize, j: usize) -> Vec<(Vec<usize>, usize)> {
    let Some(cols) = s.obs.as_deref() else {
        return Vec::new();
    };
    if !obst_p(s, i, j) {
        return Vec::new();
    }
    let mut out = Vec::new();
    for col in cols {
        for p in 0..s.occ.len() {
            if !col.contains(&p) && refine_ok(s, col, p) {
                let mut refined = vec![p];
                refined.extend_from_slice(col);
                if sep_col(&refined, i, j) {
                    out.push((col.clone(), p));
                }
            }
        }
    }
    out
}

/// Candidate singleton extension columns separating an active obstruction at `(i, j)`.
pub fn extension_proposals(s: &PState, i: usize, j: usize) -> Vec<Vec<usize>> {
    if !obst_p(s, i, j) {
        return Vec::new();
    }
    let mut out = Vec::new();
    for cand in [vec![i], vec![j]] {
        if col_ok(s, &cand) && !out.contains(&cand) {
            out.push(cand);
        }
    }
    out
}

