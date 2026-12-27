//! Genesis Categories 1-4 & 6-19 finite models, exact boundary checks,
//! canonical snapshot validation, and observer presheaf contextuality
//! (`atlas/ANA-000-ALEPH/code/gen/` port).
//!
//! `AuthorityEffect: None`.

use crate::error::AlephError;
use crate::exact_rational::ExactRational;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// Category 1: Seed & Regime (`seed_and_regime.py`)
// ============================================================================

pub type GenArgs = Vec<usize>;
pub type GenInst = (usize, GenArgs);
pub type GenPair = (usize, usize);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GenEvent {
    Supply(String),
    AdmitDatum(String),
    AdmitForm(isize),
    AdmitInst(usize, Vec<usize>),
    AdmitRuleAll(usize),
    Impose(isize, isize),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GenRegime {
    pub data: Vec<String>,
    pub forms: Vec<usize>,
    pub insts: BTreeSet<GenInst>,
    pub rules: BTreeSet<usize>,
    pub reqs: BTreeSet<GenPair>,
}

impl GenRegime {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn try_new(
        data: Vec<String>,
        forms: Vec<usize>,
        insts: BTreeSet<GenInst>,
        rules: BTreeSet<usize>,
        reqs: BTreeSet<GenPair>,
    ) -> Result<Self, AlephError> {
        let unique_data: BTreeSet<&str> = data.iter().map(String::as_str).collect();
        if unique_data.len() != data.len() || forms.iter().any(|&a| a < 1) {
            return Err(AlephError::MalformedInput(
                "REFUSED_SHAPE: duplicate tokens or invalid form arity".to_string(),
            ));
        }
        for (form, args) in &insts {
            if *form >= forms.len() || args.len() != forms[*form] {
                return Err(AlephError::MalformedInput(
                    "REFUSED_SHAPE: instance form or arity".to_string(),
                ));
            }
            if args.iter().any(|&a| a >= data.len()) {
                return Err(AlephError::MalformedInput(
                    "REFUSED_SHAPE: instance argument outside carrier".to_string(),
                ));
            }
        }
        if rules.iter().any(|&f| f >= forms.len()) {
            return Err(AlephError::MalformedInput(
                "REFUSED_SHAPE: rule outside form carrier".to_string(),
            ));
        }
        if reqs.iter().any(|&(i, j)| !(i < j && j < data.len())) {
            return Err(AlephError::MalformedInput(
                "REFUSED_SHAPE: requirement outside carrier".to_string(),
            ));
        }
        Ok(Self {
            data,
            forms,
            insts,
            rules,
            reqs,
        })
    }

    pub fn n_data(&self) -> usize {
        self.data.len()
    }

    pub fn n_forms(&self) -> usize {
        self.forms.len()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaItem {
    NewDatum,
    NewForm(usize),
    NewRuleAll(usize),
    NewInst(usize, GenArgs),
}

pub fn canonical_delta(items: &[DeltaItem]) -> Vec<DeltaItem> {
    let mut out = items.to_vec();
    out.sort();
    out
}

pub fn mu1(delta: &[DeltaItem]) -> usize {
    delta.len()
}

pub fn mu2(delta: &[DeltaItem]) -> (usize, usize) {
    let arity_sum: usize = delta
        .iter()
        .filter_map(|it| match it {
            DeltaItem::NewForm(a) => Some(*a),
            _ => None,
        })
        .sum();
    (delta.len(), arity_sum)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GenBounds {
    pub max_items: usize,
    pub max_arity: usize,
}

impl Default for GenBounds {
    fn default() -> Self {
        Self {
            max_items: 2,
            max_arity: 2,
        }
    }
}

pub fn step_regime(r: &GenRegime, e: &GenEvent) -> Result<GenRegime, AlephError> {
    match e {
        GenEvent::Supply(_) => Ok(r.clone()),
        GenEvent::AdmitDatum(tok) => {
            if r.data.contains(tok) {
                return Ok(r.clone());
            }
            let mut next = r.clone();
            next.data.push(tok.clone());
            Ok(next)
        }
        GenEvent::AdmitForm(arity) => {
            if *arity < 1 {
                return Err(AlephError::OutOfRange {
                    field: "arity".to_string(),
                    detail: format!("form arity must be >= 1, got {arity}"),
                });
            }
            let mut next = r.clone();
            next.forms.push(*arity as usize);
            Ok(next)
        }
        GenEvent::AdmitInst(form, args) => {
            if *form >= r.forms.len() {
                return Err(AlephError::OutOfRange {
                    field: "form".to_string(),
                    detail: format!("unknown form {form}"),
                });
            }
            if args.len() != r.forms[*form] {
                return Err(AlephError::DimensionMismatch {
                    expected: r.forms[*form],
                    actual: args.len(),
                    context: "AdmitInst".to_string(),
                });
            }
            if args.iter().any(|&a| a >= r.data.len()) {
                return Err(AlephError::OutOfRange {
                    field: "args".to_string(),
                    detail: "instance arguments out of range".to_string(),
                });
            }
            let mut next = r.clone();
            next.insts.insert((*form, args.clone()));
            Ok(next)
        }
        GenEvent::AdmitRuleAll(form) => {
            if *form >= r.forms.len() {
                return Err(AlephError::OutOfRange {
                    field: "form".to_string(),
                    detail: format!("unknown form {form}"),
                });
            }
            let mut next = r.clone();
            next.rules.insert(*form);
            Ok(next)
        }
        GenEvent::Impose(i, j) => {
            if *i < 0 || *j <= *i || (*j as usize) >= r.data.len() {
                return Err(AlephError::OutOfRange {
                    field: "impose".to_string(),
                    detail: format!("requirement out of range: ({i}, {j})"),
                });
            }
            let mut next = r.clone();
            next.reqs.insert((*i as usize, *j as usize));
            Ok(next)
        }
    }
}

pub fn replay_regime(history: &[GenEvent], base: Option<&GenRegime>) -> Result<GenRegime, AlephError> {
    let mut r = base.cloned().unwrap_or_default();
    for e in history {
        r = step_regime(&r, e)?;
    }
    Ok(r)
}

// ============================================================================
// Category 2: Primitive Difference (`primitive_difference.py`)
// ============================================================================

pub type Rel = BTreeSet<(usize, usize)>;
pub type Func = Vec<usize>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Setting {
    pub n: usize,
    pub r: Rel,
    pub a: usize,
    pub b: usize,
    pub ret: Rel,
    pub prot: Rel,
    pub ops: BTreeSet<Func>,
}

impl Setting {
    pub fn try_new(
        n: usize,
        r: Rel,
        a: usize,
        b: usize,
        ret: Rel,
        prot: Rel,
        ops: BTreeSet<Func>,
    ) -> Result<Self, AlephError> {
        if n < 1 || a >= n || b >= n {
            return Err(AlephError::OutOfRange {
                field: "pointed".to_string(),
                detail: "pointed endpoints outside declared carrier".to_string(),
            });
        }
        for rel in [&r, &ret, &prot] {
            if rel.iter().any(|&(x, y)| x >= n || y >= n) {
                return Err(AlephError::OutOfRange {
                    field: "rel".to_string(),
                    detail: "relation outside declared carrier".to_string(),
                });
            }
        }
        for f in &ops {
            if f.len() != n || f.iter().any(|&x| x >= n) {
                return Err(AlephError::OutOfRange {
                    field: "ops".to_string(),
                    detail: "endofunction outside declared carrier".to_string(),
                });
            }
        }
        Ok(Self {
            n,
            r,
            a,
            b,
            ret,
            prot,
            ops,
        })
    }
}

pub fn rel_irreflexive(rel: &Rel) -> bool {
    rel.iter().all(|&(x, y)| x != y)
}

pub fn rel_symmetric(rel: &Rel) -> bool {
    rel.iter().all(|&(x, y)| rel.contains(&(y, x)))
}

pub fn rel_transpose(rel: &Rel) -> Rel {
    rel.iter().map(|&(x, y)| (y, x)).collect()
}

pub fn rel_cotransitive(rel: &Rel, n: usize) -> bool {
    rel.iter()
        .all(|&(x, y)| (0..n).all(|z| rel.contains(&(x, z)) || rel.contains(&(z, y))))
}

pub fn compose_func(f: &[usize], g: &[usize]) -> Func {
    (0..g.len()).map(|x| f[g[x]]).collect()
}

pub fn closure_monoid(n: usize, family: &[Func]) -> BTreeSet<Func> {
    let identity: Func = (0..n).collect();
    let mut out: BTreeSet<Func> = family.iter().cloned().collect();
    out.insert(identity);
    loop {
        let snapshot: Vec<Func> = out.iter().cloned().collect();
        let mut changed = false;
        for f in &snapshot {
            for g in &snapshot {
                let h = compose_func(f, g);
                if out.insert(h) {
                    changed = true;
                }
            }
        }
        if !changed {
            return out;
        }
    }
}

pub fn cand_w(s: &Setting) -> bool {
    s.r.contains(&(s.a, s.b))
}

pub fn cand_a(s: &Setting) -> bool {
    cand_w(s) && rel_irreflexive(&s.r)
}

pub fn cand_bs(s: &Setting) -> bool {
    cand_a(s) && rel_symmetric(&s.r)
}

pub fn cand_bc(s: &Setting) -> bool {
    cand_a(s) && rel_cotransitive(&s.r, s.n)
}

pub fn cand_bl(s: &Setting) -> bool {
    cand_a(s)
}

pub fn cand_c(s: &Setting) -> bool {
    cand_w(s) && s.prot.contains(&(s.a, s.b))
}

pub fn cand_d(s: &Setting) -> bool {
    s.a != s.b
}

pub fn cand_e(s: &Setting) -> bool {
    let fam: Vec<Func> = s.ops.iter().cloned().collect();
    closure_monoid(s.n, &fam)
        .iter()
        .all(|f| f[s.a] != f[s.b])
}

pub fn cand_f(s: &Setting) -> bool {
    cand_a(s) && s.ret.contains(&(s.a, s.b)) && s.prot.contains(&(s.a, s.b))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PtdRel {
    pub n: usize,
    pub r: Rel,
    pub a: usize,
    pub b: usize,
}

impl PtdRel {
    pub fn try_new(n: usize, r: Rel, a: usize, b: usize) -> Result<Self, AlephError> {
        if n < 1 || a >= n || b >= n || !r.contains(&(a, b)) {
            return Err(AlephError::MalformedInput(
                "PtdRel requires (a, b) in r inside carrier".to_string(),
            ));
        }
        Ok(Self { n, r, a, b })
    }
}

pub fn ptd_hom_is_valid(src: &PtdRel, tgt: &PtdRel, f: &[usize]) -> bool {
    if f.len() != src.n || f.iter().any(|&x| x >= tgt.n) {
        return false;
    }
    if f[src.a] != tgt.a || f[src.b] != tgt.b {
        return false;
    }
    src.r.iter().all(|&(x, y)| tgt.r.contains(&(f[x], f[y])))
}

// ============================================================================
// Category 3 & 6: Primitive Passage, Transition & Trace (`primitive_passage.py`, `transition_and_trace.py`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PassageState {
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

impl Default for PassageState {
    fn default() -> Self {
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

#[derive(Debug, Clone, PartialEq, Eq)]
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

pub fn retained_p(s: &PassageState, i: usize, j: usize) -> bool {
    s.wit.contains(&(i, j))
}

pub fn protected_p(s: &PassageState, i: usize, j: usize) -> bool {
    s.prot.contains(&(i, j))
}

pub fn declared_p(s: &PassageState) -> bool {
    s.obs.is_some()
}

pub fn zero_p_gate(s: &PassageState, i: usize, j: usize) -> bool {
    s.obs.as_ref().is_some_and(|cols| zero_p(cols, i, j))
}

pub fn obst_p(s: &PassageState, i: usize, j: usize) -> bool {
    retained_p(s, i, j) && protected_p(s, i, j) && declared_p(s) && zero_p_gate(s, i, j)
}

pub fn wf_pair(s: &PassageState, i: usize, j: usize) -> bool {
    i != j && i < s.occ.len() && j < s.occ.len()
}

fn refined_cols(cols: &[Vec<usize>], v: &[usize], p: usize) -> Vec<Vec<usize>> {
    cols.iter()
        .map(|c| {
            if c == v {
                let mut nc = vec![p];
                nc.extend_from_slice(c);
                nc
            } else {
                c.clone()
            }
        })
        .collect()
}

pub fn refine_ok(s: &PassageState, v: &[usize], p: usize) -> bool {
    let Some(ref cols) = s.obs else {
        return false;
    };
    if p >= s.occ.len() || v.iter().any(|&idx| idx >= s.occ.len()) {
        return false;
    }
    let mut extended = vec![p];
    extended.extend_from_slice(v);
    let rcols = refined_cols(cols, v, p);
    cols.iter().any(|c| c == v)
        && !v.contains(&p)
        && s.prot
            .iter()
            .any(|&(r0, r1)| obst_p(s, r0, r1) && sep_col(&extended, r0, r1))
        && s.prot
            .iter()
            .all(|&(r0, r1)| !sep_p(cols, r0, r1) || sep_p(&rcols, r0, r1))
}

pub fn col_ok(s: &PassageState, c: &[usize]) -> bool {
    let Some(ref cols) = s.obs else {
        return false;
    };
    c.iter().all(|&p| p < s.occ.len())
        && !cols.iter().any(|ex| ex == c)
        && s.prot
            .iter()
            .any(|&(r0, r1)| obst_p(s, r0, r1) && sep_col(c, r0, r1))
}

pub fn pstep(s: &PassageState, e: &PEvent) -> PassageState {
    if matches!(e, PEvent::Halt) {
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
            if wf_pair(s, *i, *j)
                && next.wit.contains(&(*i, *j))
                && !next.prot.contains(&(*i, *j))
            {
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
                if let Some(ref cols) = s.obs {
                    next.obs = Some(refined_cols(cols, v, *p));
                    next.budget -= 1;
                }
            }
        }
        PEvent::AddCol(c) => {
            if col_ok(s, c) && s.licensed && s.budget > 0 {
                if let Some(ref mut cols) = next.obs {
                    cols.push(c.clone());
                    next.budget -= 1;
                }
            }
        }
        PEvent::Refuse(i, j) => {
            if wf_pair(s, *i, *j) && obst_p(s, *i, *j) && !next.refusals.contains(&(*i, *j)) {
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

pub fn preplay(events: &[PEvent], base: Option<&PassageState>) -> PassageState {
    let mut s = base.cloned().unwrap_or_default();
    for e in events {
        s = pstep(&s, e);
    }
    s
}

pub const DDC_ALPHABET: [&str; 8] = ["E", "R", "C", "I", "LAMBDA", "D", "M", "T"];

pub fn guard_holds(s: &PassageState, e: &PEvent) -> bool {
    if matches!(e, PEvent::Halt) {
        return !s.halted;
    }
    if s.halted {
        return false;
    }
    match e {
        PEvent::AdmitOcc(t) => !s.occ.contains(t),
        PEvent::AssertWit(i, j) => wf_pair(s, *i, *j) && !s.asserted.contains(&(*i, *j)),
        PEvent::AdmitWit(i, j) => {
            wf_pair(s, *i, *j) && s.asserted.contains(&(*i, *j)) && !s.wit.contains(&(*i, *j))
        }
        PEvent::Protect(i, j) => s.wit.contains(&(*i, *j)) && !s.prot.contains(&(*i, *j)),
        PEvent::DeclareObs => s.obs.is_none(),
        PEvent::RefineCol(v, p) => refine_ok(s, v, *p) && s.budget > 0,
        PEvent::AddCol(c) => col_ok(s, c) && s.licensed && s.budget > 0,
        PEvent::Refuse(i, j) => obst_p(s, *i, *j) && !s.refusals.contains(&(*i, *j)),
        PEvent::SetBudget(n) => *n != s.budget,
        PEvent::SetLicense(b) => *b != s.licensed,
        PEvent::Halt => false,
    }
}

pub fn accepted(s: &PassageState, e: &PEvent) -> bool {
    &pstep(s, e) != s
}

fn guard_name(e: &PEvent) -> &'static str {
    match e {
        PEvent::AdmitOcc(_) => "freshOcc",
        PEvent::AssertWit(_, _) => "wfAssert",
        PEvent::AdmitWit(_, _) => "assertedWit",
        PEvent::Protect(_, _) => "witnessedProt",
        PEvent::DeclareObs => "preObservational",
        PEvent::RefineCol(_, _) => "refineOk",
        PEvent::AddCol(_) => "colOk",
        PEvent::Refuse(_, _) => "obstRefuse",
        PEvent::SetBudget(_) => "budgetMove",
        PEvent::SetLicense(_) => "licenseMove",
        PEvent::Halt => "activeHalt",
    }
}

fn origin_name(e: &PEvent) -> &'static str {
    match e {
        PEvent::DeclareObs | PEvent::RefineCol(_, _) | PEvent::AddCol(_) | PEvent::Refuse(_, _) => {
            "int"
        }
        _ => "env",
    }
}

pub fn field_delta(s: &PassageState, t: &PassageState) -> [bool; 9] {
    [
        t.occ != s.occ,
        t.asserted != s.asserted,
        t.wit != s.wit,
        t.prot != s.prot,
        t.obs != s.obs,
        t.budget != s.budget,
        t.licensed != s.licensed,
        t.refusals != s.refusals,
        t.halted != s.halted,
    ]
}

pub fn obst_effect(s: &PassageState, t: &PassageState) -> &'static str {
    let before: Vec<(usize, usize)> = s
        .prot
        .iter()
        .copied()
        .filter(|&(a, b)| obst_p(s, a, b))
        .collect();
    let after: Vec<(usize, usize)> = t
        .prot
        .iter()
        .copied()
        .filter(|&(a, b)| obst_p(t, a, b))
        .collect();
    if before.iter().any(|r| !after.contains(r)) {
        "removed"
    } else if after.iter().any(|r| !before.contains(r)) {
        "created"
    } else if before.is_empty() {
        "untouched"
    } else {
        "preserved"
    }
}

pub fn budget_delta(s: &PassageState, t: &PassageState) -> &'static str {
    if t.budget == s.budget {
        "unchanged"
    } else if t.budget + 1 == s.budget {
        "spentOne"
    } else {
        "rewritten"
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransitionRecord {
    pub pre: PassageState,
    pub ev: PEvent,
    pub guard: &'static str,
    pub post: PassageState,
    pub cls: String,
    pub spend: &'static str,
    pub accepted: bool,
    pub origin: &'static str,
}

impl TransitionRecord {
    pub fn make(s: &PassageState, e: &PEvent) -> Self {
        let post = pstep(s, e);
        let g = guard_name(e);
        let oe = obst_effect(s, &post);
        let bd = budget_delta(s, &post);
        Self {
            pre: s.clone(),
            ev: e.clone(),
            guard: g,
            cls: format!("{g}:{oe}:{bd}"),
            spend: bd,
            accepted: &post != s,
            origin: origin_name(e),
            post,
        }
    }

    pub fn is_well_formed(&self) -> bool {
        self == &Self::make(&self.pre, &self.ev)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffObs {
    pub carrier_size: usize,
    pub zero_rel: Rel,
}

impl DiffObs {
    pub fn is_reflexive(&self) -> bool {
        (0..self.carrier_size).all(|x| self.zero_rel.contains(&(x, x)))
    }
    pub fn is_symmetric(&self) -> bool {
        self.zero_rel
            .iter()
            .all(|&(x, y)| self.zero_rel.contains(&(y, x)))
    }
    pub fn is_transitive(&self) -> bool {
        self.zero_rel.iter().all(|&(x, y)| {
            (0..self.carrier_size)
                .all(|z| !self.zero_rel.contains(&(y, z)) || self.zero_rel.contains(&(x, z)))
        })
    }
}

// ============================================================================
// Category 4: Refusal & Boundary (`refusal_and_boundary.py`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RSt {
    pub data: Vec<String>,
    pub tags: BTreeSet<usize>,
    pub refusals: usize,
    pub has_form: bool,
    pub insts: BTreeSet<usize>,
}

pub fn readmit_fact(s: &RSt, _tok: &str) -> RSt {
    let mut next = s.clone();
    next.refusals += 1;
    next
}

pub fn readmit_reify_tagged(s: &RSt, tok: &str) -> RSt {
    let mut next = s.clone();
    next.tags.insert(next.data.len());
    next.data.push(tok.to_string());
    next
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConstitutionDesc {
    pub dedup_admit: bool,
    pub guard_require: bool,
    pub guard_accept: bool,
    pub gate_budget: bool,
    pub gate_license: bool,
    pub cert_refusal: bool,
}

impl ConstitutionDesc {
    pub fn to_index(self) -> usize {
        let bits = [
            self.dedup_admit,
            self.guard_require,
            self.guard_accept,
            self.gate_budget,
            self.gate_license,
            self.cert_refusal,
        ];
        bits.iter()
            .enumerate()
            .fold(0usize, |acc, (k, &b)| acc | (usize::from(b) << k))
    }

    pub fn from_index(idx: usize) -> Self {
        Self {
            dedup_admit: (idx & 1) != 0,
            guard_require: (idx & 2) != 0,
            guard_accept: (idx & 4) != 0,
            gate_budget: (idx & 8) != 0,
            gate_license: (idx & 16) != 0,
            cert_refusal: (idx & 32) != 0,
        }
    }
}

// ============================================================================
// Category 7: Derivation Engine (`derivation_engine.py`)
// ============================================================================

#[derive(Debug, Clone)]
pub struct DerivationNode {
    pub node_id: usize,
    pub depth: usize,
    pub status: String,
    certified: bool,
}

impl DerivationNode {
    pub fn new(node_id: usize, depth: usize) -> Self {
        Self {
            node_id,
            depth,
            status: "open".to_string(),
            certified: false,
        }
    }

    pub fn set_certified(&mut self, value: bool) -> Result<(), AlephError> {
        if value {
            return Err(AlephError::DomainDefect {
                code: "REFUSED_UNVERIFIED_SOURCE_CERTIFICATE".to_string(),
                detail: "use the source-engine adapter".to_string(),
            });
        }
        self.certified = false;
        Ok(())
    }

    pub fn is_certified(&self) -> bool {
        self.certified
    }
}

#[derive(Debug, Clone)]
pub struct DerivationTree {
    pub reading: String,
    pub nodes: Vec<DerivationNode>,
}

impl DerivationTree {
    pub fn new(reading: &str) -> Self {
        Self {
            reading: reading.to_string(),
            nodes: Vec::new(),
        }
    }

    pub fn certification_status(&self) -> &'static str {
        "SOURCE_ENGINE_REPLAY_REQUIRED"
    }

    pub fn all_certified(&self) -> bool {
        false
    }
}

// ============================================================================
// Category 8: Constructive Positive Apartness (`apartness.py`)
// ============================================================================

pub fn all_relations(n: usize) -> Result<Vec<Rel>, AlephError> {
    if n > 4 {
        return Err(AlephError::OutOfRange {
            field: "n".to_string(),
            detail: "all_relations bounded to n <= 4".to_string(),
        });
    }
    let pairs: Vec<(usize, usize)> = (0..n).flat_map(|i| (0..n).map(move |j| (i, j))).collect();
    let total = 1usize << pairs.len();
    let mut out = Vec::with_capacity(total);
    for mask in 0..total {
        let mut r = BTreeSet::new();
        for (bit, &p) in pairs.iter().enumerate() {
            if ((mask >> bit) & 1) == 1 {
                r.insert(p);
            }
        }
        out.push(r);
    }
    Ok(out)
}

pub fn is_apart(n: usize, r: &Rel) -> bool {
    let valid = r.iter().all(|&(x, y)| x < n && y < n);
    valid && rel_irreflexive(r) && rel_symmetric(r) && rel_cotransitive(r, n)
}

pub fn indist_is_equivalence(n: usize, r: &Rel) -> bool {
    let indist = |x: usize, y: usize| !r.contains(&(x, y));
    let refl = (0..n).all(|x| indist(x, x));
    let symm = (0..n).all(|x| (0..n).all(|y| !indist(x, y) || indist(y, x)));
    let trans = (0..n).all(|x| {
        (0..n).all(|y| (0..n).all(|z| !(indist(x, y) && indist(y, z)) || indist(x, z)))
    });
    refl && symm && trans
}

pub fn equivalence_theorem_exhaustive(max_n: usize) -> Result<bool, AlephError> {
    for n in 1..=max_n {
        for r in all_relations(n)? {
            if is_apart(n, &r) && !indist_is_equivalence(n, &r) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

// ============================================================================
// Category 9: Primitive Contact (`primitive_contact.py`)
// ============================================================================

pub struct WitnessedDiffBool {
    pub a: bool,
    pub b: bool,
}

impl WitnessedDiffBool {
    pub fn canonical() -> Self {
        Self { a: false, b: true }
    }

    pub fn delta(&self, x: bool, y: bool) -> bool {
        !x && y
    }

    pub fn is_diag_zero(&self, x: bool) -> bool {
        !self.delta(x, x)
    }

    pub fn is_witness_nonzero(&self) -> bool {
        self.delta(self.a, self.b)
    }

    pub fn kernel_apart(&self, x: bool, y: bool) -> bool {
        self.delta(x, y)
    }
}

#[derive(Debug, Clone)]
pub struct ContactKernel {
    pub size: usize,
    pub contacts: BTreeSet<(BTreeSet<usize>, BTreeSet<usize>)>,
}

impl ContactKernel {
    pub fn touches(&self, a: &BTreeSet<usize>, b: &BTreeSet<usize>) -> bool {
        if a.is_empty() || b.is_empty() {
            return false;
        }
        if a.intersection(b).next().is_some() {
            return true;
        }
        self.contacts.contains(&(a.clone(), b.clone()))
            || self.contacts.contains(&(b.clone(), a.clone()))
    }

    pub fn separated(&self, a: &BTreeSet<usize>, b: &BTreeSet<usize>) -> bool {
        !self.touches(a, b)
    }
}

// ============================================================================
// Category 10: Attachment Ladder (`attachment_ladder.py`)
// ============================================================================

pub fn lawful_to(pi: impl Fn(usize) -> usize, rounds: usize) -> bool {
    (0..=rounds).all(|k| pi(k + 1) <= k)
}

pub fn up_block(s: &PassageState, p: usize) -> Vec<PEvent> {
    let tok = s.occ.iter().copied().max().map_or(0, |m| m + 1);
    let child_pos = s.occ.len();
    vec![
        PEvent::AdmitOcc(tok),
        PEvent::AssertWit(p, child_pos),
        PEvent::AdmitWit(p, child_pos),
        PEvent::Protect(p, child_pos),
    ]
}

pub fn up_family(s: &PassageState) -> Vec<Vec<PEvent>> {
    (0..s.occ.len()).map(|p| up_block(s, p)).collect()
}

pub fn attach_checked(s: &PassageState, p: usize) -> Result<PassageState, AlephError> {
    if p < s.occ.len() && !s.halted {
        Ok(preplay(&up_block(s, p), Some(s)))
    } else {
        Err(AlephError::DomainDefect {
            code: "refusedParent".to_string(),
            detail: format!("parent {p} >= occ_len {}", s.occ.len()),
        })
    }
}

pub fn shell_guard(dim: usize, cell_boundary: &[usize]) -> bool {
    cell_boundary.len() == dim + 1 && cell_boundary.windows(2).all(|w| w[0] < w[1])
}

// ============================================================================
// Category 11 & 13: Renaming Structure & Presentation Relativity
// ============================================================================

pub fn all_permutations(n: usize) -> Result<Vec<Vec<usize>>, AlephError> {
    if n > 7 {
        return Err(AlephError::OutOfRange {
            field: "n".to_string(),
            detail: "all_permutations bounded to n <= 7".to_string(),
        });
    }
    fn permute(cur: &mut Vec<usize>, used: &mut Vec<bool>, n: usize, out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for i in 0..n {
            if !used[i] {
                used[i] = true;
                cur.push(i);
                permute(cur, used, n, out);
                cur.pop();
                used[i] = false;
            }
        }
    }
    let mut out = Vec::new();
    permute(&mut Vec::new(), &mut vec![false; n], n, &mut out);
    Ok(out)
}

pub fn apply_perm_pair(p: &[usize], pair: (usize, usize)) -> Result<(usize, usize), AlephError> {
    let mut sorted = p.to_vec();
    sorted.sort();
    let expected: Vec<usize> = (0..p.len()).collect();
    if sorted != expected || pair.0 >= p.len() || pair.1 >= p.len() {
        return Err(AlephError::MalformedInput(
            "REFUSED_SHAPE: permutation action outside its declared carrier".to_string(),
        ));
    }
    Ok((p[pair.0], p[pair.1]))
}

pub fn apply_perm_rel(p: &[usize], r: &Rel) -> Result<Rel, AlephError> {
    r.iter().map(|&pair| apply_perm_pair(p, pair)).collect()
}

pub fn are_isomorphic_relations(n: usize, r1: &Rel, r2: &Rel) -> Result<bool, AlephError> {
    if r1.len() != r2.len() {
        return Ok(false);
    }
    for p in all_permutations(n)? {
        if &apply_perm_rel(&p, r1)? == r2 {
            return Ok(true);
        }
    }
    Ok(false)
}

pub fn automorphism_group(n: usize, r: &Rel) -> Result<Vec<Vec<usize>>, AlephError> {
    let mut out = Vec::new();
    for p in all_permutations(n)? {
        if &apply_perm_rel(&p, r)? == r {
            out.push(p);
        }
    }
    Ok(out)
}

pub fn iso_canon_key(n: usize, r: &Rel) -> Result<Vec<(usize, usize)>, AlephError> {
    let mut best: Option<Vec<(usize, usize)>> = None;
    for p in all_permutations(n)? {
        let mut img: Vec<(usize, usize)> = apply_perm_rel(&p, r)?.into_iter().collect();
        img.sort();
        if best.as_ref().is_none_or(|b| &img < b) {
            best = Some(img);
        }
    }
    Ok(best.unwrap_or_default())
}

#[derive(Debug, Clone)]
pub struct FrameTransformation {
    pub source_frame: String,
    pub target_frame: String,
    pub mapping: BTreeMap<usize, usize>,
}

impl FrameTransformation {
    pub fn try_new(
        source_frame: &str,
        target_frame: &str,
        mapping: BTreeMap<usize, usize>,
    ) -> Result<Self, AlephError> {
        let vals: BTreeSet<usize> = mapping.values().copied().collect();
        if vals.len() != mapping.len() {
            return Err(AlephError::MalformedInput(
                "REFUSED_SHAPE: frame coordinate change must be bijective on its image"
                    .to_string(),
            ));
        }
        Ok(Self {
            source_frame: source_frame.to_string(),
            target_frame: target_frame.to_string(),
            mapping,
        })
    }

    pub fn transform_rel(&self, r: &Rel) -> Result<Rel, AlephError> {
        let mut out = BTreeSet::new();
        for &(a, b) in r {
            let ta = self.mapping.get(&a).copied().ok_or_else(|| {
                AlephError::OutOfRange {
                    field: "mapping".to_string(),
                    detail: format!("missing vertex {a}"),
                }
            })?;
            let tb = self.mapping.get(&b).copied().ok_or_else(|| {
                AlephError::OutOfRange {
                    field: "mapping".to_string(),
                    detail: format!("missing vertex {b}"),
                }
            })?;
            out.insert((ta, tb));
        }
        Ok(out)
    }
}

// ============================================================================
// Category 12: Observer Inventory & ObserverPresheaf (`observer_inventory.py`)
// ============================================================================

pub const OBSERVER_SLOTS: [&str; 9] = [
    "carrier",
    "local_state",
    "support",
    "defect",
    "reversal",
    "closure",
    "residual",
    "maps",
    "terminal",
];

pub type GenContext = (usize, Vec<Option<usize>>);

pub fn contexts(r: &GenRegime) -> Vec<GenContext> {
    let mut out = Vec::new();
    let n_opts = r.n_data() + 1;
    for (f, &arity) in r.forms.iter().enumerate() {
        let total = n_opts.pow(arity as u32);
        let mut slots = vec![None; arity];
        for idx in 0..total {
            let mut tmp = idx;
            for slot in slots.iter_mut().rev() {
                let v = tmp % n_opts;
                *slot = if v == 0 { None } else { Some(v - 1) };
                tmp /= n_opts;
            }
            if slots.iter().any(Option::is_none) {
                out.push((f, slots.clone()));
            }
        }
    }
    out
}

pub fn plug(c: &GenContext, d: usize) -> GenInst {
    (
        c.0,
        c.1.iter().map(|s| s.unwrap_or(d)).collect(),
    )
}

pub fn derivable(r: &GenRegime, inst: &GenInst) -> bool {
    r.rules.contains(&inst.0) || r.insts.contains(inst)
}

pub fn profile(r: &GenRegime, d: usize) -> BTreeSet<GenContext> {
    contexts(r)
        .into_iter()
        .filter(|c| derivable(r, &plug(c, d)))
        .collect()
}

pub fn regime_separable(r: &GenRegime, i: usize, j: usize) -> bool {
    profile(r, i) != profile(r, j)
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MeasurementContext {
    pub observables: Vec<String>,
}

impl MeasurementContext {
    pub fn try_new(observables: &[&str]) -> Result<Self, AlephError> {
        if observables.iter().any(|o| o.is_empty()) {
            return Err(AlephError::MalformedInput(
                "observable names must be nonempty".to_string(),
            ));
        }
        let mut sorted: Vec<String> = observables.iter().map(|s| (*s).to_string()).collect();
        sorted.sort();
        sorted.dedup();
        if sorted.len() != observables.len() {
            return Err(AlephError::MalformedInput(
                "measurement context cannot repeat an observable".to_string(),
            ));
        }
        Ok(Self {
            observables: sorted,
        })
    }

    pub fn intersection(&self, other: &Self) -> Self {
        let common: Vec<String> = self
            .observables
            .iter()
            .filter(|o| other.observables.contains(o))
            .cloned()
            .collect();
        Self {
            observables: common,
        }
    }
}

#[derive(Debug, Clone)]
pub struct LocalSection {
    pub context: MeasurementContext,
    pub distribution: BTreeMap<Vec<i8>, f64>,
}

impl LocalSection {
    pub fn try_new(
        context: MeasurementContext,
        distribution: BTreeMap<Vec<i8>, f64>,
    ) -> Result<Self, AlephError> {
        let mut total = 0.0;
        for (outcome, &prob) in &distribution {
            if outcome.len() != context.observables.len()
                || outcome.iter().any(|&x| x != -1 && x != 1)
            {
                return Err(AlephError::MalformedInput(
                    "outcomes must be binary {-1, 1} assignments of declared arity".to_string(),
                ));
            }
            if !prob.is_finite() || prob < 0.0 {
                return Err(AlephError::OutOfRange {
                    field: "probability".to_string(),
                    detail: "probabilities must be finite and nonnegative".to_string(),
                });
            }
            total += prob;
        }
        if (total - 1.0).abs() > 1e-7 {
            return Err(AlephError::MalformedInput(
                "probability section must have total mass 1".to_string(),
            ));
        }
        Ok(Self {
            context,
            distribution,
        })
    }

    pub fn marginal(&self, target_obs: &[String]) -> Result<Self, AlephError> {
        let target_refs: Vec<&str> = target_obs.iter().map(String::as_str).collect();
        let sub_ctx = MeasurementContext::try_new(&target_refs)?;
        let mut indices = Vec::with_capacity(sub_ctx.observables.len());
        for o in &sub_ctx.observables {
            let idx = self
                .context
                .observables
                .iter()
                .position(|x| x == o)
                .ok_or_else(|| {
                    AlephError::MalformedInput(format!("target observable {o} not in context"))
                })?;
            indices.push(idx);
        }
        let mut new_dist: BTreeMap<Vec<i8>, f64> = BTreeMap::new();
        for (outcome, &prob) in &self.distribution {
            let proj: Vec<i8> = indices.iter().map(|&i| outcome[i]).collect();
            *new_dist.entry(proj).or_insert(0.0) += prob;
        }
        Self::try_new(sub_ctx, new_dist)
    }

    pub fn correlator(&self, obs1: &str, obs2: &str) -> Result<f64, AlephError> {
        let i1 = self
            .context
            .observables
            .iter()
            .position(|o| o == obs1)
            .ok_or_else(|| AlephError::MalformedInput(format!("missing {obs1}")))?;
        let i2 = self
            .context
            .observables
            .iter()
            .position(|o| o == obs2)
            .ok_or_else(|| AlephError::MalformedInput(format!("missing {obs2}")))?;
        let mut val = 0.0;
        for (outcome, &prob) in &self.distribution {
            val += f64::from(outcome[i1]) * f64::from(outcome[i2]) * prob;
        }
        Ok(val)
    }
}

#[derive(Debug, Clone)]
pub struct ObserverPresheaf {
    pub contexts: Vec<MeasurementContext>,
    pub sections: BTreeMap<MeasurementContext, LocalSection>,
}

impl ObserverPresheaf {
    pub fn check_cech_0_cycle_compatibility(&self, tol: f64) -> Result<(bool, usize), AlephError> {
        let mut discrepancies = 0usize;
        for i in 0..self.contexts.len() {
            for j in (i + 1)..self.contexts.len() {
                let c1 = &self.contexts[i];
                let c2 = &self.contexts[j];
                let inter = c1.intersection(c2);
                if inter.observables.is_empty() {
                    continue;
                }
                let s1 = self
                    .sections
                    .get(c1)
                    .ok_or_else(|| AlephError::MalformedInput("missing section".to_string()))?
                    .marginal(&inter.observables)?;
                let s2 = self
                    .sections
                    .get(c2)
                    .ok_or_else(|| AlephError::MalformedInput("missing section".to_string()))?
                    .marginal(&inter.observables)?;
                let mut keys: BTreeSet<&Vec<i8>> = s1.distribution.keys().collect();
                keys.extend(s2.distribution.keys());
                let tv = 0.5
                    * keys
                        .into_iter()
                        .map(|k| {
                            (s1.distribution.get(k).copied().unwrap_or(0.0)
                                - s2.distribution.get(k).copied().unwrap_or(0.0))
                            .abs()
                        })
                        .sum::<f64>();
                if tv > tol {
                    discrepancies += 1;
                }
            }
        }
        Ok((discrepancies == 0, discrepancies))
    }

    pub fn compute_chsh_correlator(
        &self,
        a1: &str,
        a2: &str,
        b1: &str,
        b2: &str,
    ) -> Result<f64, AlephError> {
        let get_corr = |x: &str, y: &str| -> Result<f64, AlephError> {
            let ctx = MeasurementContext::try_new(&[x, y])?;
            let sec = self
                .sections
                .get(&ctx)
                .ok_or_else(|| AlephError::MalformedInput(format!("missing context ({x}, {y})")))?;
            sec.correlator(x, y)
        };
        Ok(get_corr(a1, b1)? + get_corr(a1, b2)? + get_corr(a2, b1)? - get_corr(a2, b2)?)
    }

    pub fn cech_gluing_obstruction(
        &self,
        a1: &str,
        a2: &str,
        b1: &str,
        b2: &str,
    ) -> Result<f64, AlephError> {
        let corrs = [
            MeasurementContext::try_new(&[a1, b1])?
                .let_sec(self)?
                .correlator(a1, b1)?,
            MeasurementContext::try_new(&[a1, b2])?
                .let_sec(self)?
                .correlator(a1, b2)?,
            MeasurementContext::try_new(&[a2, b1])?
                .let_sec(self)?
                .correlator(a2, b1)?,
            MeasurementContext::try_new(&[a2, b2])?
                .let_sec(self)?
                .correlator(a2, b2)?,
        ];
        let mut largest = 0.0_f64;
        for s0 in [-1.0_f64, 1.0] {
            for s1 in [-1.0_f64, 1.0] {
                for s2 in [-1.0_f64, 1.0] {
                    for s3 in [-1.0_f64, 1.0] {
                        if (s0 * s1 * s2 * s3 + 1.0).abs() < 1e-9 {
                            let val = s0 * corrs[0] + s1 * corrs[1] + s2 * corrs[2] + s3 * corrs[3];
                            if val > largest {
                                largest = val;
                            }
                        }
                    }
                }
            }
        }
        Ok((largest - 2.0).max(0.0))
    }

    pub fn has_global_gluing(&self, tol: f64) -> Result<bool, AlephError> {
        let (compat, _) = self.check_cech_0_cycle_compatibility(tol)?;
        let viol = self.cech_gluing_obstruction("A1", "A2", "B1", "B2")?;
        Ok(compat && viol <= tol)
    }
}

impl MeasurementContext {
    fn let_sec<'a>(&self, presheaf: &'a ObserverPresheaf) -> Result<&'a LocalSection, AlephError> {
        presheaf
            .sections
            .get(self)
            .ok_or_else(|| AlephError::MalformedInput("missing section for context".to_string()))
    }
}

pub fn make_bipartite_section(c: MeasurementContext, corr: f64) -> Result<LocalSection, AlephError> {
    if !corr.is_finite() || !(-1.0..=1.0).contains(&corr) || c.observables.len() != 2 {
        return Err(AlephError::OutOfRange {
            field: "corr".to_string(),
            detail: "correlation must be in [-1, 1] for bipartite context".to_string(),
        });
    }
    let p_eq = (1.0 + corr) / 4.0;
    let p_neq = (1.0 - corr) / 4.0;
    let dist = BTreeMap::from([
        (vec![1, 1], p_eq),
        (vec![1, -1], p_neq),
        (vec![-1, 1], p_neq),
        (vec![-1, -1], p_eq),
    ]);
    LocalSection::try_new(c, dist)
}

pub fn bell_chsh_contexts() -> Result<Vec<MeasurementContext>, AlephError> {
    Ok(vec![
        MeasurementContext::try_new(&["A1", "B1"])?,
        MeasurementContext::try_new(&["A1", "B2"])?,
        MeasurementContext::try_new(&["A2", "B1"])?,
        MeasurementContext::try_new(&["A2", "B2"])?,
    ])
}

pub fn classical_lhv_fixture() -> Result<ObserverPresheaf, AlephError> {
    let ctxs = bell_chsh_contexts()?;
    let mut sections = BTreeMap::new();
    for c in &ctxs {
        sections.insert(
            c.clone(),
            LocalSection::try_new(
                c.clone(),
                BTreeMap::from([
                    (vec![1, 1], 1.0),
                    (vec![1, -1], 0.0),
                    (vec![-1, 1], 0.0),
                    (vec![-1, -1], 0.0),
                ]),
            )?,
        );
    }
    Ok(ObserverPresheaf {
        contexts: ctxs,
        sections,
    })
}

pub fn rational_pythagorean_bell_fixture() -> Result<ObserverPresheaf, AlephError> {
    let ctxs = bell_chsh_contexts()?;
    let corrs = [0.8, 0.8, 0.8, -0.4];
    let mut sections = BTreeMap::new();
    for (c, corr) in ctxs.iter().zip(corrs) {
        sections.insert(c.clone(), make_bipartite_section(c.clone(), corr)?);
    }
    Ok(ObserverPresheaf {
        contexts: ctxs,
        sections,
    })
}

pub fn pr_box_fixture() -> Result<ObserverPresheaf, AlephError> {
    let ctxs = bell_chsh_contexts()?;
    let corrs = [1.0, 1.0, 1.0, -1.0];
    let mut sections = BTreeMap::new();
    for (c, corr) in ctxs.iter().zip(corrs) {
        sections.insert(c.clone(), make_bipartite_section(c.clone(), corr)?);
    }
    Ok(ObserverPresheaf {
        contexts: ctxs,
        sections,
    })
}

// ============================================================================
// Category 14-19: Controller, Trace, Stable Content, Weights, Represented, Endogenous
// ============================================================================

pub const KIND_NAMES: [&str; 10] = [
    "admitOcc",
    "admitWit",
    "protect",
    "declareObs",
    "refineCol",
    "addCol",
    "refuse",
    "setBudget",
    "setLicense",
    "halt",
];

pub type KindDesc = [bool; 10];
pub const FULL_K: KindDesc = [true; 10];

pub fn all_kinds() -> Vec<KindDesc> {
    let mut out = Vec::with_capacity(1024);
    for mask in 0..1024usize {
        let mut arr = [false; 10];
        for (i, slot) in arr.iter_mut().enumerate() {
            *slot = ((mask >> i) & 1) == 1;
        }
        out.push(arr);
    }
    out
}

pub fn full_without(name: &str) -> Result<KindDesc, AlephError> {
    let idx = KIND_NAMES.iter().position(|&k| k == name).ok_or_else(|| {
        AlephError::MalformedInput(format!("unknown event kind: {name}"))
    })?;
    let mut desc = FULL_K;
    desc[idx] = false;
    Ok(desc)
}

pub fn enabled(d: &KindDesc, e: &PEvent) -> bool {
    match e {
        PEvent::AssertWit(_, _) => true,
        PEvent::AdmitOcc(_) => d[0],
        PEvent::AdmitWit(_, _) => d[1],
        PEvent::Protect(_, _) => d[2],
        PEvent::DeclareObs => d[3],
        PEvent::RefineCol(_, _) => d[4],
        PEvent::AddCol(_) => d[5],
        PEvent::Refuse(_, _) => d[6],
        PEvent::SetBudget(_) => d[7],
        PEvent::SetLicense(_) => d[8],
        PEvent::Halt => d[9],
    }
}

pub fn interp_k(d: &KindDesc, s: &PassageState, e: &PEvent) -> PassageState {
    if enabled(d, e) {
        pstep(s, e)
    } else {
        s.clone()
    }
}

pub fn response_live(d: &KindDesc) -> bool {
    d[4] && d[5] && d[7]
}

pub fn are_independent_events(e1: &PEvent, e2: &PEvent) -> bool {
    let tag = |e: &PEvent| match e {
        PEvent::AdmitOcc(_) => "admitOcc",
        PEvent::AssertWit(_, _) => "assertWit",
        PEvent::AdmitWit(_, _) => "admitWit",
        PEvent::Protect(_, _) => "protect",
        PEvent::SetBudget(_) => "setBudget",
        PEvent::SetLicense(_) => "setLicense",
        _ => "other",
    };
    matches!(
        (tag(e1), tag(e2)),
        ("assertWit", "setBudget")
            | ("setBudget", "assertWit")
            | ("admitWit", "setBudget")
            | ("setBudget", "admitWit")
            | ("protect", "setBudget")
            | ("setBudget", "protect")
            | ("admitOcc", "setLicense")
            | ("setLicense", "admitOcc")
    )
}

pub fn trace_commutes(s: &PassageState, e1: &PEvent, e2: &PEvent) -> bool {
    pstep(&pstep(s, e1), e2) == pstep(&pstep(s, e2), e1)
}

pub fn prot_sep(s: &PassageState, i: usize, j: usize) -> bool {
    s.obs
        .as_ref()
        .is_some_and(|cols| s.prot.contains(&(i, j)) && sep_p(cols, i, j))
}

pub fn has_relational_inertia(
    s: &PassageState,
    i: usize,
    j: usize,
    post_states: &[PassageState],
) -> bool {
    prot_sep(s, i, j) && post_states.iter().all(|ns| prot_sep(ns, i, j))
}

pub fn total_weights(carrier: &[usize], w: &BTreeMap<usize, u64>) -> Result<u64, AlephError> {
    let unique: BTreeSet<usize> = carrier.iter().copied().collect();
    if unique.len() != carrier.len() || w.keys().any(|k| !unique.contains(k)) {
        return Err(AlephError::MalformedInput(
            "REFUSED_SHAPE: weights require a declared finite natural-number carrier".to_string(),
        ));
    }
    let mut sum = 0u64;
    for &p in carrier {
        sum = sum
            .checked_add(w.get(&p).copied().unwrap_or(0))
            .ok_or_else(|| AlephError::ArithmeticOverflow("weight sum overflow".to_string()))?;
    }
    Ok(sum)
}

pub fn same_profile(
    carrier: &[usize],
    w: &BTreeMap<usize, u64>,
    v: &BTreeMap<usize, u64>,
) -> Result<bool, AlephError> {
    let tw = total_weights(carrier, w)?;
    let tv = total_weights(carrier, v)?;
    if tw == 0 || tv == 0 {
        return Ok(false);
    }
    for &p in carrier {
        let wp = u128::from(w.get(&p).copied().unwrap_or(0));
        let vp = u128::from(v.get(&p).copied().unwrap_or(0));
        if wp * u128::from(tv) != vp * u128::from(tw) {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn same_ray(
    carrier: &[usize],
    w: &BTreeMap<usize, u64>,
    v: &BTreeMap<usize, u64>,
) -> Result<bool, AlephError> {
    let tw = total_weights(carrier, w)?;
    let tv = total_weights(carrier, v)?;
    if tw == 0 || tv == 0 {
        return Ok(tw == tv);
    }
    for &p in carrier {
        let wp = u128::from(w.get(&p).copied().unwrap_or(0));
        let vp = u128::from(v.get(&p).copied().unwrap_or(0));
        if u128::from(tv) * wp != u128::from(tw) * vp {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn transport_weights(
    mapping: &BTreeMap<usize, usize>,
    w: &BTreeMap<usize, u64>,
) -> Result<BTreeMap<usize, u64>, AlephError> {
    let mut out: BTreeMap<usize, u64> = BTreeMap::new();
    for (&src, &val) in w {
        let dst = mapping.get(&src).copied().unwrap_or(src);
        let entry = out.entry(dst).or_insert(0);
        *entry = entry
            .checked_add(val)
            .ok_or_else(|| AlephError::ArithmeticOverflow("weight transport overflow".to_string()))?;
    }
    Ok(out)
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RepresentedWorld {
    pub data: Vec<usize>,
    pub views: Vec<Vec<usize>>,
    pub reqs: Vec<(usize, usize)>,
    pub refusals: Vec<(usize, usize)>,
    pub budget: usize,
    pub aug_licensed: bool,
    pub notes: Vec<usize>,
}

pub fn world_sat(w: &RepresentedWorld, r: (usize, usize)) -> bool {
    w.views
        .iter()
        .any(|c| c.contains(&r.0) != c.contains(&r.1))
}

pub fn world_viol(w: &RepresentedWorld, r: (usize, usize)) -> bool {
    w.reqs.contains(&r) && !world_sat(w, r)
}

pub fn world_quiescent(w: &RepresentedWorld) -> bool {
    w.reqs.iter().all(|&r| world_sat(w, r))
}

pub fn effectual_outside_dichotomy_check<T: PartialEq>(
    w1: &RepresentedWorld,
    w2: &RepresentedWorld,
    evaluator: impl Fn(&RepresentedWorld) -> T,
) -> bool {
    let same_support = w1.data == w2.data
        && w1.views == w2.views
        && w1.reqs == w2.reqs
        && w1.refusals == w2.refusals
        && w1.budget == w2.budget
        && w1.aug_licensed == w2.aug_licensed;
    if same_support {
        evaluator(w1) == evaluator(w2)
    } else {
        true
    }
}

// ============================================================================
// Canonical exact snapshot codec (`canonical.py` port)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonicalValue {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Rat(ExactRational),
    FloatRefused,
    List(Vec<CanonicalValue>),
    Map(BTreeMap<String, CanonicalValue>),
}

pub fn canonical_json_bytes(val: &CanonicalValue) -> Result<Vec<u8>, AlephError> {
    fn to_json_val(v: &CanonicalValue) -> Result<Value, AlephError> {
        match v {
            CanonicalValue::Null => Ok(Value::Null),
            CanonicalValue::Bool(b) => Ok(Value::Bool(*b)),
            CanonicalValue::Int(i) => Ok(Value::from(*i)),
            CanonicalValue::Str(s) => Ok(Value::String(s.clone())),
            CanonicalValue::Rat(r) => Ok(Value::String(format!("{}/{}", r.num(), r.den()))),
            CanonicalValue::FloatRefused => Err(AlephError::MalformedInput(
                "REFUSED_FLOAT: numerical realization cannot enter exact snapshot".to_string(),
            )),
            CanonicalValue::List(items) => {
                let mapped: Result<Vec<_>, _> = items.iter().map(to_json_val).collect();
                Ok(Value::Array(mapped?))
            }
            CanonicalValue::Map(m) => {
                let mut obj = serde_json::Map::new();
                for (k, val) in m {
                    obj.insert(k.clone(), to_json_val(val)?);
                }
                Ok(Value::Object(obj))
            }
        }
    }

    let jv = to_json_val(val)?;
    let mut s = serde_json::to_string(&jv)
        .map_err(|e| AlephError::SerializationFailed(e.to_string()))?;
    s.push('\n');
    Ok(s.into_bytes())
}

pub fn canonical_regime_snapshot(r: &GenRegime) -> Value {
    json!({
        "$type": "seed_and_regime.Regime",
        "data": r.data,
        "forms": r.forms,
    })
}
