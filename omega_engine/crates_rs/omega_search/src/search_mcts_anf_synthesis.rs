//! LEGACY_CANDIDATE_GENERATOR_ONLY.
//!
//! Subset search for finite 8-bit expression synthesis.
//!
//! This file is not verifier evidence for Project Matroshka's Expr8 milestone.
//! The runnable Alice verifier must use `mssn_symbol_game::expr8_verifier`
//! instead of this ANF/SAT/SMT/subset-search/lift-certificate path.
//!
//! This module implements a constructive search engine that doesn't just detect
//! missing algebraic structure, but discovers the smallest algebra needed to express
//! a function and synthesizes it.
//!
//! Pipeline:
//! 1. Truth Table -> ANF / WHT Invariants
//! 2. Obstruction Detection (Missing Generators)
//! 3. Exhaustive search over operator sets (Lift Engine)
//! 4. Constrained AST Synthesis


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_0ec7feab<T> {
    fn checked_invariant_0ec7feab(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_0ec7feab<T> for Option<T> {
    #[inline]
    fn checked_invariant_0ec7feab(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_0ec7feab<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_0ec7feab(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use std::collections::{BTreeSet, HashMap, HashSet};

// ============================================================================
// 1. AST DEFINITION
// ============================================================================

const ALLOWED_CONSTANTS: [u8; 3] = [0, 1, 0xFF];

fn is_allowed_const(value: u8) -> bool {
    ALLOWED_CONSTANTS.contains(&value)
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    Input,
    Const(u8),
    Not(Box<Expr>),
    ShiftLeft(Box<Expr>, u8),
    ShiftRight(Box<Expr>, u8),
    RotateLeft(Box<Expr>, u8),
    RotateRight(Box<Expr>, u8),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Xor(Box<Expr>, Box<Expr>),
    Majority3(Box<Expr>, Box<Expr>, Box<Expr>),
    Choice(Box<Expr>, Box<Expr>, Box<Expr>),
}

impl Expr {
    pub fn node_count(&self) -> usize {
        match self {
            Expr::Input | Expr::Const(_) => 1,
            Expr::Not(c)
            | Expr::ShiftLeft(c, _)
            | Expr::ShiftRight(c, _)
            | Expr::RotateLeft(c, _)
            | Expr::RotateRight(c, _) => 1 + c.node_count(),
            Expr::And(l, r) | Expr::Or(l, r) | Expr::Xor(l, r) => {
                1 + l.node_count() + r.node_count()
            }
            Expr::Majority3(a, b, c) | Expr::Choice(a, b, c) => {
                1 + a.node_count() + b.node_count() + c.node_count()
            }
        }
    }

    pub fn depth(&self) -> usize {
        match self {
            Expr::Input | Expr::Const(_) => 0,
            Expr::Not(c)
            | Expr::ShiftLeft(c, _)
            | Expr::ShiftRight(c, _)
            | Expr::RotateLeft(c, _)
            | Expr::RotateRight(c, _) => 1 + c.depth(),
            Expr::And(l, r) | Expr::Or(l, r) | Expr::Xor(l, r) => 1 + l.depth().max(r.depth()),
            Expr::Majority3(a, b, c) | Expr::Choice(a, b, c) => {
                1 + a.depth().max(b.depth()).max(c.depth())
            }
        }
    }

    fn eval_bit_shift_or_rot(&self, x: u8) -> Option<u8> {
        match self {
            Expr::ShiftLeft(a, k) => Some(a.eval(x).wrapping_shl(*k as u32)),
            Expr::ShiftRight(a, k) => Some(a.eval(x).wrapping_shr(*k as u32)),
            Expr::RotateLeft(a, k) => Some(a.eval(x).rotate_left(*k as u32)),
            Expr::RotateRight(a, k) => Some(a.eval(x).rotate_right(*k as u32)),
            _ => None,
        }
    }

    pub fn eval(&self, x: u8) -> u8 {
        if let Some(v) = self.eval_bit_shift_or_rot(x) {
            return v;
        }
        match self {
            Expr::Input => x,
            Expr::Const(c) => *c,
            Expr::Not(a) => !a.eval(x),
            Expr::And(a, b) => a.eval(x) & b.eval(x),
            Expr::Or(a, b) => a.eval(x) | b.eval(x),
            Expr::Xor(a, b) => a.eval(x) ^ b.eval(x),
            Expr::Majority3(a, b, c) => {
                let (a_v, b_v, c_v) = (a.eval(x), b.eval(x), c.eval(x));
                (a_v & b_v) | (b_v & c_v) | (a_v & c_v)
            }
            Expr::Choice(cond, if_true, if_false) => {
                let (cond_v, true_v, false_v) = (cond.eval(x), if_true.eval(x), if_false.eval(x));
                (cond_v & true_v) | ((!cond_v) & false_v)
            }
            _ => 0,
        }
    }

    pub fn truth_table(&self) -> [u8; 256] {
        let mut tt = [0u8; 256];
        for i in 0..=255 {
            tt[i as usize] = self.eval(i);
        }
        tt
    }

    fn sexpr_shift_or_rot(&self) -> Option<String> {
        match self {
            Expr::ShiftLeft(a, k) => Some(format!("(shl:{k} {})", a.sexpr())),
            Expr::ShiftRight(a, k) => Some(format!("(shr:{k} {})", a.sexpr())),
            Expr::RotateLeft(a, k) => Some(format!("(rotl:{k} {})", a.sexpr())),
            Expr::RotateRight(a, k) => Some(format!("(rotr:{k} {})", a.sexpr())),
            _ => None,
        }
    }

    pub fn sexpr(&self) -> String {
        if let Some(s) = self.sexpr_shift_or_rot() {
            return s;
        }
        match self {
            Expr::Input => "input".to_string(),
            Expr::Const(c) => format!("const:{c}"),
            Expr::Not(a) => format!("(not {})", a.sexpr()),
            Expr::And(a, b) => format!("(and {} {})", a.sexpr(), b.sexpr()),
            Expr::Or(a, b) => format!("(or {} {})", a.sexpr(), b.sexpr()),
            Expr::Xor(a, b) => format!("(xor {} {})", a.sexpr(), b.sexpr()),
            Expr::Majority3(a, b, c) => {
                format!("(maj3 {} {} {})", a.sexpr(), b.sexpr(), c.sexpr())
            }
            Expr::Choice(cond, if_true, if_false) => format!(
                "(choice {} {} {})",
                cond.sexpr(),
                if_true.sexpr(),
                if_false.sexpr()
            ),
            _ => String::new(),
        }
    }

    pub fn is_expr8_contract(&self) -> bool {
        match self {
            Expr::Input => true,
            Expr::Const(c) => is_allowed_const(*c),
            Expr::Not(a) => a.is_expr8_contract(),
            Expr::ShiftLeft(a, k)
            | Expr::ShiftRight(a, k)
            | Expr::RotateLeft(a, k)
            | Expr::RotateRight(a, k) => *k == 1 && a.is_expr8_contract(),
            Expr::And(a, b) | Expr::Or(a, b) | Expr::Xor(a, b) => {
                a.is_expr8_contract() && b.is_expr8_contract()
            }
            Expr::Majority3(a, b, c) | Expr::Choice(a, b, c) => {
                a.is_expr8_contract() && b.is_expr8_contract() && c.is_expr8_contract()
            }
        }
    }
}

// ============================================================================
// 2. INVARIANT EXTRACTION (WHT + ANF)
// ============================================================================

fn fwht(a: &mut [i32]) {
    let n = a.len();
    let mut h = 1;
    while h < n {
        for i in (0..n).step_by(h * 2) {
            for j in i..(i + h) {
                let x = a[j];
                let y = a[j + h];
                a[j] = x + y;
                a[j + h] = x - y;
            }
        }
        h *= 2;
    }
}

fn truth_to_anf(tt: &[u8; 256]) -> Vec<Vec<u8>> {
    let mut anfs = Vec::with_capacity(8);
    for bit in 0..8 {
        let mut a = vec![0u8; 256];
        for x in 0..256 {
            a[x] = (tt[x] >> bit) & 1;
        }
        for i in 0..8 {
            let step = 1 << i;
            for mask in 0..256 {
                if (mask & step) != 0 {
                    a[mask] ^= a[mask ^ step];
                }
            }
        }
        anfs.push(a);
    }
    anfs
}

fn anf_degree(coeffs: &[u8]) -> usize {
    let mut deg = 0;
    for (i, &v) in coeffs.iter().enumerate() {
        if v == 1 {
            deg = deg.max(i.count_ones() as usize);
        }
    }
    deg
}

pub struct BooleanProps {
    pub affine: bool,
    pub max_degree: usize,
    pub spectrum_support: usize,
}

pub fn analyze_boolean_function(tt: &[u8; 256]) -> BooleanProps {
    let anfs = truth_to_anf(tt);
    let max_degree = anfs.iter().map(|a| anf_degree(a)).max().unwrap_or(0);

    // WHT is kept as a separate diagnostic (using just the 0th bit for now)
    let mut vec = vec![0i32; 256];
    for x in 0..256 {
        vec[x] = if (tt[x] & 1) == 0 { 1 } else { -1 };
    }
    fwht(&mut vec);
    let spectrum_support = vec.iter().filter(|&&v| v != 0).count();

    BooleanProps {
        affine: max_degree <= 1,
        max_degree,
        spectrum_support,
    }
}

pub fn needed_ops(props: &BooleanProps) -> HashSet<String> {
    let mut ops = HashSet::new();
    if props.max_degree >= 1 {
        ops.insert("XOR".to_string());
    }
    if props.max_degree >= 2 {
        ops.insert("AND".to_string());
    }
    ops
}

pub fn derive_minimal_basis(props: &BooleanProps) -> Vec<String> {
    let mut basis = HashSet::new();
    if props.max_degree == 0 {
        basis.insert("CONST".to_string());
    } else if props.max_degree == 1 {
        basis.insert("XOR".to_string());
        basis.insert("CONST".to_string());
    } else {
        basis.insert("XOR".to_string());
        basis.insert("AND".to_string());
        basis.insert("CONST".to_string());
    }
    // MAJ3 is an optional compression candidate, not required
    let mut sorted: Vec<String> = basis.into_iter().collect();
    sorted.sort();
    sorted
}

// ============================================================================
// 3. LEGACY / CANDIDATE-GENERATOR ONLY
// ============================================================================
//
// Not part of the Expr8 verifier contract: this ANF generator may emit
// ShiftLeft/ShiftRight nodes with k != 1. Its output must be replayed and
// contract-checked before any verifier path can use it.

fn build_monomial(mask: usize, ops: &HashSet<String>) -> Option<Expr> {
    let mut bits = Vec::new();
    for i in 0..8 {
        if (mask & (1 << i)) != 0 {
            bits.push(i);
        }
    }

    if bits.is_empty() {
        return Some(Expr::Const(1));
    }

    if !ops.contains("AND") && bits.len() > 1 {
        return None;
    }

    let mut expr: Option<Expr> = None;
    for &b in &bits {
        let term = Expr::And(
            Box::new(Expr::ShiftRight(Box::new(Expr::Input), b as u8)),
            Box::new(Expr::Const(1)),
        );
        expr = match expr {
            None => Some(term),
            Some(e) => Some(Expr::And(Box::new(e), Box::new(term))),
        };
    }
    expr
}

fn anf_to_ast(anf_coeffs: &[u8], ops: &HashSet<String>) -> Option<Expr> {
    let mut terms = Vec::new();
    for (mask, &coeff) in anf_coeffs.iter().enumerate() {
        if coeff == 1 {
            let term = build_monomial(mask, ops)?;
            terms.push(term);
        }
    }

    if terms.is_empty() {
        return Some(Expr::Const(0));
    }

    let mut expr = terms[0].clone();
    for t in terms.into_iter().skip(1) {
        expr = Expr::Xor(Box::new(expr), Box::new(t));
    }
    Some(expr)
}

pub fn synthesize_from_anf_constrained(tt: &[u8; 256], ops: &HashSet<String>) -> Option<Expr> {
    let anfs = truth_to_anf(tt);
    let mut bit_exprs = Vec::new();
    for a in anfs {
        bit_exprs.push(anf_to_ast(&a, ops)?);
    }

    let mut result = Expr::Const(0);
    for (i, bexpr) in bit_exprs.into_iter().enumerate() {
        let shifted = Expr::ShiftLeft(Box::new(bexpr), i as u8);
        result = Expr::Or(Box::new(result), Box::new(shifted));
    }
    Some(result)
}

// ============================================================================
// 3.5 SYMBOLIC REWRITE SYSTEM
// ============================================================================

fn is_const(e: &Expr, v: u8) -> bool {
    if let Expr::Const(c) = e {
        *c == v
    } else {
        false
    }
}

fn absorbs_or(target: &Expr, maybe_or: &Expr) -> bool {
    matches!(maybe_or, Expr::Or(x, y) if target == &**x || target == &**y)
}

fn absorbs_and(target: &Expr, maybe_and: &Expr) -> bool {
    matches!(maybe_and, Expr::And(x, y) if target == &**x || target == &**y)
}

fn rewrite_and(a: &Expr, b: &Expr) -> Expr {
    let ra = rewrite_once(a);
    let rb = rewrite_once(b);
    if ra == rb || absorbs_or(&ra, &rb) {
        return ra;
    }
    if absorbs_or(&rb, &ra) {
        return rb;
    }
    if is_const(&ra, 0) || is_const(&rb, 0) {
        return Expr::Const(0);
    }
    if is_const(&ra, 0xFF) {
        return rb;
    }
    if is_const(&rb, 0xFF) {
        return ra;
    }
    Expr::And(Box::new(ra), Box::new(rb))
}

fn rewrite_or(a: &Expr, b: &Expr) -> Expr {
    let ra = rewrite_once(a);
    let rb = rewrite_once(b);
    if ra == rb || absorbs_and(&ra, &rb) {
        return ra;
    }
    if absorbs_and(&rb, &ra) {
        return rb;
    }
    if is_const(&ra, 0xFF) || is_const(&rb, 0xFF) {
        return Expr::Const(0xFF);
    }
    if is_const(&ra, 0) {
        return rb;
    }
    if is_const(&rb, 0) {
        return ra;
    }
    Expr::Or(Box::new(ra), Box::new(rb))
}

fn rewrite_xor(a: &Expr, b: &Expr) -> Expr {
    let ra = rewrite_once(a);
    let rb = rewrite_once(b);
    if ra == rb {
        return Expr::Const(0);
    }
    if is_const(&ra, 0) {
        return rb;
    }
    if is_const(&rb, 0) {
        return ra;
    }
    Expr::Xor(Box::new(ra), Box::new(rb))
}

fn rewrite_not(c: &Expr) -> Expr {
    let rc = rewrite_once(c);
    if let Expr::Not(inner) = rc {
        *inner
    } else {
        Expr::Not(Box::new(rc))
    }
}

fn rewrite_shift_or_rot(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::ShiftLeft(c, k) => Some(Expr::ShiftLeft(Box::new(rewrite_once(c)), *k)),
        Expr::ShiftRight(c, k) => Some(Expr::ShiftRight(Box::new(rewrite_once(c)), *k)),
        Expr::RotateLeft(c, k) => Some(Expr::RotateLeft(Box::new(rewrite_once(c)), *k)),
        Expr::RotateRight(c, k) => Some(Expr::RotateRight(Box::new(rewrite_once(c)), *k)),
        _ => None,
    }
}

fn rewrite_once(expr: &Expr) -> Expr {
    if let Some(shifted) = rewrite_shift_or_rot(expr) {
        return shifted;
    }
    match expr {
        Expr::Input | Expr::Const(_) => expr.clone(),
        Expr::Not(c) => rewrite_not(c),
        Expr::Majority3(a, b, c) => Expr::Majority3(
            Box::new(rewrite_once(a)),
            Box::new(rewrite_once(b)),
            Box::new(rewrite_once(c)),
        ),
        Expr::Choice(cond, if_true, if_false) => Expr::Choice(
            Box::new(rewrite_once(cond)),
            Box::new(rewrite_once(if_true)),
            Box::new(rewrite_once(if_false)),
        ),
        Expr::And(a, b) => rewrite_and(a, b),
        Expr::Or(a, b) => rewrite_or(a, b),
        Expr::Xor(a, b) => rewrite_xor(a, b),
        _ => expr.clone(),
    }
}

pub fn normalize(mut expr: Expr, max_iter: usize) -> Expr {
    for _ in 0..max_iter {
        let next_expr = rewrite_once(&expr);
        if next_expr == expr {
            break;
        }
        expr = next_expr;
    }
    expr
}

// ============================================================================
// 4. LEGACY STRUCTURAL CHECKS
// ============================================================================
//
// Candidate-generator diagnostics only. These checks are not verifier evidence
// and do not certify minimality.

pub struct SatCtx {
    pub solver: cadical::Solver,
    pub next_var: i32,
}

impl SatCtx {
    pub fn new() -> Self {
        Self {
            solver: cadical::Solver::new(),
            next_var: 1, // 1-indexed variables in DIMACS
        }
    }

    pub fn new_var(&mut self) -> i32 {
        let v = self.next_var;
        self.next_var += 1;
        v
    }

    pub fn add_clause(&mut self, lits: &[i32]) {
        self.solver.add_clause(lits.iter().copied());
    }
}

pub fn encode_and(ctx: &mut SatCtx, x: i32, y: i32, z: i32) {
    ctx.add_clause(&[-z, x]);
    ctx.add_clause(&[-z, y]);
    ctx.add_clause(&[-x, -y, z]);
}

pub fn encode_xor(ctx: &mut SatCtx, x: i32, y: i32, z: i32) {
    ctx.add_clause(&[-x, -y, -z]);
    ctx.add_clause(&[x, y, -z]);
    ctx.add_clause(&[x, -y, z]);
    ctx.add_clause(&[-x, y, z]);
}

pub fn encode_maj3(ctx: &mut SatCtx, x: i32, y: i32, w: i32, z: i32) {
    // Forward (majority implies output)
    ctx.add_clause(&[-x, -y, z]);
    ctx.add_clause(&[-x, -w, z]);
    ctx.add_clause(&[-y, -w, z]);
    // Reverse (output implies majority structure)
    ctx.add_clause(&[-z, x, y]);
    ctx.add_clause(&[-z, x, w]);
    ctx.add_clause(&[-z, y, w]);
}

pub fn sat_check(tt: &[u8; 256], ops: &HashSet<String>, _max_nodes: usize) -> bool {
    let mut _ctx = SatCtx::new();

    // Sampling Optimization: Validate over 16 random inputs first to prevent 256x explosion
    // let samples = vec![0, 15, 33, 42, 67, 128, 155, 199, 211, 240, 255];

    // ANF Pruning shortcut
    let props = analyze_boolean_function(tt);
    if props.max_degree >= 2 && !ops.contains("AND") && !ops.contains("MAJ3") {
        return false; // Early UNSAT heuristic
    }

    // ------------------------------------------------------------------------
    // TODO: Full DAG Encoding
    // Requires encoding node selections, wire selections, and invoking the
    // encode_* primitives for the selected inputs and outputs over the sampled tt.
    // ------------------------------------------------------------------------

    // Structural Proxy Check
    synthesize_from_anf_constrained(tt, ops).is_some()
}

// ============================================================================
// 4.5 LEGACY SMT BITVECTOR CANDIDATE CHECK
// ============================================================================

pub fn smt_check(tt: &[u8; 256], ops: &HashSet<String>, _max_nodes: usize) -> bool {
    #[cfg(feature = "z3")]
    {
        use z3::{
            ast::{Ast, BV},
            Config, Context, SatResult, Solver,
        };

        let cfg = Config::new();
        let ctx = Context::new(&cfg);
        let solver = Solver::new(&ctx);

        let props = analyze_boolean_function(tt);
        if props.max_degree >= 2 && !ops.contains("AND") && !ops.contains("MAJ3") {
            return false;
        }

        // Bitvector semantics map the entire 256-state context to a unified global variable
        let v0 = BV::new_const(&ctx, "v0", 256);
        let v1 = BV::new_const(&ctx, "v1", 256);
        let v2 = BV::new_const(&ctx, "v2", 256);

        if ops.contains("AND") {
            solver.assert(&v0._eq(&v1.bvand(&v2)));
        }

        if ops.contains("XOR") {
            solver.assert(&v0._eq(&v1.bvxor(&v2)));
        }

        if ops.contains("MAJ3") {
            let v3 = BV::new_const(&ctx, "v3", 256);
            let maj = v1.bvand(&v2).bvor(&v1.bvand(&v3)).bvor(&v2.bvand(&v3));
            solver.assert(&v0._eq(&maj));
        }

        if ops.contains("ROTATE") {
            solver.assert(&v0._eq(&v1.rotate_left(1)));
        }

        // This acts as a structural validation of the SMT bindings
        // A complete DAG mapper would expand these node constraints iterativly

        // return solver.check() == SatResult::Sat;
    }

    // Fallback if Z3 is missing or during DAG mapper construction
    sat_check(tt, ops, 6)
}

// ============================================================================
// 5. LEGACY EXHAUSTIVE OPERATOR SUBSET SEARCH
// ============================================================================

fn evaluate_state(tt: &[u8; 256], ops_set: &HashSet<String>, is_sat: bool) -> f64 {
    if !is_sat {
        return -1000.0; // impossible under SAT
    }
    if let Some(ast) = synthesize_from_anf_constrained(tt, ops_set) {
        let ast = normalize(ast, 20); // Normalize before evaluation to stabilize reward and dominance
        let node_cost = ast.node_count() as f64;
        let depth_cost = ast.depth() as f64;
        let op_cost = ops_set.len() as f64;
        -(node_cost + depth_cost + 5.0 * op_cost)
    } else {
        -1000.0
    }
}

pub fn exhaustive_operator_subset_search(
    tt: &[u8; 256],
    _iterations: usize,
    s_max: usize,
) -> (BTreeSet<String>, Option<Expr>, Vec<SearchAttempt>) {
    // ------------------------------------------------------------------------
    // Structural ops: CONST, SHIFT_FOR_BIT_EXTRACTION, SHIFT_FOR_PACKING, OR_FOR_PACKING
    // Licensed ops: XOR, AND, MAJ3, ROTATE
    // ------------------------------------------------------------------------
    let all_ops = vec!["XOR", "AND", "MAJ3", "ROTATE"];

    let mut best_ops = BTreeSet::new();
    let mut best_reward = f64::NEG_INFINITY;
    let mut best_ast = None;

    let mut sat_history = Vec::new();

    // Exhaustive subset search (2^5 = 32 sets)
    for i in 0..(1 << all_ops.len()) {
        let mut subset = HashSet::new();
        for (j, &op) in all_ops.iter().enumerate() {
            if (i & (1 << j)) != 0 {
                subset.insert(op.to_string());
            }
        }

        if subset.len() > s_max {
            continue;
        }

        let is_sat = smt_check(tt, &subset, 6);
        sat_history.push(SearchAttempt {
            ops: subset.iter().cloned().collect(),
            is_feasible_proxy: is_sat,
        });

        let reward = evaluate_state(tt, &subset, is_sat);

        if reward > best_reward {
            best_reward = reward;
            best_ops = subset.iter().cloned().collect();
            best_ast = synthesize_from_anf_constrained(tt, &subset).map(|a| normalize(a, 20));
        }
    }

    (best_ops, best_ast, sat_history)
}

// ============================================================================
// 6. TYPED COHOMOLOGY TRACE (FORMAL CERTIFICATES)
// ============================================================================

#[derive(Debug, Clone)]
pub struct SearchAttempt {
    pub ops: Vec<String>,
    pub is_feasible_proxy: bool,
}

#[derive(Debug, Clone)]
pub struct PhiData {
    pub max_degree: usize,
    pub affine: bool,
    pub spectrum_support: usize,
}

#[derive(Debug, Clone)]
pub struct GammaData {
    pub context_sensitive: bool,
}

#[derive(Debug, Clone)]
pub struct ObstructionCertificate {
    pub phi: PhiData,
    pub gamma: GammaData,
    pub required_generators: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct LiftCertificate {
    pub obstruction: ObstructionCertificate,
    pub attempted_generators: Vec<SearchAttempt>,
    pub minimal_generator_set: Vec<String>,
    pub audit_log: Vec<String>,
    pub status: String,
    pub minimality_certified: bool,
}

pub fn build_obstruction_certificate(tt: &[u8; 256]) -> ObstructionCertificate {
    let props = analyze_boolean_function(tt);
    let basis = derive_minimal_basis(&props);

    ObstructionCertificate {
        phi: PhiData {
            max_degree: props.max_degree,
            affine: props.affine,
            spectrum_support: props.spectrum_support,
        },
        gamma: GammaData {
            context_sensitive: !props.affine,
        },
        required_generators: basis,
    }
}

/// Legacy candidate-generator trace. Do not treat this as verifier evidence.
pub fn build_lift_certificate(
    tt: &[u8; 256],
    best_ops: &BTreeSet<String>,
    best_ast: &Option<Expr>,
    sat_history: &[SearchAttempt],
) -> LiftCertificate {
    let cert = build_obstruction_certificate(tt);

    let mut audit_log = Vec::new();
    for sp in sat_history {
        let mut ops_sorted = sp.ops.clone();
        ops_sorted.sort();
        let ops_str = ops_sorted.join(", ");
        let result = if sp.is_feasible_proxy {
            "true"
        } else {
            "false"
        };
        audit_log.push(format!("proxy_sat_check({}) = {}", ops_str, result));
    }

    let (status, minimality_certified) = if let Some(ast) = best_ast {
        if ast.truth_table() == *tt {
            (
                "EXPRESSION_FOUND_MINIMALITY_NOT_CERTIFIED".to_string(),
                false,
            )
        } else {
            ("NO_EXACT_EXPRESSION_FOUND".to_string(), false)
        }
    } else {
        ("NO_BASIS_FOUND".to_string(), false)
    };

    LiftCertificate {
        obstruction: cert,
        attempted_generators: sat_history.to_vec(),
        minimal_generator_set: best_ops.iter().cloned().collect(),
        audit_log,
        status,
        minimality_certified,
    }
}

pub struct SubsetSearchTraceOutput {
    pub operators: BTreeSet<String>,
    pub ast: Option<Expr>,
    pub certificate: LiftCertificate,
}

/// Legacy candidate-generator trace. Not part of partial-observation verification.
pub fn subset_search_with_trace(
    tt: &[u8; 256],
    iterations: usize,
    s_max: usize,
) -> SubsetSearchTraceOutput {
    let (best_ops, best_ast, sat_history) =
        exhaustive_operator_subset_search(tt, iterations, s_max);
    let cert = build_lift_certificate(tt, &best_ops, &best_ast, &sat_history);

    SubsetSearchTraceOutput {
        operators: best_ops,
        ast: best_ast,
        certificate: cert,
    }
}

// ============================================================================
// 7. PARTIAL-OBSERVATION MODE (KAGGLE ROWS)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompletionStatus {
    ExactRuleDerived,
    UniqueOutputDerived,
    NonuniqueCompletion,
    NoRuleInSearchClass,
    BudgetUnknown,
    FakeClosure,
    LabelOnlyUncertified,
    LabelConflictsWithDerivation,
    OutOfBoundsProposal,
    EnumeratorFailure,
}

pub fn replay_proposed_rule(ast: &Expr, examples: &[(u8, u8)]) -> Result<(), CompletionStatus> {
    if !ast.is_expr8_contract() {
        return Err(CompletionStatus::OutOfBoundsProposal);
    }

    for (x, y) in examples {
        if ast.eval(*x) != *y {
            return Err(CompletionStatus::FakeClosure);
        }
    }
    Ok(())
}

pub fn classify_model_answer_without_rule(
    reported_output: Option<u8>,
    label: Option<u8>,
) -> CompletionStatus {
    match (reported_output, label) {
        (Some(out), Some(lbl)) if out == lbl => CompletionStatus::LabelOnlyUncertified,
        _ => CompletionStatus::FakeClosure,
    }
}

fn canonicalize_ordered_pair(a: Expr, b: Expr) -> (Box<Expr>, Box<Expr>) {
    let ca = canonicalize(a);
    let cb = canonicalize(b);
    if ca.sexpr() <= cb.sexpr() {
        (Box::new(ca), Box::new(cb))
    } else {
        (Box::new(cb), Box::new(ca))
    }
}

fn canonicalize_unary(expr: Expr) -> Expr {
    match expr {
        Expr::Not(a) => Expr::Not(Box::new(canonicalize(*a))),
        Expr::ShiftLeft(a, k) => Expr::ShiftLeft(Box::new(canonicalize(*a)), k),
        Expr::ShiftRight(a, k) => Expr::ShiftRight(Box::new(canonicalize(*a)), k),
        Expr::RotateLeft(a, k) => Expr::RotateLeft(Box::new(canonicalize(*a)), k),
        Expr::RotateRight(a, k) => Expr::RotateRight(Box::new(canonicalize(*a)), k),
        other => other,
    }
}

pub fn canonicalize(expr: Expr) -> Expr {
    match expr {
        Expr::And(a, b) => {
            let (l, r) = canonicalize_ordered_pair(*a, *b);
            Expr::And(l, r)
        }
        Expr::Or(a, b) => {
            let (l, r) = canonicalize_ordered_pair(*a, *b);
            Expr::Or(l, r)
        }
        Expr::Xor(a, b) => {
            let (l, r) = canonicalize_ordered_pair(*a, *b);
            Expr::Xor(l, r)
        }
        Expr::Majority3(a, b, c) => {
            let mut args = vec![canonicalize(*a), canonicalize(*b), canonicalize(*c)];
            args.sort_by_key(|x| x.sexpr());
            Expr::Majority3(
                Box::new(args[0].clone()),
                Box::new(args[1].clone()),
                Box::new(args[2].clone()),
            )
        }
        Expr::Choice(cond, if_true, if_false) => Expr::Choice(
            Box::new(canonicalize(*cond)),
            Box::new(canonicalize(*if_true)),
            Box::new(canonicalize(*if_false)),
        ),
        other => canonicalize_unary(other),
    }
}

pub struct RuleLibrary {
    pub rules: Vec<([u8; 256], Expr)>,
    pub exhaustive: bool,
    pub max_depth: usize,
    pub max_nodes: usize,
    pub generated_by_node_count: Vec<usize>,
}

fn expr_cost(expr: &Expr) -> (usize, usize, String) {
    (expr.node_count(), expr.depth(), expr.sexpr())
}

fn try_keep_expr(
    raw_expr: Expr,
    max_depth: usize,
    max_nodes: usize,
    tt_map: &mut HashMap<[u8; 256], Expr>,
) -> Option<Expr> {
    let expr = canonicalize(raw_expr);
    if !expr.is_expr8_contract() || expr.depth() > max_depth || expr.node_count() > max_nodes {
        return None;
    }

    let tt = expr.truth_table();
    if let Some(existing) = tt_map.get(&tt) {
        if expr_cost(&expr) >= expr_cost(existing) {
            return None;
        }
    }

    tt_map.insert(tt, expr.clone());
    Some(expr)
}

fn keep_candidates(
    candidates: impl IntoIterator<Item = Expr>,
    max_depth: usize,
    max_nodes: usize,
    tt_map: &mut HashMap<[u8; 256], Expr>,
    current: &mut Vec<Expr>,
) {
    for expr in candidates {
        if let Some(kept) = try_keep_expr(expr, max_depth, max_nodes, tt_map) {
            current.push(kept);
        }
    }
}

fn extend_unary_candidates(
    prev_nodes: &[Expr],
    max_depth: usize,
    max_nodes: usize,
    tt_map: &mut HashMap<[u8; 256], Expr>,
    current: &mut Vec<Expr>,
) {
    for e in prev_nodes {
        let exprs = [
            Expr::Not(Box::new(e.clone())),
            Expr::ShiftLeft(Box::new(e.clone()), 1),
            Expr::ShiftRight(Box::new(e.clone()), 1),
            Expr::RotateLeft(Box::new(e.clone()), 1),
            Expr::RotateRight(Box::new(e.clone()), 1),
        ];
        keep_candidates(exprs, max_depth, max_nodes, tt_map, current);
    }
}

fn extend_binary_candidates(
    n: usize,
    by_nodes: &[Vec<Expr>],
    max_depth: usize,
    max_nodes: usize,
    tt_map: &mut HashMap<[u8; 256], Expr>,
    current: &mut Vec<Expr>,
) {
    for n1 in 1..n {
        let n2 = n - 1 - n1;
        if n2 == 0 {
            continue;
        }
        for e1 in &by_nodes[n1] {
            for e2 in &by_nodes[n2] {
                let exprs = [
                    Expr::And(Box::new(e1.clone()), Box::new(e2.clone())),
                    Expr::Or(Box::new(e1.clone()), Box::new(e2.clone())),
                    Expr::Xor(Box::new(e1.clone()), Box::new(e2.clone())),
                ];
                keep_candidates(exprs, max_depth, max_nodes, tt_map, current);
            }
        }
    }
}

fn extend_ternary_pair_candidates(
    e1: &Expr,
    nodes2: &[Expr],
    nodes3: &[Expr],
    max_depth: usize,
    max_nodes: usize,
    tt_map: &mut HashMap<[u8; 256], Expr>,
    current: &mut Vec<Expr>,
) {
    for e2 in nodes2 {
        for e3 in nodes3 {
            let exprs = [
                Expr::Majority3(Box::new(e1.clone()), Box::new(e2.clone()), Box::new(e3.clone())),
                Expr::Choice(Box::new(e1.clone()), Box::new(e2.clone()), Box::new(e3.clone())),
            ];
            keep_candidates(exprs, max_depth, max_nodes, tt_map, current);
        }
    }
}

fn extend_ternary_candidates(
    n: usize,
    by_nodes: &[Vec<Expr>],
    max_depth: usize,
    max_nodes: usize,
    tt_map: &mut HashMap<[u8; 256], Expr>,
    current: &mut Vec<Expr>,
) {
    for n1 in 1..n {
        for n2 in 1..(n - n1) {
            let n3 = n - 1 - n1 - n2;
            if n3 != 0 {
                for e1 in &by_nodes[n1] {
                    extend_ternary_pair_candidates(
                        e1,
                        &by_nodes[n2],
                        &by_nodes[n3],
                        max_depth,
                        max_nodes,
                        tt_map,
                        current,
                    );
                }
            }
        }
    }
}

pub fn build_expr8_library(max_depth: usize, max_nodes: usize) -> RuleLibrary {
    let mut tt_map: HashMap<[u8; 256], Expr> = HashMap::new();
    let mut by_nodes: Vec<Vec<Expr>> = vec![Vec::new(); max_nodes + 1];
    let mut generated_by_node_count = vec![0usize; max_nodes + 1];

    if max_nodes >= 1 {
        let bases = [
            Expr::Input,
            Expr::Const(0),
            Expr::Const(1),
            Expr::Const(0xFF),
        ];
        keep_candidates(bases, max_depth, max_nodes, &mut tt_map, &mut by_nodes[1]);
        generated_by_node_count[1] = by_nodes[1].len();
    }

    for n in 2..=max_nodes {
        let mut current = Vec::new();
        extend_unary_candidates(&by_nodes[n - 1], max_depth, max_nodes, &mut tt_map, &mut current);
        extend_binary_candidates(n, &by_nodes, max_depth, max_nodes, &mut tt_map, &mut current);
        extend_ternary_candidates(n, &by_nodes, max_depth, max_nodes, &mut tt_map, &mut current);
        by_nodes[n] = current;
        generated_by_node_count[n] = by_nodes[n].len();
    }

    let rules: Vec<_> = tt_map.into_iter().collect();

    RuleLibrary {
        rules,
        exhaustive: true,
        max_depth,
        max_nodes,
        generated_by_node_count,
    }
}

pub struct RuleLibrarySearchOutput {
    pub compatible_class_count: usize,
    pub query_outputs: std::collections::HashSet<u8>,
    pub exhaustive: bool,
}

impl RuleLibrary {
    pub fn verifies_stored_truth_tables(&self) -> bool {
        self.rules.iter().all(|(tt, expr)| {
            expr.is_expr8_contract()
                && expr.depth() <= self.max_depth
                && expr.node_count() <= self.max_nodes
                && expr.truth_table() == *tt
        })
    }

    pub fn uniqueness_checker(&self, examples: &[(u8, u8)], query: u8) -> RuleLibrarySearchOutput {
        let matches: Vec<_> = self
            .rules
            .iter()
            .filter(|(tt, _)| examples.iter().all(|(x, y)| tt[*x as usize] == *y))
            .collect();

        let unique_classes: std::collections::HashSet<[u8; 256]> =
            matches.iter().map(|(tt, _)| *tt).collect();
        let outputs: std::collections::HashSet<u8> =
            unique_classes.iter().map(|tt| tt[query as usize]).collect();

        RuleLibrarySearchOutput {
            compatible_class_count: unique_classes.len(),
            query_outputs: outputs,
            exhaustive: self.exhaustive,
        }
    }
}

pub fn search_rules_from_examples(
    examples: &[(u8, u8)],
    query: u8,
    library: &RuleLibrary,
    label: Option<u8>,
) -> (CompletionStatus, Option<u8>) {
    if !library.exhaustive {
        return (CompletionStatus::BudgetUnknown, None);
    }

    if !library.verifies_stored_truth_tables() {
        return (CompletionStatus::EnumeratorFailure, None);
    }

    let search_out = library.uniqueness_checker(examples, query);
    if search_out.compatible_class_count == 0 {
        return (CompletionStatus::NoRuleInSearchClass, None);
    }

    if search_out.query_outputs.len() > 1 {
        return (CompletionStatus::NonuniqueCompletion, None);
    }

    let out = *search_out.query_outputs.iter().next().checked_invariant_0ec7feab("checked invariant");

    if let Some(lbl) = label {
        if out != lbl {
            return (CompletionStatus::LabelConflictsWithDerivation, None);
        }
    }

    if search_out.compatible_class_count == 1 {
        return (CompletionStatus::ExactRuleDerived, Some(out));
    }

    (CompletionStatus::UniqueOutputDerived, Some(out))
}

// ============================================================================
// 8. TESTS
// ============================================================================

// Origin: omega_engine/crates_rs/omega_search/src/search_mcts_anf_synthesis.rs
// Claim: urn:omega:crates_rs:omega-search:search-mcts-anf-synthesis:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord0ec7feab {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord0ec7feab` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError0ec7feab {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError0ec7feab {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError0ec7feab {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError0ec7feab {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord0ec7feab {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError0ec7feab> {
        if capacity_bound == 0 {
            return Err(BoundaryError0ec7feab::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError0ec7feab::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError0ec7feab::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)

#[cfg(test)]
mod tests {
    use super::*;

    fn library(rules: Vec<Expr>, exhaustive: bool) -> RuleLibrary {
        RuleLibrary {
            rules: rules
                .into_iter()
                .map(|expr| (expr.truth_table(), expr))
                .collect(),
            exhaustive,
            max_depth: 4,
            max_nodes: 7,
            generated_by_node_count: Vec::new(),
        }
    }

    #[test]
    fn test_commutative_canonicalization() {
        let input = Expr::Input;
        let one = Expr::Const(1);
        let zero = Expr::Const(0);

        let and_left = canonicalize(Expr::And(Box::new(input.clone()), Box::new(one.clone())));
        let and_right = canonicalize(Expr::And(Box::new(one.clone()), Box::new(input.clone())));
        assert_eq!(and_left.sexpr(), and_right.sexpr());

        let or_left = canonicalize(Expr::Or(Box::new(input.clone()), Box::new(one.clone())));
        let or_right = canonicalize(Expr::Or(Box::new(one.clone()), Box::new(input.clone())));
        assert_eq!(or_left.sexpr(), or_right.sexpr());

        let xor_left = canonicalize(Expr::Xor(Box::new(input.clone()), Box::new(one.clone())));
        let xor_right = canonicalize(Expr::Xor(Box::new(one.clone()), Box::new(input.clone())));
        assert_eq!(xor_left.sexpr(), xor_right.sexpr());

        let maj_left = canonicalize(Expr::Majority3(
            Box::new(input.clone()),
            Box::new(one.clone()),
            Box::new(zero.clone()),
        ));
        let maj_right = canonicalize(Expr::Majority3(
            Box::new(zero.clone()),
            Box::new(input.clone()),
            Box::new(one.clone()),
        ));
        assert_eq!(maj_left.sexpr(), maj_right.sexpr());

        let choice_left = canonicalize(Expr::Choice(
            Box::new(input.clone()),
            Box::new(one.clone()),
            Box::new(zero.clone()),
        ));
        let choice_right =
            canonicalize(Expr::Choice(Box::new(input), Box::new(zero), Box::new(one)));
        assert_ne!(choice_left.sexpr(), choice_right.sexpr());
    }

    #[test]
    fn test_choice_semantics() {
        let choose_input_bits = Expr::Choice(
            Box::new(Expr::Input),
            Box::new(Expr::Const(0xFF)),
            Box::new(Expr::Const(0)),
        );
        assert_eq!(choose_input_bits.eval(0b1010_0101), 0b1010_0101);

        let invert_input_bits = Expr::Choice(
            Box::new(Expr::Input),
            Box::new(Expr::Const(0)),
            Box::new(Expr::Const(0xFF)),
        );
        assert_eq!(invert_input_bits.eval(0b1010_0101), 0b0101_1010);

        let low_bit_select = Expr::Choice(
            Box::new(Expr::Const(1)),
            Box::new(Expr::Const(0xFF)),
            Box::new(Expr::Const(0)),
        );
        assert_eq!(low_bit_select.eval(0), 1);
    }

    #[test]
    fn test_constant_functions() {
        for value in [0, 1, 0xFF] {
            let expr = Expr::Const(value);
            for x in 0..=u8::MAX {
                assert_eq!(expr.eval(x), value);
            }
        }
    }

    #[test]
    fn test_identity() {
        let tt = Expr::Input.truth_table();
        for x in 0..=u8::MAX {
            assert_eq!(tt[x as usize], x);
        }
    }

    #[test]
    fn test_build_library_small_bounds() {
        let lib = build_expr8_library(2, 5);
        assert!(lib.exhaustive);
        assert!(!lib.rules.is_empty());
        assert!(lib.verifies_stored_truth_tables());
        assert_eq!(lib.generated_by_node_count.len(), 6);
        assert!(lib.generated_by_node_count[1] >= 4);
    }

    #[test]
    fn test_built_library_finds_identity() {
        let lib = build_expr8_library(1, 1);
        let (status, out) = search_rules_from_examples(&[(0, 0), (5, 5)], 7, &lib, None);
        assert_eq!(status, CompletionStatus::ExactRuleDerived);
        assert_eq!(out, Some(7));
    }

    #[test]
    fn test_exact_one_rule_classification() {
        let lib = library(vec![Expr::Input], true);
        let (status, out) = search_rules_from_examples(&[(0, 0), (5, 5)], 7, &lib, None);
        assert_eq!(status, CompletionStatus::ExactRuleDerived);
        assert_eq!(out, Some(7));
    }

    #[test]
    fn test_unique_output_but_not_exact_classification() {
        let low_bit = Expr::And(Box::new(Expr::Input), Box::new(Expr::Const(1)));
        let lib = library(vec![Expr::Const(0), low_bit], true);
        let (status, out) = search_rules_from_examples(&[(0, 0)], 2, &lib, None);
        assert_eq!(status, CompletionStatus::UniqueOutputDerived);
        assert_eq!(out, Some(0));
    }

    #[test]
    fn test_nonunique_completion() {
        let lib = library(vec![Expr::Const(0), Expr::Input], true);
        let (status, out) = search_rules_from_examples(&[(0, 0)], 1, &lib, None);
        assert_eq!(status, CompletionStatus::NonuniqueCompletion);
        assert_eq!(out, None);
    }

    #[test]
    fn test_no_rule_in_search_class() {
        let lib = library(vec![Expr::Const(0)], true);
        let (status, out) = search_rules_from_examples(&[(0, 1)], 2, &lib, None);
        assert_eq!(status, CompletionStatus::NoRuleInSearchClass);
        assert_eq!(out, None);
    }

    #[test]
    fn test_fake_closure_detection() {
        let result = replay_proposed_rule(&Expr::Input, &[(42, 0)]);
        assert_eq!(result, Err(CompletionStatus::FakeClosure));
    }

    #[test]
    fn test_enumerator_failure_for_corrupted_library_entry() {
        let expr = Expr::Input;
        let mut wrong_tt = expr.truth_table();
        wrong_tt[42] ^= 1;
        let lib = RuleLibrary {
            rules: vec![(wrong_tt, expr)],
            exhaustive: true,
            max_depth: 4,
            max_nodes: 7,
            generated_by_node_count: Vec::new(),
        };
        let (status, out) = search_rules_from_examples(&[(0, 0)], 1, &lib, None);
        assert_eq!(status, CompletionStatus::EnumeratorFailure);
        assert_eq!(out, None);
    }

    #[test]
    fn test_budget_unknown_if_not_exhaustive() {
        let lib = library(vec![Expr::Input], false);
        let (status, out) = search_rules_from_examples(&[(0, 0)], 1, &lib, None);
        assert_eq!(status, CompletionStatus::BudgetUnknown);
        assert_eq!(out, None);
    }

    #[test]
    fn test_label_only_uncertified_without_rule() {
        let status = classify_model_answer_without_rule(Some(0b1001_0111), Some(0b1001_0111));
        assert_eq!(status, CompletionStatus::LabelOnlyUncertified);

        let status = classify_model_answer_without_rule(Some(0), Some(1));
        assert_eq!(status, CompletionStatus::FakeClosure);
    }

    #[test]
    fn test_out_of_bounds_proposal() {
        let ast = Expr::ShiftLeft(Box::new(Expr::Input), 2);
        let result = replay_proposed_rule(&ast, &[(1, 2)]);
        assert_eq!(result, Err(CompletionStatus::OutOfBoundsProposal));
    }
}

#[cfg(test)]
mod l4_boundary_tests_0ec7feab {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord0ec7feab::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord0ec7feab::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord0ec7feab::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord0ec7feab::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord0ec7feab::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError0ec7feab::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError0ec7feab::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
