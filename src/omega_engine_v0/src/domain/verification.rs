//! Exact host verification contracts and pure-Rust checkers.
//!
//! Ported from `experiments/nvidia/omega_engine/verifiers.py` (R01-R04, §§01-02)
//! plus a direct bridge to `crate::signed` GF(2) stacked cycle repair.
//! Exact integer/rational arithmetic only (zero floats). AuthorityEffect is None.
//!
//! Verification is not discovery (R13): a checker result establishes only
//! what that checker evaluated, in its stated semantics. It establishes no
//! novelty, completeness, or theorem outside the supported language, and
//! research status is never promoted by a checker result. Bounded i128
//! arithmetic (R11): overflow is computation unsupported, never a
//! refutation or counterexample. Polynomial semantics (R12) are total on
//! Q^n; rational functions such as `x/x` are unsupported, never silently
//! normalized across a definedness boundary.
//!
//! Rational ownership fence: the canonical exact rational in the estate is
//! `Rational = BigRational` in `src/omega_engine/number_theory/rational.rs`
//! (the `code/rust/math/number_theory/rational.rs` copy is longer and not yet
//! reconciled). That owner carries external dependencies
//! (num-bigint/num-rational), so it cannot enter this zero-dependency crate
//! without breaking the `measure` external-dependencies invariant. `Rat`
//! below is therefore interim bounded glue, not a second canonical rational:
//! same normalization semantics (denominator > 0, gcd = 1, zero floats),
//! but i128-bounded with typed overflow refusal where `BigRational` is
//! unbounded. Final home is `src/math`; when `_v0` graduates or the measure
//! invariant is deliberately revisited, `Rat` is replaced by that owner.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::domain::gate::HarnessVerdict;
use crate::domain::status::{ExecutionOrigin, Outcome, RejectionClass, ReplayLevel, StatusFields};
use crate::{audit_stacked_certificate, RepairCertificate, SignedGraph};

pub const POLY_SEMANTICS_DESC: &str =
    "domain=Q^n;grammar=+,-,*,div_by_nonzero_const,nat_pow_le_32;definedness=total;rational_functions=unsupported";

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Exact normalized rational number `num / den` (`den > 0`, `gcd(|num|, den) = 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rat {
    num: i128,
    den: i128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprError {
    Parse(String),
    FloatRefused,
    CallRefused,
    UnboundName(String),
    DivZero,
    NonConstDivisor,
    BadExponent(String),
    Overflow,
}

impl fmt::Display for ExprError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Rat {
    pub fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn try_new(num: i128, den: i128) -> Result<Self, ExprError> {
        if den == 0 {
            return Err(ExprError::DivZero);
        }
        if num == 0 {
            return Ok(Self { num: 0, den: 1 });
        }
        let neg = (num < 0) ^ (den < 0);
        let a = num.unsigned_abs();
        let b = den.unsigned_abs();
        let g = gcd_u128(a, b);
        // R19: one representability contract. Magnitude 2^127 is admitted
        // exactly when the sign is negative (i128::MIN), matching from_int;
        // a positive numerator or any denominator of that magnitude is a
        // typed overflow refusal.
        let mag = a / g;
        let signed_num = if neg {
            if mag == (1u128 << 127) {
                i128::MIN
            } else {
                i128::try_from(mag)
                    .map_err(|_| ExprError::Overflow)?
                    .checked_neg()
                    .ok_or(ExprError::Overflow)?
            }
        } else {
            i128::try_from(mag).map_err(|_| ExprError::Overflow)?
        };
        let rd = i128::try_from(b / g).map_err(|_| ExprError::Overflow)?;
        Ok(Self {
            num: signed_num,
            den: rd,
        })
    }

    pub fn parse_literal(raw: &str) -> Result<Self, ExprError> {
        let s = raw.trim();
        if s.is_empty() || s.contains('.') {
            return Err(if s.contains('.') {
                ExprError::FloatRefused
            } else {
                ExprError::Parse("empty rational literal".into())
            });
        }
        if let Some((n_str, d_str)) = s.split_once('/') {
            let n: i128 = n_str
                .trim()
                .parse()
                .map_err(|_| ExprError::Parse(format!("bad numerator {s:?}")))?;
            let d: i128 = d_str
                .trim()
                .parse()
                .map_err(|_| ExprError::Parse(format!("bad denominator {s:?}")))?;
            if d <= 0 {
                return Err(if d == 0 {
                    ExprError::DivZero
                } else {
                    ExprError::Parse(format!("denominator must be positive: {s:?}"))
                });
            }
            Self::try_new(n, d)
        } else {
            let n: i128 = s
                .parse()
                .map_err(|_| ExprError::Parse(format!("bad integer literal {s:?}")))?;
            Ok(Self::from_int(n))
        }
    }

    pub fn num(self) -> i128 {
        self.num
    }

    pub fn den(self) -> i128 {
        self.den
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn checked_neg(self) -> Result<Self, ExprError> {
        Ok(Self {
            num: self.num.checked_neg().ok_or(ExprError::Overflow)?,
            den: self.den,
        })
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, ExprError> {
        let g = gcd_u128(self.den.unsigned_abs(), rhs.den.unsigned_abs());
        let g_i = i128::try_from(g).map_err(|_| ExprError::Overflow)?;
        let lhs_scale = rhs.den / g_i;
        let rhs_scale = self.den / g_i;
        let a = self.num.checked_mul(lhs_scale).ok_or(ExprError::Overflow)?;
        let b = rhs.num.checked_mul(rhs_scale).ok_or(ExprError::Overflow)?;
        let num = a.checked_add(b).ok_or(ExprError::Overflow)?;
        let den = rhs_scale.checked_mul(rhs.den).ok_or(ExprError::Overflow)?;
        Self::try_new(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, ExprError> {
        self.checked_add(rhs.checked_neg()?)
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, ExprError> {
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den.unsigned_abs());
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den.unsigned_abs());
        let g1_i = i128::try_from(g1).map_err(|_| ExprError::Overflow)?;
        let g2_i = i128::try_from(g2).map_err(|_| ExprError::Overflow)?;
        let num = (self.num / g1_i)
            .checked_mul(rhs.num / g2_i)
            .ok_or(ExprError::Overflow)?;
        let den = (self.den / g2_i)
            .checked_mul(rhs.den / g1_i)
            .ok_or(ExprError::Overflow)?;
        Self::try_new(num, den)
    }

    pub fn checked_div(self, rhs: Self) -> Result<Self, ExprError> {
        if rhs.num == 0 {
            return Err(ExprError::DivZero);
        }
        // Cross-cancel before multiplying so representable results such as
        // MIN/MIN = 1 are not refused by an unrepresentable reciprocal.
        fn div_by_gcd(n: i128, g: u128) -> i128 {
            let mag = n.unsigned_abs() / g;
            if n < 0 {
                if mag == (1u128 << 127) {
                    i128::MIN
                } else {
                    -(mag as i128)
                }
            } else {
                mag as i128
            }
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.num.unsigned_abs());
        let g2 = gcd_u128(rhs.den.unsigned_abs(), self.den.unsigned_abs());
        let num = div_by_gcd(self.num, g1)
            .checked_mul(div_by_gcd(rhs.den, g2))
            .ok_or(ExprError::Overflow)?;
        let den = div_by_gcd(self.den, g2)
            .checked_mul(div_by_gcd(rhs.num, g1))
            .ok_or(ExprError::Overflow)?;
        Self::try_new(num, den)
    }

    pub fn checked_pow(self, exp: i32) -> Result<Self, ExprError> {
        if !(-64..=64).contains(&exp) {
            return Err(ExprError::BadExponent("exponent |e| > 64".into()));
        }
        if exp == 0 {
            return Ok(Self::from_int(1));
        }
        let (base, steps) = if exp < 0 {
            if self.num == 0 {
                return Err(ExprError::DivZero);
            }
            (Self::try_new(self.den, self.num)?, exp.unsigned_abs())
        } else {
            (self, exp as u32) // exp in 1..=64 here
        };
        let mut acc = Self::from_int(1);
        for _ in 0..steps {
            acc = acc.checked_mul(base)?;
        }
        Ok(acc)
    }
}

/// Exact comparison of positive fractions `a/b` vs `c/d` by continued
/// fractions (Euclidean algorithm on u128 magnitudes). No cross
/// multiplication, so no overflow at any i128 scale; no floats.
fn cmp_positive_fractions(mut a: u128, mut b: u128, mut c: u128, mut d: u128) -> Ordering {
    let mut flipped = false;
    loop {
        let (q1, r1) = (a / b, a % b);
        let (q2, r2) = (c / d, c % d);
        let ord = if q1 != q2 {
            q1.cmp(&q2)
        } else if r1 == 0 && r2 == 0 {
            Ordering::Equal
        } else if r1 == 0 {
            Ordering::Less
        } else if r2 == 0 {
            Ordering::Greater
        } else {
            // Equal integer parts: compare reciprocals of the remainders,
            // which inverts the ordering.
            a = b;
            b = r1;
            c = d;
            d = r2;
            flipped = !flipped;
            continue;
        };
        return if flipped { ord.reverse() } else { ord };
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        // Denominators are positive by invariant; compare signs, then
        // magnitudes exactly (continued fractions, overflow-free).
        match self.num.cmp(&0).cmp(&other.num.cmp(&0)) {
            Ordering::Equal => {}
            ord => return ord,
        }
        if self.num == 0 {
            return Ordering::Equal;
        }
        let ord = cmp_positive_fractions(
            self.num.unsigned_abs(),
            self.den.unsigned_abs(),
            other.num.unsigned_abs(),
            other.den.unsigned_abs(),
        );
        if self.num < 0 {
            ord.reverse()
        } else {
            ord
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

// --- Exact expression AST & recursive-descent parser (Python precedence) ---

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Int(i128),
    Ident(String),
    Plus,
    Minus,
    Star,
    Slash,
    Pow,
    LParen,
    RParen,
}

fn tokenize(input: &str) -> Result<Vec<Token>, ExprError> {
    let bytes = input.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut tokens = Vec::new();
    while i < n {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
        } else if b.is_ascii_digit() {
            let start = i;
            while i < n && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i < n && bytes[i] == b'.' {
                return Err(ExprError::FloatRefused);
            }
            let val: i128 = input[start..i].parse().map_err(|_| ExprError::Overflow)?;
            tokens.push(Token::Int(val));
        } else if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push(Token::Ident(input[start..i].to_string()));
        } else if b == b'*' && i + 1 < n && bytes[i + 1] == b'*' {
            tokens.push(Token::Pow);
            i += 2;
        } else {
            let tok = match b {
                b'+' => Token::Plus,
                b'-' => Token::Minus,
                b'*' => Token::Star,
                b'/' => Token::Slash,
                b'(' => Token::LParen,
                b')' => Token::RParen,
                b'.' => return Err(ExprError::FloatRefused),
                _ => return Err(ExprError::Parse(format!("unexpected byte '{}'", b as char))),
            };
            tokens.push(tok);
            i += 1;
        }
    }
    Ok(tokens)
}

#[derive(Clone, Debug)]
enum Expr {
    Int(i128),
    Var(String),
    UnaryPlus(Box<Expr>),
    UnaryNeg(Box<Expr>),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    Pow(Box<Expr>, Box<Expr>),
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn next(&mut self) -> Option<Token> {
        if self.pos < self.tokens.len() {
            let tok = self.tokens[self.pos].clone();
            self.pos += 1;
            Some(tok)
        } else {
            None
        }
    }

    fn parse_all(mut self) -> Result<Expr, ExprError> {
        let expr = self.parse_add_sub()?;
        if self.pos != self.tokens.len() {
            return Err(ExprError::Parse("trailing tokens".into()));
        }
        Ok(expr)
    }

    fn parse_add_sub(&mut self) -> Result<Expr, ExprError> {
        let mut left = self.parse_mul_div()?;
        while matches!(self.peek(), Some(Token::Plus | Token::Minus)) {
            let op = self.next().expect("checked");
            let right = self.parse_mul_div()?;
            left = match op {
                Token::Plus => Expr::Add(Box::new(left), Box::new(right)),
                Token::Minus => Expr::Sub(Box::new(left), Box::new(right)),
                _ => unreachable!(),
            };
        }
        Ok(left)
    }

    fn parse_mul_div(&mut self) -> Result<Expr, ExprError> {
        let mut left = self.parse_unary()?;
        while matches!(self.peek(), Some(Token::Star | Token::Slash)) {
            let op = self.next().expect("checked");
            let right = self.parse_unary()?;
            left = match op {
                Token::Star => Expr::Mul(Box::new(left), Box::new(right)),
                Token::Slash => Expr::Div(Box::new(left), Box::new(right)),
                _ => unreachable!(),
            };
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr, ExprError> {
        match self.peek() {
            Some(Token::Plus) => {
                self.next();
                Ok(Expr::UnaryPlus(Box::new(self.parse_unary()?)))
            }
            Some(Token::Minus) => {
                self.next();
                Ok(Expr::UnaryNeg(Box::new(self.parse_unary()?)))
            }
            _ => self.parse_power(),
        }
    }

    fn parse_power(&mut self) -> Result<Expr, ExprError> {
        let base = self.parse_primary()?;
        if matches!(self.peek(), Some(Token::Pow)) {
            self.next();
            let exp = self.parse_unary()?;
            Ok(Expr::Pow(Box::new(base), Box::new(exp)))
        } else {
            Ok(base)
        }
    }

    fn parse_primary(&mut self) -> Result<Expr, ExprError> {
        match self.next() {
            Some(Token::Int(v)) => Ok(Expr::Int(v)),
            Some(Token::Ident(name)) => {
                if matches!(self.peek(), Some(Token::LParen)) {
                    return Err(ExprError::CallRefused);
                }
                Ok(Expr::Var(name))
            }
            Some(Token::LParen) => {
                let inner = self.parse_add_sub()?;
                if !matches!(self.next(), Some(Token::RParen)) {
                    return Err(ExprError::Parse("missing closing ')'".into()));
                }
                Ok(inner)
            }
            other => Err(ExprError::Parse(format!("unexpected token {other:?}"))),
        }
    }
}

fn parse_expr(input: &str) -> Result<Expr, ExprError> {
    let tokens = tokenize(input)?;
    if tokens.is_empty() {
        return Err(ExprError::Parse("empty expression".into()));
    }
    Parser { tokens, pos: 0 }.parse_all()
}

fn collect_vars(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Int(_) => {}
        Expr::Var(name) => {
            out.insert(name.clone());
        }
        Expr::UnaryPlus(e) | Expr::UnaryNeg(e) => collect_vars(e, out),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) => {
            collect_vars(a, out);
            collect_vars(b, out);
        }
    }
}

fn eval_expr(expr: &Expr, bindings: &BTreeMap<String, Rat>) -> Result<Rat, ExprError> {
    match expr {
        Expr::Int(v) => Ok(Rat::from_int(*v)),
        Expr::Var(name) => bindings
            .get(name)
            .copied()
            .ok_or_else(|| ExprError::UnboundName(name.clone())),
        Expr::UnaryPlus(e) => eval_expr(e, bindings),
        Expr::UnaryNeg(e) => eval_expr(e, bindings)?.checked_neg(),
        Expr::Add(a, b) => eval_expr(a, bindings)?.checked_add(eval_expr(b, bindings)?),
        Expr::Sub(a, b) => eval_expr(a, bindings)?.checked_sub(eval_expr(b, bindings)?),
        Expr::Mul(a, b) => eval_expr(a, bindings)?.checked_mul(eval_expr(b, bindings)?),
        Expr::Div(a, b) => eval_expr(a, bindings)?.checked_div(eval_expr(b, bindings)?),
        Expr::Pow(a, b) => {
            let base = eval_expr(a, bindings)?;
            let exp = eval_expr(b, bindings)?;
            if exp.den() != 1 {
                return Err(ExprError::BadExponent("non-integer exponent".into()));
            }
            let e = i32::try_from(exp.num())
                .map_err(|_| ExprError::BadExponent("exponent out of range".into()))?;
            base.checked_pow(e)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CmpOp {
    Eq,
    Ne,
    Le,
    Ge,
    Lt,
    Gt,
}

fn split_comparison(stmt: &str) -> Result<(&str, CmpOp, &str), ExprError> {
    let bytes = stmt.as_bytes();
    let n = bytes.len();
    let mut found: Option<(usize, usize, CmpOp)> = None;
    let mut i = 0usize;
    while i < n {
        let matched = if i + 1 < n {
            match &bytes[i..i + 2] {
                b"==" => Some((2, CmpOp::Eq)),
                b"!=" => Some((2, CmpOp::Ne)),
                b"<=" => Some((2, CmpOp::Le)),
                b">=" => Some((2, CmpOp::Ge)),
                _ => None,
            }
        } else {
            None
        }
        .or_else(|| match bytes[i] {
            b'<' => Some((1, CmpOp::Lt)),
            b'>' => Some((1, CmpOp::Gt)),
            _ => None,
        });

        if let Some((len, op)) = matched {
            if found.is_some() {
                return Err(ExprError::Parse("chained comparisons refused".into()));
            }
            found = Some((i, len, op));
            i += len;
        } else {
            i += 1;
        }
    }
    let Some((pos, len, op)) = found else {
        return Err(ExprError::Parse("no comparison operator".into()));
    };
    Ok((stmt[..pos].trim(), op, stmt[pos + len..].trim()))
}

/// Evaluate `'expr OP expr [with x=1/2, y=3]'` over exact rationals.
pub fn check_rational_claim_str(claim: &str) -> Result<bool, ExprError> {
    let (expr_part, bindings) = if let Some((left, bind_part)) = claim.rsplit_once(" with ") {
        let mut map = BTreeMap::new();
        for part in bind_part.split(',') {
            let Some((k, v)) = part.split_once('=') else {
                return Err(ExprError::Parse(format!("bad binding {part:?}")));
            };
            let name = k.trim();
            if name.is_empty() {
                return Err(ExprError::Parse("empty binding name".into()));
            }
            map.insert(name.to_string(), Rat::parse_literal(v)?);
        }
        (left.trim(), map)
    } else {
        (claim.trim(), BTreeMap::new())
    };
    let (lhs_s, op, rhs_s) = split_comparison(expr_part)?;
    let lhs = eval_expr(&parse_expr(lhs_s)?, &bindings)?;
    let rhs = eval_expr(&parse_expr(rhs_s)?, &bindings)?;
    Ok(match op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::Ne => lhs != rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Ge => lhs >= rhs,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Gt => lhs > rhs,
    })
}

pub fn free_vars_of_comparison(stmt: &str) -> Result<BTreeSet<String>, ExprError> {
    let (lhs_s, _, rhs_s) = split_comparison(stmt)?;
    let mut vars = BTreeSet::new();
    collect_vars(&parse_expr(lhs_s)?, &mut vars);
    collect_vars(&parse_expr(rhs_s)?, &mut vars);
    Ok(vars)
}

// --- Exact multivariate polynomial normal form over Q^n ---

type Monomial = Vec<(String, u32)>;
type Poly = BTreeMap<Monomial, Rat>;

fn poly_norm(map: Poly) -> Poly {
    map.into_iter().filter(|(_, c)| !c.is_zero()).collect()
}

fn poly_add(a: &Poly, b: &Poly, sign: i128) -> Result<Poly, ExprError> {
    let mut out = a.clone();
    let scale = Rat::from_int(sign);
    for (k, &v) in b {
        let term = v.checked_mul(scale)?;
        let next = match out.get(k) {
            Some(&prev) => prev.checked_add(term)?,
            None => term,
        };
        out.insert(k.clone(), next);
    }
    Ok(poly_norm(out))
}

fn poly_mul(a: &Poly, b: &Poly) -> Result<Poly, ExprError> {
    let mut out: Poly = BTreeMap::new();
    for (ka, &va) in a {
        for (kb, &vb) in b {
            let mut merged: BTreeMap<String, u32> = BTreeMap::new();
            for (var, exp) in ka {
                *merged.entry(var.clone()).or_insert(0) += exp;
            }
            for (var, exp) in kb {
                *merged.entry(var.clone()).or_insert(0) += exp;
            }
            let key: Monomial = merged.into_iter().collect();
            let prod = va.checked_mul(vb)?;
            let next = match out.get(&key) {
                Some(&prev) => prev.checked_add(prod)?,
                None => prod,
            };
            out.insert(key, next);
        }
    }
    Ok(poly_norm(out))
}

fn eval_poly(expr: &Expr) -> Result<Poly, ExprError> {
    match expr {
        Expr::Int(v) => {
            let mut m = BTreeMap::new();
            if *v != 0 {
                m.insert(Vec::new(), Rat::from_int(*v));
            }
            Ok(m)
        }
        Expr::Var(name) => {
            let mut m = BTreeMap::new();
            m.insert(vec![(name.clone(), 1)], Rat::from_int(1));
            Ok(m)
        }
        Expr::UnaryPlus(e) => eval_poly(e),
        Expr::UnaryNeg(e) => poly_add(&BTreeMap::new(), &eval_poly(e)?, -1),
        Expr::Add(a, b) => poly_add(&eval_poly(a)?, &eval_poly(b)?, 1),
        Expr::Sub(a, b) => poly_add(&eval_poly(a)?, &eval_poly(b)?, -1),
        Expr::Mul(a, b) => poly_mul(&eval_poly(a)?, &eval_poly(b)?),
        Expr::Div(a, b) => {
            let den = eval_poly(b)?;
            if den.is_empty() {
                // Constant zero divisor (e.g. x/(2-2)): division by zero,
                // established before any simplification of the numerator.
                return Err(ExprError::DivZero);
            }
            let is_const = den.len() == 1 && den.contains_key(&Vec::new());
            if !is_const {
                return Err(ExprError::NonConstDivisor);
            }
            let c = den[&Vec::new()];
            if c.is_zero() {
                return Err(ExprError::DivZero);
            }
            let num = eval_poly(a)?;
            let mut out = BTreeMap::new();
            for (k, v) in num {
                out.insert(k, v.checked_div(c)?);
            }
            Ok(poly_norm(out))
        }
        Expr::Pow(a, b) => {
            let exp_poly = eval_poly(b)?;
            if exp_poly.keys().any(|k| !k.is_empty()) {
                return Err(ExprError::BadExponent("exponent must be constant".into()));
            }
            let exp_rat = exp_poly
                .get(&Vec::new())
                .copied()
                .unwrap_or_else(|| Rat::from_int(0));
            if exp_rat.den() != 1 || exp_rat.num() < 0 || exp_rat.num() > 32 {
                return Err(ExprError::BadExponent(
                    "polynomial exponent must be 0..=32".into(),
                ));
            }
            let base = eval_poly(a)?;
            let mut out = BTreeMap::new();
            out.insert(Vec::new(), Rat::from_int(1));
            for _ in 0..(exp_rat.num() as u32) {
                out = poly_mul(&out, &base)?;
            }
            Ok(out)
        }
    }
}

pub fn norm_stmt(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

// --- Bound VerificationRequest / VerificationResult ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimScope {
    Instance,
    Universal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Claim {
    RationalIdentity {
        statement: String,
    },
    RationalClaim {
        statement: String,
        scope: ClaimScope,
    },
    Algebraic {
        a: Rat,
        b: Rat,
        d: i64,
        coeffs: Vec<i64>,
    },
    SignedGraphRepair {
        vertices: usize,
        edges: Vec<(usize, usize, u8)>,
        protected: Vec<usize>,
    },
    Synthetic {
        label: String,
    },
}

impl Claim {
    pub fn canonicalize(&self) -> Self {
        match self {
            Claim::RationalIdentity { statement } => Claim::RationalIdentity {
                statement: norm_stmt(statement),
            },
            Claim::RationalClaim { statement, scope } => Claim::RationalClaim {
                statement: norm_stmt(statement),
                scope: *scope,
            },
            other => other.clone(),
        }
    }

    /// Explicit versioned digest of the exact structured claim (R21):
    /// length-prefixed fields, discriminant tags, no `Debug` formatting.
    /// Hash equality is an index over this encoding, not mathematical
    /// identity. Two claims sharing an id but differing in payload,
    /// scope, or assumptions-as-statement have different digests.
    pub fn digest(&self) -> String {
        fn field(buf: &mut Vec<u8>, bytes: &[u8]) {
            buf.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
            buf.extend_from_slice(bytes);
        }
        fn rat(buf: &mut Vec<u8>, r: Rat) {
            buf.extend_from_slice(&r.num().to_be_bytes());
            buf.extend_from_slice(&r.den().to_be_bytes());
        }
        let claim = self.canonicalize();
        let mut buf = Vec::new();
        field(&mut buf, b"claim-v1");
        match &claim {
            Claim::RationalIdentity { statement } => {
                buf.push(0);
                field(&mut buf, statement.as_bytes());
            }
            Claim::RationalClaim { statement, scope } => {
                buf.push(1);
                field(&mut buf, statement.as_bytes());
                buf.push(match scope {
                    ClaimScope::Instance => 0,
                    ClaimScope::Universal => 1,
                });
            }
            Claim::Algebraic { a, b, d, coeffs } => {
                buf.push(2);
                rat(&mut buf, *a);
                rat(&mut buf, *b);
                buf.extend_from_slice(&d.to_be_bytes());
                buf.extend_from_slice(&(coeffs.len() as u64).to_be_bytes());
                for c in coeffs {
                    buf.extend_from_slice(&c.to_be_bytes());
                }
            }
            Claim::SignedGraphRepair {
                vertices,
                edges,
                protected,
            } => {
                buf.push(3);
                buf.extend_from_slice(&(*vertices as u64).to_be_bytes());
                buf.extend_from_slice(&(edges.len() as u64).to_be_bytes());
                for (u, v, w) in edges {
                    buf.extend_from_slice(&(*u as u64).to_be_bytes());
                    buf.extend_from_slice(&(*v as u64).to_be_bytes());
                    buf.push(*w);
                }
                buf.extend_from_slice(&(protected.len() as u64).to_be_bytes());
                for v in protected {
                    buf.extend_from_slice(&(*v as u64).to_be_bytes());
                }
            }
            Claim::Synthetic { label } => {
                buf.push(4);
                field(&mut buf, label.as_bytes());
            }
        }
        crate::sha256_hex(&buf)
    }

    pub fn statement_text(&self) -> Option<&str> {
        match self {
            Claim::RationalIdentity { statement } | Claim::RationalClaim { statement, .. } => {
                Some(statement.as_str())
            }
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Witness {
    RationalIdentity {
        statement: String,
    },
    RationalClaim {
        statement: Option<String>,
        bindings: BTreeMap<String, Rat>,
    },
    Algebraic {
        a: Rat,
        b: Rat,
    },
    SignedGraphRepair(RepairCertificate),
    Synthetic {
        asserted_verdict: HarnessVerdict,
    },
}

impl Witness {
    pub fn canonicalize(&self) -> Self {
        match self {
            Witness::RationalIdentity { statement } => Witness::RationalIdentity {
                statement: norm_stmt(statement),
            },
            Witness::RationalClaim {
                statement,
                bindings,
            } => Witness::RationalClaim {
                statement: statement.as_deref().map(norm_stmt),
                bindings: bindings.clone(),
            },
            other => other.clone(),
        }
    }

    /// Canonical length-prefixed byte encoding with explicit variant and `Option` tags
    /// (distinguishes `None` from `Some("")`; avoids `Debug` formatting).
    pub fn encode_canonical(&self, buf: &mut Vec<u8>) {
        fn field(buf: &mut Vec<u8>, bytes: &[u8]) {
            buf.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
            buf.extend_from_slice(bytes);
        }
        fn rat(buf: &mut Vec<u8>, r: Rat) {
            buf.extend_from_slice(&r.num().to_be_bytes());
            buf.extend_from_slice(&r.den().to_be_bytes());
        }
        field(buf, b"witness-v1");
        match self.canonicalize() {
            Witness::RationalIdentity { statement } => {
                buf.push(0);
                field(buf, statement.as_bytes());
            }
            Witness::RationalClaim {
                statement,
                bindings,
            } => {
                buf.push(1);
                match statement {
                    None => buf.push(0),
                    Some(s) => {
                        buf.push(1);
                        field(buf, s.as_bytes());
                    }
                }
                buf.extend_from_slice(&(bindings.len() as u64).to_be_bytes());
                for (k, v) in &bindings {
                    field(buf, k.as_bytes());
                    rat(buf, *v);
                }
            }
            Witness::Algebraic { a, b } => {
                buf.push(2);
                rat(buf, a);
                rat(buf, b);
            }
            Witness::SignedGraphRepair(cert) => {
                buf.push(3);
                field(buf, &cert.solution);
                field(buf, &cert.target);
                field(buf, &cert.evaluated);
                field(buf, &cert.protected_image);
                buf.push(u8::from(cert.target_met));
                buf.push(u8::from(cert.protected_clear));
            }
            Witness::Synthetic { asserted_verdict } => {
                buf.push(4);
                buf.push(match asserted_verdict {
                    HarnessVerdict::Pass => 0,
                    HarnessVerdict::Fail => 1,
                    HarnessVerdict::Inconclusive => 2,
                    HarnessVerdict::None => 3,
                });
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerificationRequest {
    pub claim_id: String,
    pub claim: Claim,
    pub witness: Option<Witness>,
    pub checker_name: String,
    pub checker_version: String,
    pub checker_config_hash: String,
}

impl VerificationRequest {
    pub fn new(
        claim_id: impl Into<String>,
        claim: Claim,
        witness: Option<Witness>,
        checker_name: impl Into<String>,
        checker_version: impl Into<String>,
        checker_config_hash: impl Into<String>,
    ) -> Self {
        Self {
            claim_id: claim_id.into(),
            claim: claim.canonicalize(),
            witness: witness.map(|w| w.canonicalize()),
            checker_name: checker_name.into(),
            checker_version: checker_version.into(),
            checker_config_hash: checker_config_hash.into(),
        }
    }

    /// Versioned, length-prefixed canonical request identity (`verification-request-v1`).
    /// Does not rely on Rust `Debug` formatting and distinguishes `None` from `Some("")`.
    pub fn request_id(&self) -> String {
        fn field(buf: &mut Vec<u8>, bytes: &[u8]) {
            buf.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
            buf.extend_from_slice(bytes);
        }
        let mut buf = Vec::new();
        field(&mut buf, b"verification-request-v1");
        field(&mut buf, self.claim_id.as_bytes());
        field(&mut buf, self.claim.digest().as_bytes());
        match &self.witness {
            None => buf.push(0),
            Some(w) => {
                buf.push(1);
                w.encode_canonical(&mut buf);
            }
        }
        field(&mut buf, self.checker_name.as_bytes());
        field(&mut buf, self.checker_version.as_bytes());
        field(&mut buf, self.checker_config_hash.as_bytes());
        crate::sha256_hex(&buf)
    }
}

/// Trust provenance assigned solely by `build_result` inside this module (S2-02).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResultProvenance {
    HostChecked,
    SyntheticReported,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerificationResult {
    pub request_id: String,
    pub claim_id: String,
    pub claim: Claim,
    pub witness: Option<Witness>,
    pub checker_name: String,
    pub checker_version: String,
    pub checker_config_hash: String,
    pub verdict: HarnessVerdict,
    pub evidence_class: &'static str,
    pub rejection_class: Option<RejectionClass>,
    pub detail: String,
    pub synthetic: bool,
    pub status: StatusFields,
    /// Private provenance marker prevents external struct-literal forgery of results.
    provenance: ResultProvenance,
}

impl VerificationResult {
    /// True iff this result was produced for the exact request (no claim/witness/checker substitution).
    pub fn binds(&self, req: &VerificationRequest) -> bool {
        self.request_id == req.request_id()
            && self.claim_id == req.claim_id
            && self.claim == req.claim
            && self.witness == req.witness
            && self.checker_name == req.checker_name
            && self.checker_version == req.checker_version
            && self.checker_config_hash == req.checker_config_hash
    }

    pub fn provenance(&self) -> ResultProvenance {
        self.provenance
    }
}

/// RN-014: the exposure record for a [`VerificationResult`].
///
/// Every result that leaves this module for a consumer is exposed
/// with five sections, always present: verified content,
/// dependencies, unresolved obligations, provenance, and localized
/// failures. The dependencies and unresolved obligations are
/// explicit arguments — the caller must supply them (an empty list
/// is a statement, rendered as `(none recorded)`, never an omitted
/// section). Provenance is derived from the result's private
/// provenance marker and checker identity, not from caller text.
/// A localized failure recorded on the result itself (rejection
/// class + detail) is always carried into the exposure, ahead of
/// any caller-supplied failures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResultExposure {
    pub claim_id: String,
    pub verified_content: String,
    pub dependencies: Vec<String>,
    pub unresolved_obligations: Vec<String>,
    pub provenance: String,
    pub localized_failures: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExposureRefusal {
    EmptyClaimId,
}

impl fmt::Display for ExposureRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EXPOSURE_REFUSAL: {self:?}")
    }
}

impl ResultExposure {
    pub fn from_result(
        result: &VerificationResult,
        dependencies: Vec<String>,
        unresolved_obligations: Vec<String>,
        mut localized_failures: Vec<(String, String)>,
    ) -> Result<Self, ExposureRefusal> {
        if result.claim_id.trim().is_empty() {
            return Err(ExposureRefusal::EmptyClaimId);
        }
        let provenance = match result.provenance() {
            ResultProvenance::HostChecked => format!(
                "host_checked by {} {} (config {})",
                result.checker_name, result.checker_version, result.checker_config_hash
            ),
            ResultProvenance::SyntheticReported => format!(
                "synthetic_reported by {} {} (config {}); establishes no mathematical status",
                result.checker_name, result.checker_version, result.checker_config_hash
            ),
        };
        // A non-Pass result's own detail is a localized failure of
        // that result, whether or not it carries a rejection class
        // (a refuted identity, for example, has a detail and no
        // rejection class). It is always carried into the exposure.
        if result.verdict != HarnessVerdict::Pass || result.rejection_class.is_some() {
            let failure = match result.rejection_class {
                Some(rc) => format!("{rc:?}: {}", result.detail),
                None => result.detail.clone(),
            };
            localized_failures.insert(0, (result.claim_id.clone(), failure));
        }
        let verified_content = format!(
            "claim {}: verdict {:?}; reported outcome {:?}; mathematical status {:?}; evidence class {}",
            result.claim_id,
            result.verdict,
            result.status.reported_outcome(),
            result.status.mathematical_status(),
            result.evidence_class
        );
        Ok(Self {
            claim_id: result.claim_id.clone(),
            verified_content,
            dependencies,
            unresolved_obligations,
            provenance,
            localized_failures,
        })
    }

    /// Render the five sections. Every heading is present even when
    /// its list is empty, so an absent obligation or failure is a
    /// recorded `(none recorded)`, not a concealed omission.
    pub fn render(&self) -> String {
        fn list(items: &[String]) -> String {
            if items.is_empty() {
                "(none recorded)".to_string()
            } else {
                items.join("; ")
            }
        }
        let failures: Vec<String> = self
            .localized_failures
            .iter()
            .map(|(loc, failure)| format!("{loc}: {failure}"))
            .collect();
        format!(
            "verified_content: {}\ndependencies: {}\nunresolved_obligations: {}\nprovenance: {}\nlocalized_failures: {}\n",
            self.verified_content,
            list(&self.dependencies),
            list(&self.unresolved_obligations),
            self.provenance,
            list(&failures)
        )
    }
}

pub trait HostChecker {
    fn name(&self) -> &'static str;
    fn version(&self) -> &'static str;
    fn evidence_class(&self) -> &'static str;
    fn config_hash(&self) -> String;
    fn is_synthetic(&self) -> bool {
        false
    }

    fn request(
        &self,
        claim_id: impl Into<String>,
        claim: Claim,
        witness: Option<Witness>,
    ) -> VerificationRequest
    where
        Self: Sized,
    {
        VerificationRequest::new(
            claim_id,
            claim,
            witness,
            self.name(),
            self.version(),
            self.config_hash(),
        )
    }

    fn check(&self, req: &VerificationRequest) -> VerificationResult;
}

fn build_result(
    checker: &dyn HostChecker,
    req: &VerificationRequest,
    verdict: HarnessVerdict,
    rejection_class: Option<RejectionClass>,
    detail: impl Into<String>,
    outcome: Outcome,
) -> VerificationResult {
    let (origin, provenance) = if checker.is_synthetic() {
        (ExecutionOrigin::Synthetic, ResultProvenance::SyntheticReported)
    } else {
        (ExecutionOrigin::Host, ResultProvenance::HostChecked)
    };
    let status = StatusFields::for_run(outcome, origin, ReplayLevel::NotReplayed);
    VerificationResult {
        request_id: req.request_id(),
        claim_id: req.claim_id.clone(),
        claim: req.claim.clone(),
        witness: req.witness.clone(),
        checker_name: req.checker_name.clone(),
        checker_version: req.checker_version.clone(),
        checker_config_hash: req.checker_config_hash.clone(),
        verdict,
        evidence_class: checker.evidence_class(),
        rejection_class,
        detail: detail.into(),
        synthetic: checker.is_synthetic(),
        status,
        provenance,
    }
}

fn check_identity(
    checker: &dyn HostChecker,
    req: &VerificationRequest,
) -> Option<VerificationResult> {
    if req.checker_name != checker.name()
        || req.checker_version != checker.version()
        || req.checker_config_hash != checker.config_hash()
    {
        return Some(build_result(
            checker,
            req,
            HarnessVerdict::Inconclusive,
            Some(RejectionClass::CheckerFailure),
            "request checker identity/config does not match host-selected checker",
            Outcome::Inconclusive,
        ));
    }
    None
}

// --- 1. RationalIdentityChecker (R01, R02, R03) ---

pub struct RationalIdentityChecker;

impl HostChecker for RationalIdentityChecker {
    fn name(&self) -> &'static str {
        "rational_identity"
    }
    fn version(&self) -> &'static str {
        "3"
    }
    fn evidence_class(&self) -> &'static str {
        "exact_rational_identity"
    }
    fn config_hash(&self) -> String {
        crate::sha256_hex(POLY_SEMANTICS_DESC.as_bytes())
    }

    fn check(&self, req: &VerificationRequest) -> VerificationResult {
        if let Some(bad) = check_identity(self, req) {
            return bad;
        }
        let Claim::RationalIdentity { statement } = &req.claim else {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "expected rational_identity claim",
                Outcome::Inconclusive,
            );
        };
        let Some(Witness::RationalIdentity {
            statement: wit_stmt,
        }) = &req.witness
        else {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "witness missing or wrong kind",
                Outcome::Inconclusive,
            );
        };
        if norm_stmt(wit_stmt) != norm_stmt(statement) {
            return build_result(
                self,
                req,
                HarnessVerdict::Fail,
                Some(RejectionClass::InvalidWitness),
                "witness statement substituted/unrelated to claim",
                Outcome::Inconclusive,
            );
        }
        let parsed = split_comparison(statement).and_then(|(l, op, r)| {
            if op != CmpOp::Eq {
                return Err(ExprError::Parse("identity needs ==".into()));
            }
            let pl = eval_poly(&parse_expr(l)?)?;
            let pr = eval_poly(&parse_expr(r)?)?;
            Ok(pl == pr)
        });
        match parsed {
            Ok(true) => build_result(
                self,
                req,
                HarnessVerdict::Pass,
                None,
                "polynomial normal forms equal over Q^n (total, exact)",
                Outcome::IdentityProved,
            ),
            Ok(false) => build_result(
                self,
                req,
                HarnessVerdict::Fail,
                None,
                "polynomial normal forms differ: identity refuted as stated; no assignment witness claimed",
                Outcome::IdentityRefuted,
            ),
            Err(ExprError::Overflow) => build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                None,
                "bounded i128 rational overflow: computation unsupported, not a refutation (R11)",
                Outcome::Unsupported,
            ),
            Err(ExprError::NonConstDivisor) => build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                None,
                "UNSUPPORTED rational function: division by non-constant; not total on Q^n",
                Outcome::Unsupported,
            ),
            Err(ExprError::BadExponent(_)) | Err(ExprError::DivZero) => build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                None,
                "UNSUPPORTED under total polynomial semantics: exponent/divisor outside grammar (R23)",
                Outcome::Unsupported,
            ),
            Err(err) => build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                format!("parse/eval error: {err}"),
                Outcome::Inconclusive,
            ),
        }
    }
}

// --- 2. RationalClaimChecker (R01, R04) ---

pub struct RationalClaimChecker;

impl HostChecker for RationalClaimChecker {
    fn name(&self) -> &'static str {
        "rational_claim"
    }
    fn version(&self) -> &'static str {
        "3"
    }
    fn evidence_class(&self) -> &'static str {
        "exact_rational_claim"
    }
    fn config_hash(&self) -> String {
        crate::sha256_hex(b"domain=Q^n_exact_assignment;scope=instance_only;div_zero=inconclusive")
    }

    fn check(&self, req: &VerificationRequest) -> VerificationResult {
        if let Some(bad) = check_identity(self, req) {
            return bad;
        }
        let Claim::RationalClaim { statement, scope } = &req.claim else {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "expected rational_claim",
                Outcome::Inconclusive,
            );
        };
        if *scope != ClaimScope::Instance {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                None,
                "universal scope unsupported: one exact binding does not prove a universal claim",
                Outcome::Unsupported,
            );
        }
        let Some(Witness::RationalClaim {
            statement: wit_stmt,
            bindings,
        }) = &req.witness
        else {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "witness bindings missing",
                Outcome::Inconclusive,
            );
        };
        if let Some(ws) = wit_stmt {
            if norm_stmt(ws) != norm_stmt(statement) {
                return build_result(
                    self,
                    req,
                    HarnessVerdict::Fail,
                    Some(RejectionClass::InvalidWitness),
                    "witness for unrelated claim",
                    Outcome::Inconclusive,
                );
            }
        }
        let free = match free_vars_of_comparison(statement) {
            Ok(v) => v,
            Err(err) => {
                return build_result(
                    self,
                    req,
                    HarnessVerdict::Inconclusive,
                    Some(RejectionClass::MalformedWitness),
                    format!("claim parse failed: {err}"),
                    Outcome::Inconclusive,
                );
            }
        };
        let bound_keys: BTreeSet<String> = bindings.keys().cloned().collect();
        if bound_keys != free {
            return build_result(
                self,
                req,
                HarnessVerdict::Fail,
                Some(RejectionClass::InvalidWitness),
                format!("binding names {bound_keys:?} != claim names {free:?}"),
                Outcome::Inconclusive,
            );
        }
        let eval = split_comparison(statement).and_then(|(l, op, r)| {
            let lv = eval_expr(&parse_expr(l)?, bindings)?;
            let rv = eval_expr(&parse_expr(r)?, bindings)?;
            Ok(match op {
                CmpOp::Eq => lv == rv,
                CmpOp::Ne => lv != rv,
                CmpOp::Le => lv <= rv,
                CmpOp::Ge => lv >= rv,
                CmpOp::Lt => lv < rv,
                CmpOp::Gt => lv > rv,
            })
        });
        match eval {
            Ok(true) => build_result(
                self,
                req,
                HarnessVerdict::Pass,
                None,
                "exact rational evaluation true at this instance only",
                Outcome::InstanceChecked,
            ),
            Ok(false) => build_result(
                self,
                req,
                HarnessVerdict::Fail,
                Some(RejectionClass::ValidCounterexample),
                "exact rational evaluation false at witness bindings in Q^n",
                Outcome::CounterexampleChecked,
            ),
            Err(ExprError::Overflow) => build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                None,
                "bounded i128 rational overflow: computation unsupported, not a counterexample (R11)",
                Outcome::Unsupported,
            ),
            Err(ExprError::DivZero) => build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                None,
                "undefined at witness bindings (division by zero); definedness preserved (R12)",
                Outcome::Unsupported,
            ),
            Err(err) => build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                format!("eval error: {err}"),
                Outcome::Inconclusive,
            ),
        }
    }
}

// --- 3. AlgebraicChecker (exact pair arithmetic a + b*sqrt(d)) ---

pub struct AlgebraicChecker;

fn is_perfect_square(d: i64) -> bool {
    // Integer binary search only: no float seed in an exact checker.
    if d < 0 {
        return false;
    }
    let target = i128::from(d);
    let (mut lo, mut hi) = (0i128, target.min(3_037_000_500));
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        match (mid * mid).cmp(&target) {
            Ordering::Equal => return true,
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid - 1,
        }
    }
    false
}

impl HostChecker for AlgebraicChecker {
    fn name(&self) -> &'static str {
        "algebraic"
    }
    fn version(&self) -> &'static str {
        "2"
    }
    fn evidence_class(&self) -> &'static str {
        "exact_algebraic"
    }
    fn config_hash(&self) -> String {
        crate::sha256_hex(b"exact_quadratic_pair_arithmetic")
    }

    fn check(&self, req: &VerificationRequest) -> VerificationResult {
        if let Some(bad) = check_identity(self, req) {
            return bad;
        }
        let Claim::Algebraic { a, b, d, coeffs } = &req.claim else {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "expected algebraic claim",
                Outcome::Inconclusive,
            );
        };
        let Some(Witness::Algebraic { a: wa, b: wb }) = &req.witness else {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "algebraic witness missing",
                Outcome::Inconclusive,
            );
        };
        if wa != a || wb != b {
            return build_result(
                self,
                req,
                HarnessVerdict::Fail,
                Some(RejectionClass::InvalidWitness),
                "witness element substituted/unrelated to claim element",
                Outcome::Inconclusive,
            );
        }
        if *d <= 1 || is_perfect_square(*d) || coeffs.is_empty() {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "d must be non-square > 1 and coeffs non-empty",
                Outcome::Inconclusive,
            );
        }
        let dr = Rat::from_int(i128::from(*d));
        let mut x = Rat::from_int(0);
        let mut y = Rat::from_int(0);
        for &c in coeffs.iter().rev() {
            let next_x = x
                .checked_mul(*a)
                .and_then(|t1| {
                    y.checked_mul(*b)
                        .and_then(|t2| t2.checked_mul(dr))
                        .and_then(|t2| t1.checked_add(t2))
                })
                .and_then(|t| t.checked_add(Rat::from_int(i128::from(c))));
            let next_y = x
                .checked_mul(*b)
                .and_then(|t1| y.checked_mul(*a).and_then(|t2| t1.checked_add(t2)));
            match (next_x, next_y) {
                (Ok(nx), Ok(ny)) => {
                    x = nx;
                    y = ny;
                }
                _ => {
                    return build_result(
                        self,
                        req,
                        HarnessVerdict::Inconclusive,
                        None,
                        "bounded rational overflow in algebraic evaluation: unsupported, not a refutation (R11)",
                        Outcome::Unsupported,
                    );
                }
            }
        }
        if x.is_zero() && y.is_zero() {
            build_result(
                self,
                req,
                HarnessVerdict::Pass,
                None,
                format!("residual=(0,0) d={d}"),
                Outcome::ClaimChecked,
            )
        } else {
            build_result(
                self,
                req,
                HarnessVerdict::Fail,
                Some(RejectionClass::ValidCounterexample),
                format!("residual=({x},{y}) d={d}"),
                Outcome::CounterexampleChecked,
            )
        }
    }
}

// --- 4. SignedGraphChecker (direct bridge to crate::signed) ---

pub struct SignedGraphChecker;

impl HostChecker for SignedGraphChecker {
    fn name(&self) -> &'static str {
        "signed_graph"
    }
    fn version(&self) -> &'static str {
        "1"
    }
    fn evidence_class(&self) -> &'static str {
        "gf2_stacked_certificate_audit"
    }
    fn config_hash(&self) -> String {
        crate::sha256_hex(b"gf2_fundamental_basis_stacked_audit")
    }

    fn check(&self, req: &VerificationRequest) -> VerificationResult {
        if let Some(bad) = check_identity(self, req) {
            return bad;
        }
        let Claim::SignedGraphRepair {
            vertices,
            edges,
            protected,
        } = &req.claim
        else {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "expected signed_graph claim",
                Outcome::Inconclusive,
            );
        };
        let Some(Witness::SignedGraphRepair(cert)) = &req.witness else {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "expected signed_graph certificate witness",
                Outcome::Inconclusive,
            );
        };
        let graph = match SignedGraph::try_new(*vertices, edges) {
            Ok(g) => g,
            Err(err) => {
                return build_result(
                    self,
                    req,
                    HarnessVerdict::Inconclusive,
                    Some(RejectionClass::MalformedWitness),
                    format!("bad graph: {err:?}"),
                    Outcome::Inconclusive,
                );
            }
        };
        match audit_stacked_certificate(&graph, protected, cert) {
            Ok(true) => build_result(
                self,
                req,
                HarnessVerdict::Pass,
                None,
                "independent GF(2) stacked certificate audit passed",
                Outcome::ClaimChecked,
            ),
            Ok(false) => build_result(
                self,
                req,
                HarnessVerdict::Fail,
                Some(RejectionClass::InvalidWitness),
                "independent GF(2) audit disagreed with certificate",
                Outcome::InstanceRefuted,
            ),
            Err(err) => build_result(
                self,
                req,
                HarnessVerdict::Fail,
                Some(RejectionClass::InvalidWitness),
                format!("audit refused: {err:?}"),
                Outcome::InstanceRefuted,
            ),
        }
    }
}

// --- 5. IdentitySyntheticChecker (synthetic plumbing only; NEVER authorizes VERIFIED) ---

pub struct IdentitySyntheticChecker;

impl HostChecker for IdentitySyntheticChecker {
    fn name(&self) -> &'static str {
        "identity_synthetic"
    }
    fn version(&self) -> &'static str {
        "1"
    }
    fn evidence_class(&self) -> &'static str {
        "synthetic_plumbing_only"
    }
    fn config_hash(&self) -> String {
        crate::sha256_hex(b"synthetic_plumbing_only")
    }
    fn is_synthetic(&self) -> bool {
        true
    }

    fn check(&self, req: &VerificationRequest) -> VerificationResult {
        if let Some(bad) = check_identity(self, req) {
            return bad;
        }
        let Some(Witness::Synthetic { asserted_verdict }) = &req.witness else {
            return build_result(
                self,
                req,
                HarnessVerdict::Inconclusive,
                Some(RejectionClass::MalformedWitness),
                "synthetic witness needs asserted_verdict",
                Outcome::Inconclusive,
            );
        };
        build_result(
            self,
            req,
            *asserted_verdict,
            None,
            "SYNTHETIC PLUMBING ONLY: asserted verdict echoed, nothing checked",
            Outcome::SyntheticAssertion,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::status::MathematicalStatus;

    #[test]
    fn r01_r02_r03_polynomial_identity_and_undefined_rational() {
        let c = RationalIdentityChecker;
        // R01: rational functions unsupported
        for s in ["x/x == 1", "(x*x)/x == x", "1/(1/x) == x"] {
            let r = c.check(&c.request(
                "C",
                Claim::RationalIdentity {
                    statement: s.into(),
                },
                Some(Witness::RationalIdentity {
                    statement: s.into(),
                }),
            ));
            assert_eq!(r.verdict, HarnessVerdict::Inconclusive);
            assert_eq!(r.status.reported_outcome(), Outcome::Unsupported);
            assert_eq!(
                r.status.mathematical_status(),
                MathematicalStatus::NotEstablished
            );
        }
        // R02: exact polynomial identity proved
        let ok_stmt = "(x+1)**2 == x**2 + 2*x + 1";
        let r = c.check(&c.request(
            "C",
            Claim::RationalIdentity {
                statement: ok_stmt.into(),
            },
            Some(Witness::RationalIdentity {
                statement: ok_stmt.into(),
            }),
        ));
        assert_eq!(r.verdict, HarnessVerdict::Pass);
        assert_eq!(r.status.reported_outcome(), Outcome::IdentityProved);
        assert_eq!(r.status.mathematical_status(), MathematicalStatus::Proved);

        // R03: false identity is IDENTITY_REFUTED with no assignment witness claimed
        let bad_stmt = "(x+1)**2 == x**2 + 1";
        let r = c.check(&c.request(
            "C",
            Claim::RationalIdentity {
                statement: bad_stmt.into(),
            },
            Some(Witness::RationalIdentity {
                statement: bad_stmt.into(),
            }),
        ));
        assert_eq!(r.verdict, HarnessVerdict::Fail);
        assert_eq!(r.status.reported_outcome(), Outcome::IdentityRefuted);
        assert_eq!(r.rejection_class, None);
    }

    #[test]
    fn r04_instance_scope_counterexample_and_div_zero() {
        let c = RationalClaimChecker;
        let bindings = |v: i128| [("x".to_string(), Rat::from_int(v))].into_iter().collect();
        let ce = c.check(&c.request(
            "C",
            Claim::RationalClaim {
                statement: "x*x == x".into(),
                scope: ClaimScope::Instance,
            },
            Some(Witness::RationalClaim {
                statement: None,
                bindings: bindings(2),
            }),
        ));
        assert_eq!(ce.status.reported_outcome(), Outcome::CounterexampleChecked);
        assert_eq!(
            ce.rejection_class,
            Some(RejectionClass::ValidCounterexample)
        );

        let inst = c.check(&c.request(
            "C",
            Claim::RationalClaim {
                statement: "x*x == x".into(),
                scope: ClaimScope::Instance,
            },
            Some(Witness::RationalClaim {
                statement: None,
                bindings: bindings(1),
            }),
        ));
        assert_eq!(inst.status.reported_outcome(), Outcome::InstanceChecked);

        let univ = c.check(&c.request(
            "C",
            Claim::RationalClaim {
                statement: "x*x == x".into(),
                scope: ClaimScope::Universal,
            },
            Some(Witness::RationalClaim {
                statement: None,
                bindings: bindings(1),
            }),
        ));
        assert_eq!(univ.verdict, HarnessVerdict::Inconclusive);
        assert_eq!(univ.status.reported_outcome(), Outcome::Unsupported);

        let dz = c.check(&c.request(
            "C",
            Claim::RationalClaim {
                statement: "x/x == 1".into(),
                scope: ClaimScope::Instance,
            },
            Some(Witness::RationalClaim {
                statement: None,
                bindings: bindings(0),
            }),
        ));
        assert_eq!(dz.verdict, HarnessVerdict::Inconclusive);
        assert_eq!(dz.status.reported_outcome(), Outcome::Unsupported);
    }

    #[test]
    fn overflow_is_unsupported_not_refutation_and_definedness_preserved() {
        // T11/R11: bounded i128 overflow is not a counterexample.
        let c = RationalIdentityChecker;
        let huge = "170141183460469231731687303715884105727";
        let stmt = format!("({huge}*x)**2 == x");
        let r = c.check(&c.request(
            "C",
            Claim::RationalIdentity {
                statement: stmt.clone(),
            },
            Some(Witness::RationalIdentity { statement: stmt }),
        ));
        assert_eq!(r.verdict, HarnessVerdict::Inconclusive);
        assert_eq!(r.status.reported_outcome(), Outcome::Unsupported);
        assert_eq!(r.rejection_class, None);

        // T12/R12: 0*(1/x) does not erase the definedness condition.
        for stmt in ["0*(1/x) == 0", "x/x == 1"] {
            let r = c.check(&c.request(
                "C",
                Claim::RationalIdentity {
                    statement: stmt.into(),
                },
                Some(Witness::RationalIdentity {
                    statement: stmt.into(),
                }),
            ));
            assert_eq!(r.verdict, HarnessVerdict::Inconclusive, "{stmt}");
            assert_eq!(r.status.reported_outcome(), Outcome::Unsupported);
        }
    }

    #[test]
    fn same_claim_id_different_statement_does_not_bind() {
        // T13/T14: identifier equality is not statement equality.
        let c = RationalIdentityChecker;
        let req_a = c.request(
            "C1",
            Claim::RationalIdentity {
                statement: "x + 1 == x + 1".into(),
            },
            Some(Witness::RationalIdentity {
                statement: "x + 1 == x + 1".into(),
            }),
        );
        let req_b = c.request(
            "C1",
            Claim::RationalIdentity {
                statement: "x + 2 == x + 2".into(),
            },
            Some(Witness::RationalIdentity {
                statement: "x + 2 == x + 2".into(),
            }),
        );
        assert_ne!(req_a.request_id(), req_b.request_id());
        let res_a = c.check(&req_a);
        assert!(res_a.binds(&req_a));
        assert!(!res_a.binds(&req_b));
    }

    #[test]
    fn substituted_witness_and_checker_identity_are_refused() {
        let c = RationalIdentityChecker;
        // Witness for a different (true) identity must not verify this claim.
        let r = c.check(&c.request(
            "C",
            Claim::RationalIdentity {
                statement: "x + 1 == x + 2".into(),
            },
            Some(Witness::RationalIdentity {
                statement: "x + 1 == x + 1".into(),
            }),
        ));
        assert_eq!(r.verdict, HarnessVerdict::Fail);
        assert_eq!(r.rejection_class, Some(RejectionClass::InvalidWitness));

        // A request naming a different checker/config than the host-selected
        // checker is refused, never silently re-bound.
        let mut req = c.request(
            "C",
            Claim::RationalIdentity {
                statement: "x == x".into(),
            },
            Some(Witness::RationalIdentity {
                statement: "x == x".into(),
            }),
        );
        req.checker_config_hash = "forged".into();
        let r2 = c.check(&req);
        assert_eq!(r2.verdict, HarnessVerdict::Inconclusive);
        assert_eq!(r2.rejection_class, Some(RejectionClass::CheckerFailure));
        assert!(!r2.binds(&c.request(
            "C",
            Claim::RationalIdentity {
                statement: "x == x".into(),
            },
            Some(Witness::RationalIdentity {
                statement: "x == x".into(),
            }),
        )));
    }

    #[test]
    fn rat_cmp_exact_at_i128_overflow_scale() {
        // Cross products overflow i128; a saturating comparison would
        // report these as equal. Continued fractions stay exact.
        let x = Rat::try_new(i128::MAX, i128::MAX - 1).unwrap();
        let y = Rat::try_new(i128::MAX - 1, i128::MAX - 2).unwrap();
        assert!(x < y);
        assert!(y > x);
        assert_ne!(x, y);
        assert_eq!(x.cmp(&x), Ordering::Equal);
        let nx = x.checked_neg().unwrap();
        let ny = y.checked_neg().unwrap();
        assert!(nx > ny);
        assert!(nx < Rat::from_int(0));
        assert!(Rat::from_int(0) < x);
        assert!(Rat::try_new(-3, 2).unwrap() < Rat::try_new(-4, 3).unwrap());
        assert!(Rat::try_new(22, 7).unwrap() > Rat::try_new(355, 113).unwrap());
    }

    #[test]
    fn is_perfect_square_integer_boundaries() {
        for (d, want) in [
            (-4i64, false),
            (0, true),
            (1, true),
            (2, false),
            (4, true),
            (15, false),
            (16, true),
            (9_223_372_030_926_249_001, true), // 3037000499^2
            (9_223_372_030_926_249_002, false),
            (i64::MAX, false),
        ] {
            assert_eq!(is_perfect_square(d), want, "d={d}");
        }
    }

    #[test]
    fn expr_precedence_and_adversarial_rejections() {
        assert!(check_rational_claim_str("-2**2 == -4").unwrap());
        assert!(check_rational_claim_str("2**-3 == 1/8").unwrap());
        assert!(check_rational_claim_str("x/2 == 1/4 with x=1/2").unwrap());
        for bad in [
            "1.5 == 3/2",
            "open('f') == 1",
            "2**1000 == 2",
            "1 == 1 == 1",
        ] {
            assert!(
                check_rational_claim_str(bad).is_err(),
                "expected err for {bad}"
            );
        }
    }
    #[test]
    fn checked_pow_exponent_boundaries_no_overflow() {
        // R18: refusal semantics identical debug/release, incl. i32::MIN.
        for exp in [i32::MIN, i32::MAX, -65, 65] {
            assert!(
                matches!(
                    Rat::from_int(2).checked_pow(exp),
                    Err(ExprError::BadExponent(_))
                ),
                "exp={exp}"
            );
        }
        assert_eq!(Rat::from_int(1).checked_pow(64).unwrap(), Rat::from_int(1));
        assert_eq!(Rat::from_int(1).checked_pow(-64).unwrap(), Rat::from_int(1));
        assert_eq!(Rat::from_int(5).checked_pow(0).unwrap(), Rat::from_int(1));
        assert_eq!(
            Rat::from_int(2).checked_pow(-3).unwrap(),
            Rat::try_new(1, 8).unwrap()
        );
    }

    #[test]
    fn rat_i128_min_consistent_representability() {
        // R19: one contract across constructors and identity operations.
        let min = Rat::from_int(i128::MIN);
        assert_eq!(Rat::try_new(i128::MIN, 1).unwrap(), min);
        assert_eq!(Rat::try_new(i128::MIN, -1), Err(ExprError::Overflow));
        assert_eq!(min.checked_mul(Rat::from_int(1)).unwrap(), min);
        assert_eq!(min.checked_add(Rat::from_int(0)).unwrap(), min);
        assert_eq!(min.checked_div(Rat::from_int(1)).unwrap(), min);
        assert_eq!(min.checked_neg(), Err(ExprError::Overflow));
        assert_eq!(min.checked_div(min).unwrap(), Rat::from_int(1));
        assert_eq!(Rat::try_new(1, i128::MIN), Err(ExprError::Overflow));
    }

    #[test]
    fn definedness_before_simplification_table() {
        // R23: total polynomial semantics; definedness precedes algebra.
        let c = RationalIdentityChecker;
        for stmt in [
            "x/x == 1",
            "0*(1/x) == 0",
            "(1/x)-(1/x) == 0",
            "(1/x)**0 == 1",
            "x**(-1) == 1/x",
        ] {
            let r = c.check(&c.request(
                "C",
                Claim::RationalIdentity {
                    statement: stmt.into(),
                },
                Some(Witness::RationalIdentity {
                    statement: stmt.into(),
                }),
            ));
            assert_eq!(r.verdict, HarnessVerdict::Inconclusive, "{stmt}");
            assert_eq!(r.status.reported_outcome(), Outcome::Unsupported, "{stmt}");
        }
        // Division by constant zero is DivZero, not refutation.
        assert_eq!(
            check_rational_claim_str("x/(2-2) == 0 with x=1"),
            Err(ExprError::DivZero)
        );
        for stmt in ["x/2 + x/2 == x", "x**0 == 1"] {
            let r = c.check(&c.request(
                "C",
                Claim::RationalIdentity {
                    statement: stmt.into(),
                },
                Some(Witness::RationalIdentity {
                    statement: stmt.into(),
                }),
            ));
            assert_eq!(r.verdict, HarnessVerdict::Pass, "{stmt}");
        }
    }

    #[test]
    fn request_id_canonical_encoding_is_injective() {
        let base_claim = Claim::RationalClaim {
            statement: "x == 1".into(),
            scope: ClaimScope::Instance,
        };
        let req_none = VerificationRequest::new(
            "c1",
            base_claim.clone(),
            Some(Witness::RationalClaim {
                statement: None,
                bindings: BTreeMap::new(),
            }),
            "checker",
            "1.0",
            "cfg",
        );
        let req_empty = VerificationRequest::new(
            "c1",
            base_claim.clone(),
            Some(Witness::RationalClaim {
                statement: Some("".into()),
                bindings: BTreeMap::new(),
            }),
            "checker",
            "1.0",
            "cfg",
        );
        assert_ne!(req_none.request_id(), req_empty.request_id());

        let req_no_witness = VerificationRequest::new(
            "c1",
            base_claim.clone(),
            None,
            "checker",
            "1.0",
            "cfg",
        );
        assert_ne!(req_none.request_id(), req_no_witness.request_id());

        let req_norm_a = VerificationRequest::new(
            "c1",
            Claim::RationalIdentity {
                statement: "x  +  y == y + x".into(),
            },
            None,
            "checker",
            "1.0",
            "cfg",
        );
        let req_norm_b = VerificationRequest::new(
            "c1",
            Claim::RationalIdentity {
                statement: "x + y == y + x".into(),
            },
            None,
            "checker",
            "1.0",
            "cfg",
        );
        assert_eq!(req_norm_a.request_id(), req_norm_b.request_id());

        let req_diff_cfg = VerificationRequest::new(
            "c1",
            base_claim,
            None,
            "checker",
            "1.0",
            "cfg2",
        );
        assert_ne!(req_no_witness.request_id(), req_diff_cfg.request_id());
    }

    #[test]
    fn verification_result_provenance_tracks_checker_origin() {
        let host = RationalIdentityChecker;
        let host_req = host.request(
            "id-1",
            Claim::RationalIdentity {
                statement: "x + 0 == x".into(),
            },
            Some(Witness::RationalIdentity {
                statement: "x + 0 == x".into(),
            }),
        );
        let host_res = host.check(&host_req);
        assert!(host_res.binds(&host_req));
        assert_eq!(host_res.provenance(), ResultProvenance::HostChecked);

        let syn = IdentitySyntheticChecker;
        let syn_req = syn.request(
            "syn-1",
            Claim::Synthetic {
                label: "probe".into(),
            },
            Some(Witness::Synthetic {
                asserted_verdict: HarnessVerdict::Pass,
            }),
        );
        let syn_res = syn.check(&syn_req);
        assert!(syn_res.binds(&syn_req));
        assert_eq!(syn_res.provenance(), ResultProvenance::SyntheticReported);
    }

    #[test]
    fn rn014_exposure_carries_all_five_sections() {
        let c = RationalIdentityChecker;
        let ok_stmt = "(x+1)**2 == x**2 + 2*x + 1";
        let res = c.check(&c.request(
            "EXP-1",
            Claim::RationalIdentity {
                statement: ok_stmt.into(),
            },
            Some(Witness::RationalIdentity {
                statement: ok_stmt.into(),
            }),
        ));
        assert_eq!(res.verdict, HarnessVerdict::Pass);
        let exposure =
            ResultExposure::from_result(&res, vec!["request-binding".to_string()], vec![], vec![])
                .expect("exposure of a checked result");
        assert!(exposure
            .provenance
            .starts_with("host_checked by rational_identity"));
        assert!(exposure
            .verified_content
            .contains("mathematical status Proved"));
        let rendered = exposure.render();
        for heading in [
            "verified_content:",
            "dependencies:",
            "unresolved_obligations:",
            "provenance:",
            "localized_failures:",
        ] {
            assert!(rendered.contains(heading), "missing section {heading}");
        }
        // An empty obligation list is rendered, not omitted.
        assert!(rendered.contains("unresolved_obligations: (none recorded)"));
        // An open obligation supplied by the caller is exposed.
        let with_obligation = ResultExposure::from_result(
            &res,
            vec![],
            vec!["ANA998-LATER wave remains closed".to_string()],
            vec![],
        )
        .expect("exposure with obligation");
        assert!(with_obligation
            .render()
            .contains("unresolved_obligations: ANA998-LATER wave remains closed"));
    }

    #[test]
    fn rn014_exposure_localizes_failures_and_marks_synthetic_provenance() {
        let c = RationalIdentityChecker;
        let bad_stmt = "(x+1)**2 == x**2 + 1";
        let res = c.check(&c.request(
            "EXP-2",
            Claim::RationalIdentity {
                statement: bad_stmt.into(),
            },
            Some(Witness::RationalIdentity {
                statement: bad_stmt.into(),
            }),
        ));
        assert_eq!(res.verdict, HarnessVerdict::Fail);
        let exposure = ResultExposure::from_result(&res, vec![], vec![], vec![]).expect("exposure");
        assert_eq!(exposure.localized_failures.len(), 1);
        assert_eq!(exposure.localized_failures[0].0, "EXP-2");
        assert!(exposure.render().contains("localized_failures: EXP-2:"));

        // Synthetic results expose their provenance as synthetic and
        // their content as establishing nothing.
        let syn = IdentitySyntheticChecker;
        let syn_res = syn.check(&syn.request(
            "EXP-3",
            Claim::Synthetic {
                label: "probe".into(),
            },
            Some(Witness::Synthetic {
                asserted_verdict: HarnessVerdict::Pass,
            }),
        ));
        let exposure =
            ResultExposure::from_result(&syn_res, vec![], vec![], vec![]).expect("exposure");
        assert!(exposure.provenance.starts_with("synthetic_reported"));
        assert!(exposure
            .verified_content
            .contains("mathematical status NotEstablished"));
    }

    #[test]
    fn rn014_exposure_refuses_an_empty_claim_id() {
        let c = RationalIdentityChecker;
        let res = c.check(&c.request(
            "",
            Claim::RationalIdentity {
                statement: "x + 0 == x".into(),
            },
            Some(Witness::RationalIdentity {
                statement: "x + 0 == x".into(),
            }),
        ));
        assert_eq!(
            ResultExposure::from_result(&res, vec![], vec![], vec![]),
            Err(ExposureRefusal::EmptyClaimId)
        );
    }
}
