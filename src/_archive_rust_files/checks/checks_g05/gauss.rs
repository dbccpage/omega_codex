//! Exact Gaussian rationals Q(i), square matrices over them, the rank over Q(i) by
//! realification, and the case/report plumbing shared by the drop-one, Jordan-Wigner and
//! no-cloning checks. No floats anywhere.

use crate::cycle_balance_phi1::{rank_exact, Refusal, Q};
use crate::jsonw::{self, frac_str, J};
use num_bigint::BigInt;
use num_traits::{One, Zero};

/// A Gaussian rational re + im i.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct G {
    pub re: Q,
    pub im: Q,
}

pub fn qi(x: i64) -> Q {
    Q::from_integer(BigInt::from(x))
}
pub fn qr(p: i64, d: i64) -> Q {
    Q::new(BigInt::from(p), BigInt::from(d))
}
/// The integer Gaussian number re + im i.
pub fn g(re: i64, im: i64) -> G {
    G { re: qi(re), im: qi(im) }
}
/// The real Gaussian rational x.
pub fn gq(x: Q) -> G {
    G { re: x, im: Q::zero() }
}
pub fn gqq(re: Q, im: Q) -> G {
    G { re, im }
}

impl G {
    pub fn zero() -> G {
        g(0, 0)
    }
    pub fn one() -> G {
        g(1, 0)
    }
    pub fn i() -> G {
        g(0, 1)
    }
    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
    pub fn add(&self, b: &G) -> G {
        G { re: &self.re + &b.re, im: &self.im + &b.im }
    }
    pub fn sub(&self, b: &G) -> G {
        G { re: &self.re - &b.re, im: &self.im - &b.im }
    }
    pub fn mul(&self, b: &G) -> G {
        G { re: &self.re * &b.re - &self.im * &b.im, im: &self.re * &b.im + &self.im * &b.re }
    }
    pub fn neg(&self) -> G {
        G { re: -&self.re, im: -&self.im }
    }
    pub fn conj(&self) -> G {
        G { re: self.re.clone(), im: -&self.im }
    }
    /// |z|^2.
    pub fn norm(&self) -> Q {
        &self.re * &self.re + &self.im * &self.im
    }
}

pub type GMat = Vec<Vec<G>>;

/// A square matrix from integer entries.
pub fn imat_g<R: AsRef<[i64]>>(rows: &[R]) -> GMat {
    rows.iter().map(|r| r.as_ref().iter().map(|&x| g(x, 0)).collect()).collect()
}

/// Nonempty and square, else a refusal.
pub fn check_square(m: &GMat, name: &str) -> Result<(), Refusal> {
    if m.is_empty() {
        return Err(Refusal(format!("{name}: not a nonempty matrix")));
    }
    if m.iter().any(|r| r.len() != m.len()) {
        return Err(Refusal(format!("{name}: not square")));
    }
    Ok(())
}

pub fn ident(k: usize) -> GMat {
    (0..k).map(|i| (0..k).map(|j| if i == j { G::one() } else { G::zero() }).collect()).collect()
}
pub fn zeros(k: usize) -> GMat {
    vec![vec![G::zero(); k]; k]
}
pub fn diag(xs: &[G]) -> GMat {
    let n = xs.len();
    (0..n).map(|i| (0..n).map(|j| if i == j { xs[i].clone() } else { G::zero() }).collect()).collect()
}
pub fn mmul(a: &GMat, b: &GMat) -> GMat {
    let k = a.len();
    (0..k)
        .map(|i| {
            (0..k)
                .map(|j| {
                    let mut acc = G::zero();
                    for l in 0..k {
                        if !a[i][l].is_zero() && !b[l][j].is_zero() {
                            acc = acc.add(&a[i][l].mul(&b[l][j]));
                        }
                    }
                    acc
                })
                .collect()
        })
        .collect()
}
pub fn madd(a: &GMat, b: &GMat) -> GMat {
    a.iter().zip(b).map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| x.add(y)).collect()).collect()
}
pub fn mscale(s: &G, a: &GMat) -> GMat {
    a.iter().map(|r| r.iter().map(|x| s.mul(x)).collect()).collect()
}
pub fn mneg(a: &GMat) -> GMat {
    mscale(&g(-1, 0), a)
}
pub fn msub(a: &GMat, b: &GMat) -> GMat {
    madd(a, &mneg(b))
}
pub fn adjoint(a: &GMat) -> GMat {
    let k = a.len();
    (0..k).map(|i| (0..k).map(|j| a[j][i].conj()).collect()).collect()
}
pub fn trace(a: &GMat) -> G {
    (0..a.len()).fold(G::zero(), |acc, i| acc.add(&a[i][i]))
}
pub fn kron(a: &GMat, b: &GMat) -> GMat {
    let (n, m) = (a.len(), b.len());
    (0..n * m).map(|i| (0..n * m).map(|j| a[i / m][j / m].mul(&b[i % m][j % m])).collect()).collect()
}
pub fn anticomm(a: &GMat, b: &GMat) -> GMat {
    madd(&mmul(a, b), &mmul(b, a))
}
pub fn comm(a: &GMat, b: &GMat) -> GMat {
    msub(&mmul(a, b), &mmul(b, a))
}
pub fn is_hermitian(a: &GMat) -> bool {
    *a == adjoint(a)
}
pub fn mpow(a: &GMat, k: usize) -> GMat {
    let mut out = ident(a.len());
    for _ in 0..k {
        out = mmul(&out, a);
    }
    out
}
pub fn flat(m: &GMat) -> Vec<G> {
    m.iter().flat_map(|r| r.iter().cloned()).collect()
}

/// Exact determinant by cofactor expansion (small matrices only).
pub fn det(a: &GMat) -> G {
    let n = a.len();
    if n == 1 {
        return a[0][0].clone();
    }
    let mut acc = G::zero();
    for j in 0..n {
        let minor: GMat =
            a[1..].iter().map(|r| r.iter().enumerate().filter(|(c, _)| *c != j).map(|(_, x)| x.clone()).collect()).collect();
        let term = a[0][j].mul(&det(&minor));
        acc = if j % 2 == 0 { acc.add(&term) } else { acc.sub(&term) };
    }
    acc
}

pub fn pauli_x() -> GMat {
    imat_g(&[[0, 1], [1, 0]])
}
pub fn pauli_y() -> GMat {
    vec![vec![G::zero(), g(0, -1)], vec![g(0, 1), G::zero()]]
}
pub fn pauli_z() -> GMat {
    imat_g(&[[1, 0], [0, -1]])
}

/// Rank over Q(i) of a list of complex vectors, by realification: each row v contributes
/// the real rows (Re v, Im v) and (-Im v, Re v), so the real rank is twice the complex rank.
pub fn rank_q_i(rows: &[Vec<G>]) -> Result<usize, Fail> {
    if rows.is_empty() {
        return Ok(0);
    }
    let mut real = Vec::with_capacity(2 * rows.len());
    for v in rows {
        real.push(v.iter().map(|x| x.re.clone()).chain(v.iter().map(|x| x.im.clone())).collect::<Vec<Q>>());
        real.push(v.iter().map(|x| -&x.im).chain(v.iter().map(|x| x.re.clone())).collect::<Vec<Q>>());
    }
    let r = rank_exact(&real);
    if r % 2 == 1 {
        return Err(Fail::Crash("realified rank is odd".into()));
    }
    Ok(r / 2)
}

// ---------------------------------------------------------------- failures and reports
/// A refusal (an input or certificate was rejected, the expected outcome of an adversarial
/// control) or a crash (an internal consistency check failed; never counts as a refusal).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fail {
    Refusal(String),
    Crash(String),
}

impl From<Refusal> for Fail {
    fn from(r: Refusal) -> Fail {
        Fail::Refusal(r.0)
    }
}

impl Fail {
    pub fn is_refusal(&self) -> bool {
        matches!(self, Fail::Refusal(_))
    }
    pub fn describe(&self) -> String {
        match self {
            Fail::Refusal(m) => format!("Refusal: {m}"),
            Fail::Crash(m) => format!("RuntimeError: {m}"),
        }
    }
}

pub fn refuse<T>(msg: impl Into<String>) -> Result<T, Fail> {
    Err(Fail::Refusal(msg.into()))
}
pub fn crash<T>(msg: impl Into<String>) -> Result<T, Fail> {
    Err(Fail::Crash(msg.into()))
}

/// A report detail value: JSON-like, with tuples and integer-keyed maps kept apart so the
/// text report can be written the way Python's `repr` wrote it.
#[derive(Clone, Debug, PartialEq)]
pub enum V {
    Bool(bool),
    Int(i64),
    Str(String),
    List(Vec<V>),
    Tup(Vec<V>),
    Dict(Vec<(String, V)>),
    IntDict(Vec<(i64, V)>),
}

impl V {
    pub fn s(x: impl Into<String>) -> V {
        V::Str(x.into())
    }
    pub fn dict<K: Into<String>>(items: impl IntoIterator<Item = (K, V)>) -> V {
        V::Dict(items.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }
    pub fn get(&self, key: &str) -> Option<&V> {
        match self {
            V::Dict(items) => items.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn to_json(&self) -> J {
        match self {
            V::Bool(b) => J::Bool(*b),
            V::Int(i) => J::i(*i),
            V::Str(s) => J::s(s.clone()),
            V::List(a) | V::Tup(a) => J::arr(a.iter().map(|x| x.to_json())),
            V::Dict(m) => J::obj(m.iter().map(|(k, v)| (k.clone(), v.to_json()))),
            V::IntDict(m) => J::obj(m.iter().map(|(k, v)| (k.to_string(), v.to_json()))),
        }
    }
    /// Python `repr` (strings here never contain quotes or backslashes).
    pub fn repr(&self) -> String {
        let join = |a: &[V]| a.iter().map(|x| x.repr()).collect::<Vec<_>>().join(", ");
        match self {
            V::Bool(b) => (if *b { "True" } else { "False" }).to_string(),
            V::Int(i) => i.to_string(),
            V::Str(s) => format!("'{s}'"),
            V::List(a) => format!("[{}]", join(a)),
            V::Tup(a) if a.len() == 1 => format!("({},)", join(a)),
            V::Tup(a) => format!("({})", join(a)),
            V::Dict(m) => {
                format!("{{{}}}", m.iter().map(|(k, v)| format!("'{k}': {}", v.repr())).collect::<Vec<_>>().join(", "))
            }
            V::IntDict(m) => {
                format!("{{{}}}", m.iter().map(|(k, v)| format!("{k}: {}", v.repr())).collect::<Vec<_>>().join(", "))
            }
        }
    }
    /// Text form used in the report line: a bare string is printed as is (Python `str`).
    pub fn text(&self) -> String {
        match self {
            V::Str(s) => s.clone(),
            other => other.repr(),
        }
    }
}

/// Python `repr(Fraction)`: `Fraction(p, q)`.
pub fn frac_repr(q: &Q) -> String {
    format!("Fraction({}, {})", q.numer(), q.denom())
}

/// Python `str(Fraction)`.
pub fn fstr(q: &Q) -> String {
    frac_str(q)
}

#[derive(Clone, Debug)]
pub struct Case {
    pub case: String,
    /// "accept" or "refuse".
    pub expect: &'static str,
    pub ok: bool,
    pub detail: V,
}

pub type ValidFn = Box<dyn Fn() -> Result<V, Fail>>;
pub type RefusalFn = Box<dyn Fn() -> Result<(), Fail>>;

/// A valid control must return a value; an adversarial control must end in a refusal
/// (a crash there is a failure, not a refusal).
pub fn run(valid: Vec<(String, ValidFn)>, refusals: Vec<(String, RefusalFn)>) -> Vec<Case> {
    let mut out = Vec::new();
    for (name, f) in valid {
        let (detail, ok) = match f() {
            Ok(v) => (v, true),
            Err(e) => (V::s(format!("valid control failed: {}", e.describe())), false),
        };
        out.push(Case { case: name, expect: "accept", ok, detail });
    }
    for (name, f) in refusals {
        let (detail, ok) = match f() {
            Ok(()) => (V::s("NOT refused"), false),
            Err(Fail::Refusal(m)) => (V::s(format!("refused: {m}")), true),
            Err(e) => (V::s(format!("crashed instead of refusing: {}", e.describe())), false),
        };
        out.push(Case { case: name, expect: "refuse", ok, detail });
    }
    out
}

/// Print the report (`{"label", "ok", "cases"}` with indent 1, or text lines and a
/// summary) and return the exit status.
pub fn report(res: &[Case], json: bool) -> i32 {
    let good = res.iter().all(|r| r.ok);
    if json {
        let cases = res.iter().map(|r| {
            J::obj([
                ("case", J::s(r.case.clone())),
                ("expect", J::s(r.expect)),
                ("ok", J::Bool(r.ok)),
                ("detail", r.detail.to_json()),
            ])
        });
        let rep = J::obj([("label", J::s("FINITE_COMPUTATION")), ("ok", J::Bool(good)), ("cases", J::arr(cases))]);
        println!("{}", jsonw::dumps_indent(&rep, 1));
    } else {
        for r in res {
            println!("{} {}: {}", if r.ok { "ok  " } else { "FAIL" }, r.case, r.detail.text());
        }
        println!(
            "summary: {}/{} cases ok ({} valid accepted, {} adversarial refused) FINITE_COMPUTATION: {}",
            res.iter().filter(|r| r.ok).count(),
            res.len(),
            res.iter().filter(|r| r.expect == "accept").count(),
            res.iter().filter(|r| r.expect == "refuse").count(),
            if good { "PASS" } else { "FAIL" }
        );
    }
    if good {
        0
    } else {
        1
    }
}

/// True when x is a nonnegative integer; returns it.
pub fn as_natural(x: &Q) -> Option<usize> {
    if x.denom().is_one() && *x.numer() >= BigInt::zero() {
        x.numer().to_string().parse().ok()
    } else {
        None
    }
}
