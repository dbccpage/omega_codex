//! DER-11507. Euler step against Cayley step over the Gaussian integers (milestone 5.6).
//!
//! Lean module mirrored: `PhaseKernels.CayleyStep` (`euler_defect`, `euler_not_unitary`,
//! `pair_unitary`, `cayley_unitary`, `cayley_conserves`, `smatrix_unitary`, `smatrix_defect`,
//! `smatrix_identity`, `smatrix_from_K`; the fixtures `F9Model` and `GI2`). Everything here is
//! exact: 2 x 2 matrices over `Z[i]`, with a common denominator carried by hand.
//!
//! With `h = H/d` for an integer self-adjoint `H` and a whole `d > 0`:
//! - the Euler step `U = I - i h` gives `W = d U = d I - i H` and `W* W = d^2 I + H^2`;
//! - the Cayley step `U = (I + i h)^(-1)(I - i h)` is `adj(b) a / det(b)` with `a = d I - i H`,
//!   `b = d I + i H`; it is unitary when `(adj(b) a)* (adj(b) a) = |det b|^2 I`, and it keeps
//!   `H` when `(adj(b) a)* H (adj(b) a) = |det b|^2 H`;
//! - the S-matrix `S = (I + i K)(I - i K)^(-1)` with `K = K2/d` is `(d I + i K2) adj(c) / N`,
//!   `c = d I - i K2`, `N = det(c)`; with `2 i T = S - I` the identity `T - T* = 2 i T* T`
//!   reads `D conj(N) + D* N + D* D = 0` for `D = (d I + i K2) adj(c) - N I`.

/// A Gaussian integer `re + im i`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gi {
    pub re: i64,
    pub im: i64,
}

impl Gi {
    pub const fn new(re: i64, im: i64) -> Self {
        Gi { re, im }
    }
    pub const fn int(n: i64) -> Self {
        Gi { re: n, im: 0 }
    }
    pub fn add(self, o: Gi) -> Gi {
        Gi::new(self.re + o.re, self.im + o.im)
    }
    pub fn sub(self, o: Gi) -> Gi {
        Gi::new(self.re - o.re, self.im - o.im)
    }
    pub fn mul(self, o: Gi) -> Gi {
        Gi::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    }
    pub fn conj(self) -> Gi {
        Gi::new(self.re, -self.im)
    }
    pub fn norm(self) -> i64 {
        self.re * self.re + self.im * self.im
    }
}

pub const I: Gi = Gi::new(0, 1);
pub const MINUS_I: Gi = Gi::new(0, -1);

/// `[[a, b], [c, d]]` over `Z[i]`.
pub type M2 = [[Gi; 2]; 2];

pub fn scalar(k: Gi) -> M2 {
    [[k, Gi::int(0)], [Gi::int(0), k]]
}

pub fn add(x: &M2, y: &M2) -> M2 {
    let mut r = *x;
    for i in 0..2 {
        for j in 0..2 {
            r[i][j] = x[i][j].add(y[i][j]);
        }
    }
    r
}

pub fn sub(x: &M2, y: &M2) -> M2 {
    let mut r = *x;
    for i in 0..2 {
        for j in 0..2 {
            r[i][j] = x[i][j].sub(y[i][j]);
        }
    }
    r
}

pub fn smul(k: Gi, x: &M2) -> M2 {
    let mut r = *x;
    for row in r.iter_mut() {
        for e in row.iter_mut() {
            *e = k.mul(*e);
        }
    }
    r
}

pub fn mul(x: &M2, y: &M2) -> M2 {
    let mut r = scalar(Gi::int(0));
    for i in 0..2 {
        for j in 0..2 {
            r[i][j] = x[i][0].mul(y[0][j]).add(x[i][1].mul(y[1][j]));
        }
    }
    r
}

/// Conjugate transpose.
pub fn star(x: &M2) -> M2 {
    [[x[0][0].conj(), x[1][0].conj()], [x[0][1].conj(), x[1][1].conj()]]
}

pub fn det(x: &M2) -> Gi {
    x[0][0].mul(x[1][1]).sub(x[0][1].mul(x[1][0]))
}

/// `adj(x) x = x adj(x) = det(x) I`.
pub fn adj(x: &M2) -> M2 {
    let z = Gi::int(0);
    [[x[1][1], z.sub(x[0][1])], [z.sub(x[1][0]), x[0][0]]]
}

pub fn self_adjoint(h: &M2) -> bool {
    star(h) == *h
}

/// `a = d I - i H`, `b = d I + i H`.
pub fn halves(h: &M2, d: i64) -> (M2, M2) {
    let ih = smul(I, h);
    (sub(&scalar(Gi::int(d)), &ih), add(&scalar(Gi::int(d)), &ih))
}

/// Euler step times `d`: `W = d I - i H`.
pub fn euler(h: &M2, d: i64) -> M2 {
    halves(h, d).0
}

/// Cayley step as `(numerator, denominator)`: `U = adj(b) a / det(b)`.
pub fn cayley(h: &M2, d: i64) -> (M2, Gi) {
    let (a, b) = halves(h, d);
    (mul(&adj(&b), &a), det(&b))
}

/// `U* U = I` and `U U* = I` for `U = num / den`.
pub fn unitary(num: &M2, den: Gi) -> bool {
    let n = scalar(Gi::int(den.norm()));
    mul(&star(num), num) == n && mul(num, &star(num)) == n
}

/// `U* H U = H` for `U = num / den`.
pub fn keeps(num: &M2, den: Gi, h: &M2) -> bool {
    mul(&mul(&star(num), h), num) == smul(Gi::int(den.norm()), h)
}

/// `U(tau) U(-tau) = I`: the step at `-tau` is the Cayley step of `-H`.
pub fn reverses(h: &M2, d: i64) -> bool {
    let (u, du) = cayley(h, d);
    let (v, dv) = cayley(&smul(Gi::int(-1), h), d);
    mul(&u, &v) == scalar(du.mul(dv))
}

/// The S-matrix `S = (d I + i K) adj(c) / N`, `c = d I - i K`, `N = det(c)`.
pub fn smatrix(k: &M2, d: i64) -> (M2, Gi) {
    let (c, e) = halves(k, d);
    (mul(&e, &adj(&c)), det(&c))
}

/// `T - T* = 2 i T* T` for `2 i T = S - I`, as `D conj(N) + D* N + D* D = 0`, `D = N (S - I)`.
pub fn smatrix_identity(k: &M2, d: i64) -> bool {
    let (s, n) = smatrix(k, d);
    let dd = sub(&s, &scalar(n));
    let lhs = add(&add(&smul(n.conj(), &dd), &smul(n, &star(&dd))), &mul(&star(&dd), &dd));
    lhs == scalar(Gi::int(0))
}

/// The fixture `H2 = 2 H = 3 Z + 4 X` for `H = (3/2) Z + 2 X`.
pub fn h2() -> M2 {
    [[Gi::int(3), Gi::int(4)], [Gi::int(4), Gi::int(-3)]]
}

/// Ten times the projectors of `H2`: `10 P+- = 5 I +- H2`.
pub fn projectors10() -> (M2, M2) {
    let five = scalar(Gi::int(5));
    (add(&five, &h2()), sub(&five, &h2()))
}

/// Spectral form `sum_l (-i)^(2 l s) P_l` for eigenvalues `l = +-5/2` at `s = num/den`, when
/// every `2 l s = +-5 num/den` is whole; returns ten times the propagator.
pub fn spectral10(num: i64, den: i64) -> Option<M2> {
    if (5 * num) % den != 0 {
        return None;
    }
    let e = 5 * num / den;
    let pow = |k: i64| -> Gi {
        let mut r = Gi::int(1);
        for _ in 0..k.rem_euclid(4) {
            r = r.mul(MINUS_I);
        }
        r
    };
    let (pp, pm) = projectors10();
    Some(add(&smul(pow(e), &pp), &smul(pow(-e), &pm)))
}

/// Every self-adjoint 2 x 2 matrix over `Z[i]` with entries in `-r..=r`.
pub fn self_adjoint_box(r: i64) -> Vec<M2> {
    let mut out = Vec::new();
    for a in -r..=r {
        for d in -r..=r {
            for br in -r..=r {
                for bi in -r..=r {
                    let b = Gi::new(br, bi);
                    out.push([[Gi::int(a), b], [b.conj(), Gi::int(d)]]);
                }
            }
        }
    }
    out
}
