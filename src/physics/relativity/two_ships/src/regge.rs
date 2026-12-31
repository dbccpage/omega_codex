//! Linearized 4D Regge backend on the Freudenthal lattice, exact.
//!
//! Each unit hypercube is cut into 24 four-simplices, one for each order of the
//! axes. An edge is a base vertex and a nonzero direction `b ∈ {0,1}⁴`; bit 0 is
//! time. Variables are changes `δs` of squared edge lengths about flat space.
//!
//! Euclidean action `I = −(1/8πG) Σ_h A_h ε_h + Σ m ℓ` (`c = 1`, spacing 1). By
//! Schläfli's identity the second variation about flat space is
//! `−(1/8πG) Σ_h ∂A_h ∂ε_h`. For this triangulation every product `∂A_h ∂ε_h` is
//! rational although areas and angles are not, so the kernel `H = Σ ∂A ∂ε` has
//! rational Laurent-polynomial entries.
//!
//! Static sources: a rest mass `m` at a site enters as `m·ℓ` on its time edges, so
//! its source is `m/2` on the time direction. On shell `I = 4πG · J†H⁺J`. For a
//! static configuration `I = E·T`, and the real-time branch phase is `−E·T/ħ`.
//! Hence `χ = −(E₁₁ − E₁₀ − E₀₁ + E₀₀)·T/ħ`, positive for attraction.
//!
//! Scope: static, linear in `G`, periodic box with the uniform mode removed. That a
//! superposed source acquires one phase per branch is a supplied term, not a result.

use crate::field::{rat, Cx, Surd, R};
use num_traits::Zero;
use std::collections::BTreeMap;

/// Laurent polynomial in the four lattice characters.
pub type Laurent = BTreeMap<[i32; 4], R>;

fn add_term(p: &mut Laurent, e: [i32; 4], c: R) {
    let v = p.entry(e).or_insert_with(R::zero);
    *v += c;
    if v.is_zero() {
        p.remove(&e);
    }
}

fn mul_add(out: &mut Laurent, a: &Laurent, b: &Laurent) {
    for (ea, ca) in a {
        for (eb, cb) in b {
            add_term(out, std::array::from_fn(|i| ea[i] + eb[i]), ca * cb);
        }
    }
}

/// Sets the time character to one: the static sector.
fn static_part(p: &Laurent) -> Laurent {
    let mut out = Laurent::new();
    for (e, c) in p {
        add_term(&mut out, [0, e[1], e[2], e[3]], c.clone());
    }
    out
}

/// `k̂² = Σ (2 − ω − ω⁻¹)` over space: minus the lattice Laplacian.
pub fn khat2() -> Laurent {
    let mut p = Laurent::new();
    add_term(&mut p, [0; 4], rat(6, 1));
    for i in 1..4 {
        for s in [1, -1] {
            let mut e = [0; 4];
            e[i] = s;
            add_term(&mut p, e, rat(-1, 1));
        }
    }
    p
}

fn permutations() -> Vec<[usize; 4]> {
    let mut out = vec![];
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                for d in 0..4 {
                    if [a, b, c, d].iter().fold(0, |m, x| m | 1 << x) == 15 {
                        out.push([a, b, c, d]);
                    }
                }
            }
        }
    }
    out
}

type V4 = [i32; 4];

fn dist2(a: &V4, b: &V4) -> i64 {
    (0..4).map(|i| i64::from(a[i] - b[i]).pow(2)).sum()
}

/// Direction index of the edge from `a` up to `b`.
fn dir(a: &V4, b: &V4) -> usize {
    (0..4).map(|i| ((b[i] - a[i]) as usize) << i).sum()
}

/// `∇λ_i · ∇λ_j` for the barycentric coordinates of a Freudenthal simplex. With
/// vertices `v₀ < … < v₄` along axes `p`, `λ_j = x_{p(j−1)} − x_{p(j)}`, ends open.
fn gradient_gram() -> [[i64; 5]; 5] {
    let grad: [[i64; 4]; 5] = std::array::from_fn(|j| {
        let mut g = [0; 4];
        if j > 0 {
            g[j - 1] += 1;
        }
        if j < 4 {
            g[j] -= 1;
        }
        g
    });
    std::array::from_fn(|i| std::array::from_fn(|j| (0..4).map(|k| grad[i][k] * grad[j][k]).sum()))
}

/// The Regge kernel `H`, 15×15, indexed by direction minus one.
pub struct Kernel {
    pub h: Vec<Vec<Laurent>>,
}

impl Default for Kernel {
    fn default() -> Self {
        Kernel::build()
    }
}

impl Kernel {
    pub fn build() -> Kernel {
        let mut h = vec![vec![Laurent::new(); 15]; 15];
        let g = gradient_gram();
        let gr = |i: usize, j: usize| rat(g[i][j], 1);
        for perm in permutations() {
            let mut v = vec![[0i32; 4]];
            for p in perm {
                let mut w = v[v.len() - 1];
                w[p] += 1;
                v.push(w);
            }
            for i in 0..5 {
                for j in i + 1..5 {
                    let hinge: Vec<usize> = (0..5).filter(|k| *k != i && *k != j).collect();
                    let e = [(hinge[0], hinge[1]), (hinge[0], hinge[2]), (hinge[1], hinge[2])];
                    let s: Vec<i64> = e.iter().map(|&(a, b)| dist2(&v[a], &v[b])).collect();
                    // 16A² by Heron, and its gradient in the squared lengths
                    let heron = 2 * (s[0] * s[1] + s[1] * s[2] + s[2] * s[0])
                        - s.iter().map(|x| x * x).sum::<i64>();
                    let grad = |m: usize| 2 * (s[(m + 1) % 3] + s[(m + 2) % 3] - s[m]);
                    for k in 0..5 {
                        for l in k + 1..5 {
                            // change of ∇λ_p·∇λ_q per unit change of s_kl
                            let dg = |p: usize, q: usize| {
                                (gr(p, k) * gr(q, l) + gr(p, l) * gr(q, k)) / rat(2, 1)
                            };
                            let dt = dg(i, j)
                                - gr(i, j) / rat(2, 1)
                                    * (dg(i, i) / gr(i, i) + dg(j, j) / gr(j, j));
                            if dt.is_zero() {
                                continue;
                            }
                            // ∂θ = dt/(2A) at volume 1/24, ∂A = grad/(32A), ∂ε = −∂θ
                            for (m, &(p, q)) in e.iter().enumerate() {
                                let c = -rat(grad(m), 4 * heron) * &dt;
                                let (row, col) = (dir(&v[p], &v[q]) - 1, dir(&v[k], &v[l]) - 1);
                                add_term(
                                    &mut h[row][col],
                                    std::array::from_fn(|x| v[k][x] - v[p][x]),
                                    c,
                                );
                            }
                        }
                    }
                }
            }
        }
        Kernel { h }
    }

    /// `H(ω)` equals its conjugate transpose, as polynomials.
    pub fn is_hermitian(&self) -> bool {
        (0..15).all(|a| {
            (0..15).all(|b| {
                let mut t = Laurent::new();
                for (e, c) in &self.h[b][a] {
                    add_term(&mut t, e.map(|x| -x), c.clone());
                }
                t == self.h[a][b]
            })
        })
    }

    fn apply(&self, x: &[Laurent], statics: bool) -> Vec<Laurent> {
        (0..15)
            .map(|r| {
                let mut out = Laurent::new();
                for (c, xc) in x.iter().enumerate() {
                    if statics {
                        mul_add(&mut out, &static_part(&self.h[r][c]), xc);
                    } else {
                        mul_add(&mut out, &self.h[r][c], xc);
                    }
                }
                out
            })
            .collect()
    }

    /// Moving a vertex along `axis` changes no deficit to first order:
    /// `δs_b = 2 b_axis (ω^b − 1)` is annihilated, for all characters.
    pub fn vertex_moves_are_null(&self) -> bool {
        (0..4).all(|axis| {
            let x: Vec<Laurent> = (1..16usize)
                .map(|b| {
                    let mut p = Laurent::new();
                    if b >> axis & 1 == 1 {
                        add_term(&mut p, std::array::from_fn(|i| (b >> i & 1) as i32), rat(2, 1));
                        add_term(&mut p, [0; 4], rat(-2, 1));
                    }
                    p
                })
                .collect();
            self.apply(&x, false).iter().all(Laurent::is_empty)
        })
    }

    /// The static weak-field metric solves the lattice equations exactly. With
    /// `δs_b = 2|b|_space − 2 b_time` at the base vertex, `H δs = k̂² e_time` as a
    /// polynomial identity, so it holds at every wave vector and every spacing.
    pub fn newtonian_identity(&self) -> bool {
        let x: Vec<Laurent> = (1..16usize)
            .map(|b| {
                let mut p = Laurent::new();
                let space = (b >> 1).count_ones() as i64;
                let c = 2 * space - 2 * (b & 1) as i64;
                if c != 0 {
                    add_term(&mut p, [0; 4], rat(c, 1));
                }
                p
            })
            .collect();
        let y = self.apply(&x, true);
        y[0] == khat2() && y[1..].iter().all(Laurent::is_empty)
    }

    fn at(&self, w: &[Cx; 4]) -> Vec<Vec<Cx>> {
        let ev = |p: &Laurent| {
            p.iter().fold(Cx::int(0), |acc, (e, c)| {
                let m = (0..4).fold(Cx::int(1), |m, i| &m * &w[i].powi(e[i]));
                &acc + &m.scale(c)
            })
        };
        self.h.iter().map(|r| r.iter().map(ev).collect()).collect()
    }

    /// Solves `H(ω) x = j`. Errs when `j` is not balanced: the kernel's null space
    /// contains the vertex moves, so only a conserved source has a solution.
    pub fn solve(&self, w: &[Cx; 4], j: &[Cx]) -> Result<Vec<Cx>, ReggeError> {
        let mut a = self.at(w);
        for (row, b) in a.iter_mut().zip(j) {
            row.push(b.clone());
        }
        let mut piv = vec![];
        for c in 0..15 {
            let r = piv.len();
            let Some(p) = (r..15).find(|&q| !a[q][c].is_zero()) else { continue };
            a.swap(r, p);
            let iv = a[r][c].inv().expect("pivot is nonzero");
            a[r] = a[r].iter().map(|x| x * &iv).collect();
            let lead = a[r].clone();
            for (q, row) in a.iter_mut().enumerate() {
                if q != r && !row[c].is_zero() {
                    let f = row[c].clone();
                    for (x, y) in row.iter_mut().zip(&lead) {
                        *x = &*x - &(&f * y);
                    }
                }
            }
            piv.push(c);
        }
        if (piv.len()..15).any(|q| !a[q][15].is_zero()) {
            return Err(ReggeError::SourceNotConserved);
        }
        let mut x = vec![Cx::int(0); 15];
        for (r, c) in piv.iter().enumerate() {
            x[*c] = a[r][15].clone();
        }
        Ok(x)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReggeError {
    /// The source has net force somewhere: a support or a counter-mass is missing.
    SourceNotConserved,
    /// Characters of this box leave `Q(√2, i)`.
    UnsupportedBox(u32),
    BadEdge,
}

pub type Site = [u32; 3];

/// Static source: rest masses at sites and tensions on spatial axis edges.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Source {
    pub masses: Vec<(Site, R)>,
    /// `(base site, axis 0..3, tension)`.
    pub tensions: Vec<(Site, usize, R)>,
}

impl Source {
    pub fn mass(site: Site, m: R) -> Source {
        Source { masses: vec![(site, m)], tensions: vec![] }
    }
    pub fn plus(&self, o: &Source) -> Source {
        let mut s = self.clone();
        s.masses.extend(o.masses.iter().cloned());
        s.tensions.extend(o.tensions.iter().cloned());
        s
    }
    /// A taut line closed around the box: balanced by itself.
    pub fn taut_line(n: u32, through: Site, axis: usize, tension: R) -> Source {
        let mut s = Source::default();
        for i in 0..n {
            let mut p = through;
            p[axis] = i;
            s.tensions.push((p, axis, tension.clone()));
        }
        s
    }
    pub fn total_mass(&self) -> R {
        self.masses.iter().fold(R::zero(), |a, (_, m)| a + m)
    }
}

/// Everything that gravitates in each branch: shared supports, and each ship's full
/// content (clock, battery, mount) when its fine hand is low or high.
pub struct Apparatus {
    pub supports: Source,
    pub alice: [Source; 2],
    pub bob: [Source; 2],
}

/// Energies of the four branches in units of `4πG` (mass² per lattice spacing).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchEnergies {
    pub e: [[R; 2]; 2],
}

impl BranchEnergies {
    /// `E₁₁ − E₁₀ − E₀₁ + E₀₀`.
    pub fn mixed(&self) -> R {
        &self.e[1][1] - &self.e[1][0] - &self.e[0][1] + &self.e[0][0]
    }
    /// Shift of one ship's transition energy when the partner goes low to high:
    /// `(Alice as probe, Bob as probe)`.
    pub fn source_probe(&self) -> (R, R) {
        let e = &self.e;
        (
            (&e[1][1] - &e[0][1]) - (&e[1][0] - &e[0][0]),
            (&e[1][1] - &e[1][0]) - (&e[0][1] - &e[0][0]),
        )
    }
}

fn characters(n: u32) -> Result<Vec<Cx>, ReggeError> {
    if !matches!(n, 2 | 4 | 8) {
        return Err(ReggeError::UnsupportedBox(n));
    }
    Ok((0..n)
        .map(|k| Cx::phase_pi(&rat(2 * i64::from(k), i64::from(n))).expect("eighth roots"))
        .collect())
}

/// On-shell static energy of one source in a periodic box of side `n`, in units of
/// `4πG`, by solving the full 15-variable system at each nonzero wave vector.
pub fn static_energy(k: &Kernel, n: u32, src: &Source) -> Result<R, ReggeError> {
    let ch = characters(n)?;
    if src.tensions.iter().any(|(_, axis, _)| *axis > 2) {
        return Err(ReggeError::BadEdge);
    }
    // the modes q and −q contribute complex conjugates, so one of each pair is solved
    let split = |m: u32| [m % n, m / n % n, m / (n * n)];
    let opposite = |m: u32| {
        let q = split(m).map(|x| (n - x) % n);
        q[0] + n * (q[1] + n * q[2])
    };
    let modes: Vec<(u32, i64)> = (1..n * n * n)
        .filter(|&m| m <= opposite(m))
        .map(|m| (m, if m == opposite(m) { 1 } else { 2 }))
        .collect();
    let one_mode = |m: u32| -> Result<Surd, ReggeError> {
        let q = split(m);
        let phase = |s: &Site| {
            let d: u32 = (0..3).map(|i| q[i] * (n - s[i] % n)).sum();
            ch[(d % n) as usize].clone()
        };
        let mut j = vec![Cx::int(0); 15];
        for (s, m) in &src.masses {
            j[0] = &j[0] + &phase(s).scale(&(m / rat(2, 1)));
        }
        for (s, axis, t) in &src.tensions {
            let b = (2usize << axis) - 1;
            j[b] = &j[b] + &phase(s).scale(&(t / rat(2, 1)));
        }
        if j.iter().all(Cx::is_zero) {
            return Ok(Surd::zero());
        }
        let w = [
            Cx::int(1),
            ch[q[0] as usize].clone(),
            ch[q[1] as usize].clone(),
            ch[q[2] as usize].clone(),
        ];
        let x = k.solve(&w, &j)?;
        Ok(j.iter().zip(&x).fold(Surd::zero(), |t, (a, b)| &t + &(&a.conj() * b).re))
    };
    let workers = std::thread::available_parallelism().map_or(1, |c| c.get().min(8));
    let part = &|list: &[(u32, i64)]| {
        list.iter().try_fold(Surd::zero(), |t, &(m, w)| {
            Ok::<Surd, ReggeError>(&t + &one_mode(m)?.scale(&rat(w, 1)))
        })
    };
    let total = std::thread::scope(|sc| {
        let handles: Vec<_> = modes
            .chunks(modes.len().div_ceil(workers))
            .map(|c| sc.spawn(move || part(c)))
            .collect();
        handles.into_iter().try_fold(Surd::zero(), |t, h| {
            Ok::<Surd, ReggeError>(&t + &h.join().expect("solver thread")?)
        })
    })?;
    let e = total.scale(&rat(1, i64::from(n).pow(3)));
    debug_assert!(e.b.is_zero(), "the Galois conjugate modes cancel the surd part");
    Ok(e.a)
}

pub fn branch_energies(k: &Kernel, n: u32, a: &Apparatus) -> Result<BranchEnergies, ReggeError> {
    let f = |i: usize, j: usize| {
        static_energy(k, n, &a.supports.plus(&a.alice[i]).plus(&a.bob[j]))
    };
    Ok(BranchEnergies { e: [[f(0, 0)?, f(0, 1)?], [f(1, 0)?, f(1, 1)?]] })
}

/// Lattice Green function `(1/n³) Σ_{q≠0} cos(q·r)/k̂²`, computed without the kernel.
pub fn green(n: u32, r: Site) -> Result<R, ReggeError> {
    let ch = characters(n)?;
    let mut t = Surd::zero();
    for m in 1..n * n * n {
        let q = [m % n, m / n % n, m / (n * n)];
        let d: u32 = (0..3).map(|i| q[i] * r[i]).sum();
        let k2 = q.iter().fold(Surd::zero(), |a, &x| {
            &a + &(&Surd::int(2) - &ch[x as usize].re.scale(&rat(2, 1)))
        });
        t = &t + &(&ch[(d % n) as usize].re * &k2.inv().expect("nonzero mode"));
    }
    let g = t.scale(&rat(1, i64::from(n).pow(3)));
    debug_assert!(g.b.is_zero());
    Ok(g.a)
}

/// Bracket of `k²/k̂²`, lattice over continuum response, for an axis wave with
/// `tan(k/2) = t`, `0 < t < 1`. From `t − t³/3 < atan t < t`.
pub fn continuum_ratio(t: &R) -> (R, R) {
    let one = rat(1, 1);
    let up = &one + t * t;
    let f = &one - t * t / rat(3, 1);
    (&f * &f * &up, up)
}
