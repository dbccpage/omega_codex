//! The per-case presentations of the classical-action wave checks and the case runner.
//!
//! Source: the cases of dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py
//! (sections 2 and 3, and checks 3b), from Lohmiller and Slotine, "On computing quantum waves
//! exactly from classical action", Proc. R. Soc. A 482: 20250413 (2026),
//! doi:10.1098/rspa.2025.0413, Lemma 3.1, Theorem 3.2 and the examples that follow them.
//! Version read: the published article as recorded in dag/derivations/evidence/classical_action_wave.
//! Case names are the Python names.
//!
//! Each case presents a function by generators, a derivation table and rewrite relations
//! (admission E-PRES). A case reports "zero" only when the normal form is literally zero.
//! A [`CaseDraft`] is plain data; [`CaseDraft::build`] validates it and returns a [`CaseSpec`]
//! whose fields are private. [`run_case`] always builds first, so no verdict is computed for a
//! presentation that failed validation; such a row carries the typed error instead.
//!
//! Every case carries a rational point that satisfies every rewrite rule of the case. The point
//! need not lie on the intended function (for point_source_1d it has q = 1/2 at t = 1, and the
//! oscillator point is the degenerate sin = 1, cos = 0, q = 1 because no rational point has
//! q^-2 = sin, sin^2 + cos^2 = 1 and cos != 0). For a case that expects a nonzero Schroedinger
//! residual, the unreduced residual is evaluated exactly at that point and found nonzero.
//!
//! Witness points of the four cases that expect a nonzero Schroedinger residual. Each point lies
//! on the intended function (the generators take the values of the function there), and the
//! unreduced doubled residual S/E has there the exact real value (imaginary part zero):
//! * gaussian_ensemble_at_rest, x = t = 0, G = 1, sigma = m = hbar = 1: S/E = -1/2.
//! * gaussian_ensemble_fixed_momentum, x = t = 0, G = 1, p = sigma = m = hbar = 1: S/E = -1/2.
//! * stationary_outgoing_radial_2d, x = 1, y = 0, r = 1, q = r^(-1/2) = 1, p = m = hbar = 1: S/E = 1/4.
//! * constant_start_classical_evolution, x = t = m = hbar = lambda = 1, w = 1/(1 + 3/2) = 2/5:
//!   S/E = 36/125.
//!
//! The values are asserted by tests/case_tests.rs (`witness_values_are_the_four_stated`).
//!
//! Termination of the rule sets (each case). The step limit and the work budget stop any
//! rewrite that does not end; the rule-order check rejects obvious loops only. The reasons
//! below are by hand:
//! * i^2 -> -1 (every case) lowers the exponent of `i` and introduces no generator.
//! * point_hole_3d: z^2 -> r^2 - x^2 - y^2 removes z and introduces only r, x, y, which no rule matches.
//! * oscillator: c^2 -> 1 - s^2 removes c and introduces s; s -> q^-2 and s^-1 -> q^2 remove s and
//!   introduce only q. Order: c rule, then s rules.
//! * stationary_outgoing_radial_2d: r -> q^-2 and r^-1 -> q^2 remove r; y^2 -> q^-4 - x^2 removes y.
//!   Right sides contain only q and x, which no rule matches.
//! * constant_start: x t^2 w -> (2m/(3 lambda)) (1 - w) lowers the degree in x, t and w together; the
//!   right side has no x and no t, so the rule cannot match it.
//! * all other cases have only i^2 -> -1.

use crate::laurent::{json_safe, rat, Poly, Verdict};
use crate::wave::{residuals, Presentation, PresentationError, ValidatedPresentation};
use num_rational::BigRational;
use num_traits::Zero;

pub use crate::wave::Assignment;

fn g(name: &str) -> Poly {
    Poly::gen(name, 1)
}

fn gp(name: &str, e: i64) -> Poly {
    Poly::gen(name, e)
}

/// An assignment from (name, numerator, denominator) triples. Error: ZeroDenominator.
pub fn point(items: &[(&str, i64, i64)]) -> Result<Assignment, PresentationError> {
    let mut out = Assignment::new();
    for (k, n, d) in items {
        out.insert(k.to_string(), rat(*n, *d)?);
    }
    Ok(out)
}

/// The kind of a zero test, as carried by an output row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The normal form is the empty sum.
    Zero,
    /// The normal form is not empty.
    NotReducedToZero,
    /// The step limit was reached.
    Undecided,
    /// An exponent overflowed (or an input was poisoned).
    Overflow,
    /// The term limit was exceeded.
    ResourceLimit,
}

impl Kind {
    /// The kind of a verdict.
    pub fn of(v: &Verdict) -> Kind {
        match v {
            Verdict::Zero => Kind::Zero,
            Verdict::NotReducedToZero(_) => Kind::NotReducedToZero,
            Verdict::Undecided => Kind::Undecided,
            Verdict::Overflow => Kind::Overflow,
            Verdict::ResourceLimit => Kind::ResourceLimit,
        }
    }

    /// The name printed in a row.
    pub fn name(self) -> &'static str {
        match self {
            Kind::Zero => "Zero",
            Kind::NotReducedToZero => "NotReducedToZero",
            Kind::Undecided => "Undecided",
            Kind::Overflow => "Overflow",
            Kind::ResourceLimit => "ResourceLimit",
        }
    }

    /// True for the kinds that are not a verdict (step limit, overflow, term limit).
    pub fn is_failure(self) -> bool {
        matches!(self, Kind::Undecided | Kind::Overflow | Kind::ResourceLimit)
    }

    /// The combined kind of several tests: the first failure kind, else Zero when all are
    /// Zero, else NotReducedToZero.
    pub fn combine(kinds: &[Kind]) -> Kind {
        if let Some(k) = kinds.iter().find(|k| k.is_failure()) {
            return *k;
        }
        if kinds.iter().all(|k| *k == Kind::Zero) {
            Kind::Zero
        } else {
            Kind::NotReducedToZero
        }
    }
}

/// A case as plain data. Nothing here is trusted until [`CaseDraft::build`] succeeds.
#[derive(Clone, Debug)]
pub struct CaseDraft {
    /// The Python check name.
    pub name: &'static str,
    /// Derivations and relations.
    pub pres: Presentation,
    /// Amplitude.
    pub a: Poly,
    /// Action field.
    pub phi: Poly,
    /// Potential.
    pub v: Poly,
    /// Whether the Python expects the Schroedinger residual to vanish.
    pub expect_schrodinger: bool,
    /// A point satisfying every rewrite rule (see the module note).
    pub point: Assignment,
}

impl CaseDraft {
    /// Validate the draft (see `Presentation::build`) and return the validated case.
    pub fn build(&self) -> Result<CaseSpec, PresentationError> {
        let pres = self
            .pres
            .clone()
            .build(&[("a", &self.a), ("phi", &self.phi), ("v", &self.v)], &self.point)?;
        Ok(CaseSpec {
            name: self.name,
            pres,
            a: self.a.clone(),
            phi: self.phi.clone(),
            v: self.v.clone(),
            expect_schrodinger: self.expect_schrodinger,
            point: self.point.clone(),
        })
    }
}

/// A validated case: only [`CaseDraft::build`] makes one.
#[derive(Clone, Debug)]
pub struct CaseSpec {
    name: &'static str,
    pres: ValidatedPresentation,
    a: Poly,
    phi: Poly,
    v: Poly,
    expect_schrodinger: bool,
    point: Assignment,
}

impl CaseSpec {
    /// The Python check name.
    pub fn name(&self) -> &'static str {
        self.name
    }

    /// The validated presentation.
    pub fn pres(&self) -> &ValidatedPresentation {
        &self.pres
    }

    /// The amplitude.
    pub fn a(&self) -> &Poly {
        &self.a
    }

    /// The action field.
    pub fn phi(&self) -> &Poly {
        &self.phi
    }

    /// The potential.
    pub fn v(&self) -> &Poly {
        &self.v
    }

    /// The point.
    pub fn point(&self) -> &Assignment {
        &self.point
    }

    /// A copy as plain data, for editing and building again.
    pub fn to_draft(&self) -> CaseDraft {
        CaseDraft {
            name: self.name,
            pres: self.pres.to_draft(),
            a: self.a.clone(),
            phi: self.phi.clone(),
            v: self.v.clone(),
            expect_schrodinger: self.expect_schrodinger,
            point: self.point.clone(),
        }
    }
}

/// One output row. `hj`, `continuity` and `schrodinger` carry the meaning of the Python
/// record: the residual reduces to zero. The two rows that are not a single residual test
/// (constant_start_residual_closed_form and branch_residuals_cancel) leave `schrodinger`
/// empty and report their own named flag in `other`. `kinds` carries the exact kind of every
/// zero test (Zero, NotReducedToZero, Undecided, Overflow, ResourceLimit); `refused` is the
/// typed error when validation refused the presentation, in which case no test was run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseReport {
    /// Check name.
    pub check: String,
    /// Hamilton-Jacobi residual reduces to zero.
    pub hj: bool,
    /// Continuity residual reduces to zero.
    pub continuity: bool,
    /// `S/E` reduces to zero (`None` for the two rows that report `other` instead).
    pub schrodinger: Option<bool>,
    /// Row-specific flag: ("closed_form_identity", ...) or ("branch_sum_and_s4_zero", ...).
    pub other: Option<(&'static str, bool)>,
    /// The kind of each zero test, by name.
    pub kinds: Vec<(&'static str, Kind)>,
    /// The typed validation error, when no test was run.
    pub refused: Option<PresentationError>,
    /// `hj && continuity && (schrodinger == expected)`, and, when a nonzero residual is
    /// expected, the point shows the unreduced residual is nonzero; false when refused or when
    /// any test was Undecided, Overflow or ResourceLimit.
    pub passed: bool,
    /// Exact value reported by a case (only the closed-form case).
    pub value: Option<BigRational>,
}

impl CaseReport {
    /// One JSON object, printed with exact text only.
    pub fn to_json(&self) -> String {
        let mut s = format!(
            "{{\"check\": \"{}\", \"hj\": {}, \"continuity\": {}",
            json_safe(&self.check), self.hj, self.continuity
        );
        if let Some(v) = self.schrodinger {
            s.push_str(&format!(", \"schrodinger\": {}", v));
        }
        if let Some((name, v)) = &self.other {
            s.push_str(&format!(", \"{}\": {}", name, v));
        }
        if !self.kinds.is_empty() {
            let parts: Vec<String> = self.kinds.iter().map(|(n, k)| format!("\"{}\": \"{}\"", n, k.name())).collect();
            s.push_str(&format!(", \"kinds\": {{{}}}", parts.join(", ")));
        }
        if let Some(e) = &self.refused {
            s.push_str(&format!(", \"refused\": \"{}\"", e.describe()));
        }
        s.push_str(&format!(", \"passed\": {}", self.passed));
        if let Some(v) = &self.value {
            s.push_str(&format!(", \"value\": \"{}/{}\"", v.numer(), v.denom()));
        }
        s.push('}');
        s
    }
}

fn refused(name: &str, e: PresentationError) -> CaseReport {
    CaseReport {
        check: name.to_string(),
        hj: false,
        continuity: false,
        schrodinger: None,
        other: None,
        kinds: Vec::new(),
        refused: Some(e),
        passed: false,
        value: None,
    }
}

/// True when every kind is Zero.
fn all_zero(kinds: &[Kind]) -> bool {
    kinds.iter().all(|k| *k == Kind::Zero)
}

fn any_failure(kinds: &[Kind]) -> bool {
    kinds.iter().any(|k| k.is_failure())
}

/// True when the polynomial evaluates at the point to exactly (re, im).
fn eval_equals(p: &Poly, at: &Assignment, re: &BigRational, im: &BigRational) -> bool {
    matches!(p.eval_complex(at), Ok((a, b)) if a == *re && b == *im)
}

fn nonzero_at(point: &Assignment, s_over_e: &Poly) -> bool {
    matches!(s_over_e.eval_complex(point), Ok((re, im)) if !(re.is_zero() && im.is_zero()))
}

/// Run one case: build (validate) first, then compute the three residuals and their kinds.
pub fn run_case(draft: &CaseDraft) -> CaseReport {
    match draft.build() {
        Ok(spec) => run_spec(&spec),
        Err(e) => refused(draft.name, e),
    }
}

/// Run a validated case.
pub fn run_spec(spec: &CaseSpec) -> CaseReport {
    let r = match residuals(&spec.pres, &spec.a, &spec.phi, &spec.v) {
        Ok(r) => r,
        Err(e) => return refused(spec.name, e),
    };
    let kh = Kind::of(&spec.pres.decide(&r.hj));
    let kc = Kind::of(&spec.pres.decide(&r.continuity));
    let ks = Kind::of(&spec.pres.decide(&r.schrodinger_over_e));
    let (hj, continuity, schrodinger) = (kh == Kind::Zero, kc == Kind::Zero, ks == Kind::Zero);
    let failure = any_failure(&[kh, kc, ks]);
    let sch_ok = if spec.expect_schrodinger {
        schrodinger
    } else {
        !schrodinger && nonzero_at(&spec.point, &r.schrodinger_over_e)
    };
    CaseReport {
        check: spec.name.to_string(),
        hj,
        continuity,
        schrodinger: Some(schrodinger),
        other: None,
        kinds: vec![("hj", kh), ("continuity", kc), ("schrodinger", ks)],
        refused: None,
        passed: !failure && hj && continuity && sch_ok,
        value: None,
    }
}

/// point_source_1d: a = t^(-1/2), phi = m x^2/(2t), V = 0. Generator q = t^(-1/2),
/// D_t q = -q^3/2, so t^-1 = q^2.
pub fn point_source_1d() -> Result<CaseDraft, PresentationError> {
    let mut pres = Presentation::new(&["x"])?;
    pres.declare("q", &[("t", gp("q", 3).frac(-1, 2))])?;
    pres.constants(&["m", "hbar"])?;
    Ok(CaseDraft {
        name: "point_source_1d",
        pres,
        a: g("q"),
        phi: g("m").mul(&gp("x", 2)).mul(&gp("q", 2)).frac(1, 2),
        v: Poly::zero(),
        expect_schrodinger: true,
        point: point(&[("x", 2, 1), ("t", 1, 1), ("q", 1, 2), ("m", 1, 1), ("hbar", 1, 1)])?,
    })
}

/// point_hole_3d: a = 1/r, phi = p r - p^2 t/(2m), V = 0, r^2 = x^2 + y^2 + z^2.
/// D_c r = c r^-1; relation z^2 -> r^2 - x^2 - y^2.
pub fn point_hole_3d() -> Result<CaseDraft, PresentationError> {
    let mut pres = Presentation::new(&["x", "y", "z"])?.with_time_generator();
    let entries: Vec<(&str, Poly)> = ["x", "y", "z"].iter().map(|c| (*c, g(c).mul(&gp("r", -1)))).collect();
    pres.declare("r", &entries)?;
    pres.constants(&["p", "m", "hbar"])?;
    pres.add_rule(&[("z", 2)], gp("r", 2).sub(&gp("x", 2)).sub(&gp("y", 2)))?;
    Ok(CaseDraft {
        name: "point_hole_3d",
        pres,
        a: gp("r", -1),
        phi: g("p").mul(&g("r")).sub(&gp("p", 2).mul(&g("t")).mul(&gp("m", -1)).frac(1, 2)),
        v: Poly::zero(),
        expect_schrodinger: true,
        point: point(&[
            ("x", 1, 1),
            ("y", 2, 1),
            ("z", 2, 1),
            ("r", 3, 1),
            ("t", 1, 1),
            ("p", 1, 1),
            ("m", 1, 1),
            ("hbar", 1, 1),
        ])?,
    })
}

fn momentum_phase() -> Poly {
    g("p").mul(&g("x")).sub(&gp("p", 2).mul(&g("t")).mul(&gp("m", -1)).frac(1, 2))
}

/// constant_amplitude_1d: a = 1, phi = p x - p^2 t/(2m), V = 0.
pub fn constant_amplitude_1d() -> Result<CaseDraft, PresentationError> {
    let mut pres = Presentation::new(&["x"])?.with_time_generator();
    pres.constants(&["p", "m", "hbar"])?;
    Ok(CaseDraft {
        name: "constant_amplitude_1d",
        pres,
        a: Poly::one(),
        phi: momentum_phase(),
        v: Poly::zero(),
        expect_schrodinger: true,
        point: point(&[("x", 1, 1), ("t", 1, 1), ("p", 1, 1), ("m", 1, 1), ("hbar", 1, 1)])?,
    })
}

/// oscillator_point_source_1d: a = sin(w t)^(-1/2),
/// phi = m w/(2 sin w t) ((x^2 + x0^2) cos w t - 2 x x0), V = m w^2 x^2/2.
/// Generators s = sin w t, c = cos w t, q = s^(-1/2); D_t s = w c, D_t c = -w s,
/// D_t q = -(w/2) c q^3. Relations: c^2 -> 1 - s^2 (s^2 + c^2 = 1) and s -> q^-2.
pub fn oscillator_point_source_1d() -> Result<CaseDraft, PresentationError> {
    let mut pres = Presentation::new(&["x"])?;
    pres.declare("s", &[("t", g("w").mul(&g("c")))])?;
    pres.declare("c", &[("t", g("w").mul(&g("s")).neg())])?;
    pres.declare("q", &[("t", g("w").mul(&g("c")).mul(&gp("q", 3)).frac(-1, 2))])?;
    pres.constants(&["w", "x0", "m", "hbar"])?;
    pres.add_rule(&[("c", 2)], Poly::one().sub(&gp("s", 2)))?;
    pres.add_rule(&[("s", 1)], gp("q", -2))?;
    pres.add_rule(&[("s", -1)], gp("q", 2))?;
    let brace = gp("x", 2).add(&gp("x0", 2)).mul(&g("c")).sub(&g("x").mul(&g("x0")).frac(2, 1));
    Ok(CaseDraft {
        name: "oscillator_point_source_1d",
        pres,
        a: g("q"),
        phi: g("m").mul(&g("w")).mul(&gp("q", 2)).mul(&brace).frac(1, 2),
        v: g("m").mul(&gp("w", 2)).mul(&gp("x", 2)).frac(1, 2),
        expect_schrodinger: true,
        point: point(&[
            ("x", 1, 1),
            ("t", 1, 1),
            ("x0", 2, 1),
            ("q", 1, 1),
            ("s", 1, 1),
            ("c", 0, 1),
            ("w", 1, 1),
            ("m", 1, 1),
            ("hbar", 1, 1),
        ])?,
    })
}

/// gaussian_ensemble_at_rest: a = G = exp(-x^2/(4 sigma^2)), phi = 0, V = 0.
/// D_x G = -(x/(2 sigma^2)) G.
pub fn gaussian_ensemble_at_rest() -> Result<CaseDraft, PresentationError> {
    let mut pres = Presentation::new(&["x"])?;
    pres.declare("G", &[("x", g("x").mul(&gp("sigma", -2)).mul(&g("G")).frac(-1, 2))])?;
    pres.constants(&["sigma", "m", "hbar"])?;
    Ok(CaseDraft {
        name: "gaussian_ensemble_at_rest",
        pres,
        a: g("G"),
        phi: Poly::zero(),
        v: Poly::zero(),
        expect_schrodinger: false,
        point: point(&[("x", 0, 1), ("t", 0, 1), ("G", 1, 1), ("sigma", 1, 1), ("hbar", 1, 1), ("m", 1, 1)])?,
    })
}

/// gaussian_ensemble_fixed_momentum: a = G = exp(-(x - p t/m)^2/(4 sigma^2)),
/// phi = p x - p^2 t/(2m), V = 0. With u = x - p t/m: D_x G = -(u/(2 sigma^2)) G and
/// D_t G = (p/m)(u/(2 sigma^2)) G.
pub fn gaussian_ensemble_fixed_momentum() -> Result<CaseDraft, PresentationError> {
    let mut pres = Presentation::new(&["x"])?.with_time_generator();
    let u = g("x").sub(&g("p").mul(&g("t")).mul(&gp("m", -1)));
    let common = u.mul(&gp("sigma", -2)).mul(&g("G")).frac(1, 2);
    pres.declare("G", &[("x", common.neg()), ("t", g("p").mul(&gp("m", -1)).mul(&common))])?;
    pres.constants(&["p", "sigma", "m", "hbar"])?;
    Ok(CaseDraft {
        name: "gaussian_ensemble_fixed_momentum",
        pres,
        a: g("G"),
        phi: momentum_phase(),
        v: Poly::zero(),
        expect_schrodinger: false,
        point: point(&[
            ("x", 0, 1),
            ("t", 0, 1),
            ("G", 1, 1),
            ("p", 1, 1),
            ("sigma", 1, 1),
            ("hbar", 1, 1),
            ("m", 1, 1),
        ])?,
    })
}

/// stationary_outgoing_radial_2d: a = r^(-1/2), phi = p r - p^2 t/(2m), V = 0, in two
/// coordinates. Generators r (D_c r = c r^-1) and q = r^(-1/2) (D_c q = -(c/2) q^5).
/// Relations: r -> q^-2, r^-1 -> q^2, y^2 -> q^-4 - x^2 (r^2 = x^2 + y^2).
pub fn stationary_outgoing_radial_2d() -> Result<CaseDraft, PresentationError> {
    let mut pres = Presentation::new(&["x", "y"])?.with_time_generator();
    let r_entries: Vec<(&str, Poly)> = ["x", "y"].iter().map(|c| (*c, g(c).mul(&gp("r", -1)))).collect();
    let q_entries: Vec<(&str, Poly)> =
        ["x", "y"].iter().map(|c| (*c, g(c).mul(&gp("q", 5)).frac(-1, 2))).collect();
    pres.declare("r", &r_entries)?;
    pres.declare("q", &q_entries)?;
    pres.constants(&["p", "m", "hbar"])?;
    pres.add_rule(&[("r", 1)], gp("q", -2))?;
    pres.add_rule(&[("r", -1)], gp("q", 2))?;
    pres.add_rule(&[("y", 2)], gp("q", -4).sub(&gp("x", 2)))?;
    Ok(CaseDraft {
        name: "stationary_outgoing_radial_2d",
        pres,
        a: g("q"),
        phi: g("p").mul(&g("r")).sub(&gp("p", 2).mul(&g("t")).mul(&gp("m", -1)).frac(1, 2)),
        v: Poly::zero(),
        expect_schrodinger: false,
        point: point(&[
            ("x", 1, 1),
            ("y", 0, 1),
            ("t", 0, 1),
            ("r", 1, 1),
            ("q", 1, 1),
            ("p", 1, 1),
            ("hbar", 1, 1),
            ("m", 1, 1),
        ])?,
    })
}

/// free_kernel_2d: a = 1/t, phi = m (x^2 + y^2)/(2t), V = 0 (t > 0).
pub fn free_kernel_2d() -> Result<CaseDraft, PresentationError> {
    let mut pres = Presentation::new(&["x", "y"])?.with_time_generator();
    pres.constants(&["m", "hbar"])?;
    Ok(CaseDraft {
        name: "free_kernel_2d",
        pres,
        a: gp("t", -1),
        phi: g("m").mul(&gp("x", 2).add(&gp("y", 2))).mul(&gp("t", -1)).frac(1, 2),
        v: Poly::zero(),
        expect_schrodinger: true,
        point: point(&[("x", 1, 1), ("y", 2, 1), ("t", 1, 1), ("m", 1, 1), ("hbar", 1, 1)])?,
    })
}

/// cubic_potential_exact_branch_2d: a = 1, phi = lambda (x^3 - 3 x y^2),
/// V = -9 lambda^2 (x^2 + y^2)^2/(2m).
pub fn cubic_potential_exact_branch_2d() -> Result<CaseDraft, PresentationError> {
    let mut pres = Presentation::new(&["x", "y"])?.with_time_generator();
    pres.constants(&["lam", "m", "hbar"])?;
    Ok(CaseDraft {
        name: "cubic_potential_exact_branch_2d",
        pres,
        a: Poly::one(),
        phi: g("lam").mul(&gp("x", 3).sub(&g("x").mul(&gp("y", 2)).frac(3, 1))),
        v: gp("lam", 2).mul(&gp("m", -1)).mul(&gp("x", 2).add(&gp("y", 2)).pow(2)).frac(-9, 2),
        expect_schrodinger: true,
        point: point(&[("x", 1, 1), ("y", 2, 1), ("t", 1, 1), ("lam", 1, 1), ("m", 1, 1), ("hbar", 1, 1)])?,
    })
}

/// The rate c = 3 lambda/(2m) of the constant-start evolution.
pub fn constant_start_rate() -> Poly {
    g("lam").mul(&gp("m", -1)).frac(3, 2)
}

fn constant_start_presentation() -> Result<Presentation, PresentationError> {
    let mut pres = Presentation::new(&["x"])?.with_time_generator();
    let c = constant_start_rate();
    // w = 1/(1 + c x t^2): D_x w = -c t^2 w^2, D_t w = -2 c x t w^2.
    pres.declare(
        "w",
        &[
            ("x", c.mul(&gp("t", 2)).mul(&gp("w", 2)).neg()),
            ("t", c.mul(&g("x")).mul(&g("t")).mul(&gp("w", 2)).frac(-2, 1)),
        ],
    )?;
    pres.constants(&["lam", "m", "hbar"])?;
    // w (1 + c x t^2) = 1, i.e. x t^2 w -> (1 - w)/c with 1/c = 2 m/(3 lambda).
    let c_inv = g("m").mul(&gp("lam", -1)).frac(2, 3);
    pres.add_rule(&[("x", 1), ("t", 2), ("w", 1)], c_inv.mul(&Poly::one().sub(&g("w"))))?;
    Ok(pres)
}

/// constant_start_classical_evolution: a = 1/(1 + c x t^2), c = 3 lambda/(2m),
/// phi = lambda t x^3, V = -lambda x^3 - 9 lambda^2 t^2 x^4/(2m).
pub fn constant_start_classical_evolution() -> Result<CaseDraft, PresentationError> {
    Ok(CaseDraft {
        name: "constant_start_classical_evolution",
        pres: constant_start_presentation()?,
        a: g("w"),
        phi: g("lam").mul(&g("t")).mul(&gp("x", 3)),
        v: g("lam").mul(&gp("x", 3)).neg().sub(
            &gp("lam", 2).mul(&gp("t", 2)).mul(&gp("x", 4)).mul(&gp("m", -1)).frac(9, 2),
        ),
        expect_schrodinger: false,
        point: constant_start_point()?,
    })
}

/// The point x = t = m = hbar = lambda = 1, with w = 1/(1 + c) = 2/5 for c = 3/2.
pub fn constant_start_point() -> Result<Assignment, PresentationError> {
    point(&[("x", 1, 1), ("t", 1, 1), ("m", 1, 1), ("hbar", 1, 1), ("lam", 1, 1), ("w", 2, 5)])
}

/// The closed form hbar^2 c^2 t^4 / (m (1 + c x t^2)^3) as a polynomial in w.
pub fn constant_start_closed_form() -> Poly {
    let c = constant_start_rate();
    gp("hbar", 2).mul(&c.mul(&c)).mul(&gp("t", 4)).mul(&gp("m", -1)).mul(&gp("w", 3))
}

fn constant_start_relation() -> Poly {
    g("w")
        .mul(&Poly::one().add(&constant_start_rate().mul(&g("x")).mul(&gp("t", 2))))
        .sub(&Poly::one())
}

/// The values of x at which the start conditions of the closed-form row are checked.
const START_X_VALUES: [(i64, i64); 4] = [(7, 3), (0, 1), (-2, 1), (1, 5)];

/// The exact checks of the closed-form row that are evaluations at points: the value at the
/// reported point (when the relation holds there) and a = 1, phi = 0 at t = 0 (when the
/// relation holds there with the w used), at each x in [`START_X_VALUES`], with every other
/// generator at its value in the case point.
fn closed_form_point_checks(spec: &CaseSpec, half: &Poly) -> Result<(Option<BigRational>, bool), PresentationError> {
    let zero = BigRational::zero();
    let one = BigRational::from(num_bigint::BigInt::from(1));
    let at = constant_start_point()?;
    let case_point = spec.point().clone();
    let relation = constant_start_relation();
    let value = match half.eval_complex(&at) {
        Ok((re, im)) if im.is_zero() && eval_equals(&relation, &at, &zero, &zero) => Some(re),
        _ => None,
    };
    let mut at_zero = true;
    for (n, d) in START_X_VALUES {
        let mut start = case_point.clone();
        start.insert("t".to_string(), zero.clone());
        start.insert("w".to_string(), one.clone());
        start.insert("x".to_string(), rat(n, d)?);
        at_zero = at_zero
            && eval_equals(&relation, &start, &zero, &zero)
            && eval_equals(spec.a(), &start, &one, &zero)
            && eval_equals(spec.phi(), &start, &zero, &zero);
    }
    Ok((value, at_zero))
}

/// constant_start_residual_closed_form with the closed form supplied (the mutation campaign
/// passes a changed one). Checks, exactly: (S/E)/2 - closed form reduces to zero; the value at
/// the point x = t = m = hbar = lambda = 1 is an exact fraction (18/125); a = 1 and phi = 0 at
/// t = 0 (where w = 1), at x = 7/3, 0, -2 and 1/5.
pub fn constant_start_closed_form_row(closed: &Poly) -> CaseReport {
    match constant_start_classical_evolution() {
        Ok(d) => constant_start_closed_form_row_for(&d, closed),
        Err(e) => refused("constant_start_residual_closed_form", e),
    }
}

/// The closed-form row for a given draft of the constant-start case (the tests pass a draft
/// whose start values are wrong) and a given closed form. Its start conditions are evaluated
/// with the generators of the draft's own point.
pub fn constant_start_closed_form_row_for(draft: &CaseDraft, closed: &Poly) -> CaseReport {
    let name = "constant_start_residual_closed_form";
    let spec = match draft.build() {
        Ok(s) => s,
        Err(e) => return refused(name, e),
    };
    let r = match residuals(spec.pres(), spec.a(), spec.phi(), spec.v()) {
        Ok(r) => r,
        Err(e) => return refused(name, e),
    };
    let half = r.schrodinger_over_e.frac(1, 2);
    let kh = Kind::of(&spec.pres().decide(&r.hj));
    let kc = Kind::of(&spec.pres().decide(&r.continuity));
    let ki = Kind::of(&spec.pres().decide(&half.sub(closed)));
    let (value, at_zero) = match closed_form_point_checks(&spec, &half) {
        Ok(x) => x,
        Err(e) => return refused(name, e),
    };
    let expected = rat(18, 125).ok();
    let kinds = [kh, kc, ki];
    CaseReport {
        check: name.to_string(),
        hj: kh == Kind::Zero,
        continuity: kc == Kind::Zero,
        schrodinger: None,
        other: Some(("closed_form_identity", ki == Kind::Zero)),
        kinds: vec![("hj", kh), ("continuity", kc), ("closed_form_identity", ki)],
        refused: None,
        passed: all_zero(&kinds) && value.is_some() && value == expected && at_zero,
        value,
    }
}

/// constant_start_residual_closed_form (the closed form of the Python record).
pub fn constant_start_residual_closed_form() -> CaseReport {
    constant_start_closed_form_row(&constant_start_closed_form())
}

/// The branch presentation: generators c = cos x, s = sin x; D_x c = -s, D_x s = c; no relation
/// beyond i^2 = -1 (s^2 + c^2 = 1 is not used by this case).
pub fn branch_presentation() -> Result<Presentation, PresentationError> {
    let mut pres = Presentation::new(&["x"])?;
    pres.declare("c", &[("x", g("s").neg())])?;
    pres.declare("s", &[("x", g("c"))])?;
    pres.constants(&["m", "hbar"])?;
    Ok(pres)
}

/// The three validated branch presentations (a = 2 + cos x, 2 - cos x, 4; phi = V = 0).
fn branch_residuals() -> Result<(ValidatedPresentation, [crate::wave::Residuals; 3]), PresentationError> {
    let pres = branch_presentation()?;
    let zero = Poly::zero();
    let [f0, f1, f2] = [Poly::int(2).add(&g("c")), Poly::int(2).sub(&g("c")), Poly::int(4)];
    let w = point(&[("x", 0, 1), ("t", 0, 1), ("c", 1, 1), ("s", 0, 1), ("hbar", 1, 1), ("m", 1, 1)])?;
    let vp = pres.clone().build(&[("a", &f0), ("phi", &zero), ("v", &zero)], &w)?;
    for f in [&f0, &f1, &f2] {
        pres.clone().build(&[("a", f), ("phi", &zero), ("v", &zero)], &w)?;
    }
    let r0 = residuals(&vp, &f0, &zero, &zero)?;
    let r1 = residuals(&vp, &f1, &zero, &zero)?;
    let r2 = residuals(&vp, &f2, &zero, &zero)?;
    Ok((vp, [r0, r1, r2]))
}

/// branch_residuals_cancel: H and C vanish for each branch, S[2 + cos x] and S[2 - cos x]
/// are nonzero (witness x = 0), S[4] = 0 and the two branch residuals add to zero.
pub fn branch_residuals_cancel() -> CaseReport {
    let name = "branch_residuals_cancel";
    let (vp, [r1, r2, r12]) = match branch_residuals() {
        Ok(x) => x,
        Err(e) => return refused(name, e),
    };
    let kh = Kind::combine(&[Kind::of(&vp.decide(&r1.hj)), Kind::of(&vp.decide(&r2.hj))]);
    let kc = Kind::combine(&[Kind::of(&vp.decide(&r1.continuity)), Kind::of(&vp.decide(&r2.continuity))]);
    let ks = Kind::combine(&[
        Kind::of(&vp.decide(&r1.schrodinger_over_e.add(&r2.schrodinger_over_e))),
        Kind::of(&vp.decide(&r12.schrodinger_over_e)),
    ]);
    let nonzero = match point(&[("x", 0, 1), ("t", 0, 1), ("c", 1, 1), ("s", 0, 1), ("hbar", 1, 1), ("m", 1, 1)]) {
        Ok(w) => nonzero_at(&w, &r1.schrodinger_over_e) && nonzero_at(&w, &r2.schrodinger_over_e),
        Err(e) => return refused(name, e),
    };
    CaseReport {
        check: name.to_string(),
        hj: kh == Kind::Zero,
        continuity: kc == Kind::Zero,
        schrodinger: None,
        other: Some(("branch_sum_and_s4_zero", ks == Kind::Zero)),
        kinds: vec![("hj", kh), ("continuity", kc), ("branch_sum_and_s4", ks)],
        refused: None,
        passed: all_zero(&[kh, kc, ks]) && nonzero,
        value: None,
    }
}

/// The ten cases that are a single (a, phi, V) triple.
pub fn triple_cases() -> Result<Vec<CaseDraft>, PresentationError> {
    Ok(vec![
        point_source_1d()?,
        point_hole_3d()?,
        constant_amplitude_1d()?,
        oscillator_point_source_1d()?,
        gaussian_ensemble_at_rest()?,
        gaussian_ensemble_fixed_momentum()?,
        stationary_outgoing_radial_2d()?,
        free_kernel_2d()?,
        cubic_potential_exact_branch_2d()?,
        constant_start_classical_evolution()?,
    ])
}

type Builder = fn() -> Result<CaseDraft, PresentationError>;

/// All twelve rows, in the order of the Python record. A builder that fails gives a refused row.
pub fn all_reports() -> Vec<CaseReport> {
    let builders: [(&str, Builder); 10] = [
        ("point_source_1d", point_source_1d),
        ("point_hole_3d", point_hole_3d),
        ("constant_amplitude_1d", constant_amplitude_1d),
        ("oscillator_point_source_1d", oscillator_point_source_1d),
        ("gaussian_ensemble_at_rest", gaussian_ensemble_at_rest),
        ("gaussian_ensemble_fixed_momentum", gaussian_ensemble_fixed_momentum),
        ("stationary_outgoing_radial_2d", stationary_outgoing_radial_2d),
        ("free_kernel_2d", free_kernel_2d),
        ("cubic_potential_exact_branch_2d", cubic_potential_exact_branch_2d),
        ("constant_start_classical_evolution", constant_start_classical_evolution),
    ];
    let mut rows: Vec<CaseReport> = builders
        .iter()
        .map(|(name, b)| match b() {
            Ok(d) => run_case(&d),
            Err(e) => refused(name, e),
        })
        .collect();
    rows.push(constant_start_residual_closed_form());
    rows.push(branch_residuals_cancel());
    rows
}
