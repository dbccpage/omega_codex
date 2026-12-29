//! Tests of the discretization defect check (`checks_g03::ftc_defect`), FINITE_COMPUTATION
//! at the stated bounds. Besides the expected counts, the check is run against broken
//! variants of its own operations; each broken variant must make it fail, or the check
//! would not carry the content it claims.
//!
//! Against the Python original (tests/test_check_ftc_python_slices.py): only the
//! DiscretizationDefect class is here. The IntervalCalculus and Neville classes test
//! check_ftc_interval_calculus, check_ftc_neville_extrapolation and ftc_rational_intervals,
//! which are not in this crate. Assertions about a binary-approximation or bool argument,
//! an anonymous integrand, a keyword argument, and attribute assignment are not carried:
//! the types here do not admit those calls, and the fields of a carrier are private.

use checks_g03::ftc_defect::*;
use num_traits::{Signed, Zero};

fn iv(lo: Rat, hi: Rat) -> Interval {
    Interval::new(lo, hi).unwrap()
}

fn int(n: i64) -> Rat {
    f(n, 1)
}

fn trap(p: &PolynomialIntegral, n: i64, m2: i64) -> Carrier {
    trapezoid(p, n, &int(m2)).unwrap()
}

fn named(ident: &str, name: &str, spacing: Rat, value: Interval, order: i64, constant: i64) -> Result<Carrier, DefectError> {
    Carrier::new(ident, name, spacing, value, order, int(constant), None)
}

fn refusal(r: Result<Refined, DefectError>) -> String {
    r.expect_err("the refinement was accepted").0
}

/// The intersection of the two enclosures with no check of observables.
fn blind_intersection(coarse: &Carrier, fine: &Carrier) -> Result<Refined, DefectError> {
    if coarse.spacing() <= fine.spacing() || coarse.order() != fine.order() {
        return Err(DefectError("shape".into()));
    }
    if !coarse.enclosure().intersects(fine.enclosure()) {
        return Err(DefectError("disjoint".into()));
    }
    Ok(Refined::new(coarse.enclosure().intersect(fine.enclosure())?, coarse, fine))
}

#[test]
fn passes() {
    let res = run_checks();
    assert!(res.ok, "{:?}", res.mismatches);
    assert_eq!(res.counts.len(), EXPECTED.len());
}

#[test]
fn tight_x_squared() {
    let c = trap(&x2(), 8, 2);
    assert_eq!(c.value().lo() - f(1, 3), f(1, 384));
    assert_eq!(c.enclosure().lo(), &f(1, 3));
}

#[test]
fn wrong_constant_breaks_check() {
    let ops = Ops { trapezoid: Box::new(|p, n, m2| trapezoid(p, n, &(m2 / int(4)))), ..Ops::default() };
    assert!(!run_checks_with(&ops).ok);
}

#[test]
fn hull_refinement_is_caught() {
    let hull = |coarse: &Carrier, fine: &Carrier| {
        refine(coarse, fine)?;
        let (a, b) = (coarse.enclosure(), fine.enclosure());
        Ok(Refined::new(iv(a.lo().min(b.lo()).clone(), a.hi().max(b.hi()).clone()), coarse, fine))
    };
    assert!(!run_checks_with(&Ops { refine: Box::new(hull), ..Ops::default() }).ok);
}

#[test]
fn refinement_refuses_different_observables() {
    // both carriers are valid for their own values (0 and 2); their enclosures meet in {1}
    let a = named("A", "value_zero", f(1, 2), iv(f(-1, 2), f(1, 2)), 1, 1).unwrap();
    let b = named("B", "value_two", f(1, 4), iv(f(5, 4), f(11, 4)), 1, 1).unwrap();
    assert!(a.enclosure().contains(&int(0)) && b.enclosure().contains(&int(2)));
    assert_eq!(a.enclosure().intersect(b.enclosure()).unwrap(), Interval::point(int(1)));
    assert!(refusal(refine(&a, &b)).contains("different observables"));
    assert!(named("C", "", f(1, 2), Interval::point(int(0)), 1, 1).is_err());
}

#[test]
fn different_integrands_are_different_observables() {
    // both enclosures are valid; their intersection [1/3, 7/16] misses 1/4
    let (a, b) = (trap(&x2(), 1, 2), trap(&x3(), 2, 6));
    assert!(a.enclosure().contains(&f(1, 3)) && b.enclosure().contains(&f(1, 4)));
    assert_eq!(a.enclosure().intersect(b.enclosure()).unwrap(), iv(f(1, 3), f(7, 16)));
    assert_ne!(a.observable(), b.observable());
    assert!(refusal(refine(&a, &b)).contains("different observables"));
    // the identity is the polynomial, not a label: equal polynomials are one observable
    let same = PolynomialIntegral::from_ints(&[0, 0, 1, 0]).unwrap();
    assert_eq!(same, x2());
    assert_eq!(refine(&trap(&same, 1, 2), &trap(&x2(), 2, 2)).unwrap().enclosure(), trap(&x2(), 2, 2).enclosure());
    assert_eq!(x2().exact_value(), f(1, 3));
    // the zero polynomial is not an observable
    for bad in [&[][..], &[0, 0]] {
        assert!(PolynomialIntegral::from_ints(bad).is_err());
    }
}

#[test]
fn a_carrier_assembled_unchecked_is_caught_by_rederivation() {
    let retarget = |c: &Carrier| {
        let mut parts = c.parts();
        parts.observable = Observable::Polynomial(x3());
        Carrier::from_parts_unchecked(parts)
    };
    // an x^2 carrier at N = 2 retargeted to x^3 differs from the x^3 computation its inputs
    // record (3/8 against 5/16)
    let g = retarget(&trap(&x2(), 2, 6));
    assert!(refusal(refine(&trap(&x3(), 1, 6), &g)).contains("differs from the computation"));
    // at N = 1 both rules give 1/2, so the retargeted carrier equals trapezoid(X3, 1, 2);
    // M2 = 2 is then refuted for x^3 (f''(1) = 6)
    let h = retarget(&trap(&x2(), 1, 2));
    assert!(refusal(refine(&h, &trap(&x3(), 2, 6))).contains("declaration is false"));
    let mut parts = trap(&x2(), 4, 2).parts();
    parts.inputs = Some(trapezoid_inputs(4, &int(2), "oracle"));
    assert!(refusal(refine(&trap(&x2(), 2, 2), &Carrier::from_parts_unchecked(parts))).contains("unknown m2_source"));
    // the untouched carrier is still what the solver makes
    assert_eq!(trap(&x2(), 1, 2), trap(&x2(), 1, 2));
}

#[test]
fn certified_m2_bound() {
    // M2 = sum_{j>=2} j (j - 1) |c_j| bounds |f''| on [0, 1]
    assert_eq!([x2(), x3(), x4()].map(|p| p.m2_bound()), [int(2), int(6), int(12)]);
    let mixed = x3_minus_x2();
    assert_eq!(mixed.m2_bound(), int(8));
    assert_eq!(mixed.exact_value(), f(-1, 12));
    let odd = PolynomialIntegral::new(&[f(1, 3), int(-2), f(5, 7), int(-1), f(1, 2)]).unwrap();
    for i in 0..257 {
        let x = f(i, 256);
        for p in [&x2(), &x3(), &x4(), &mixed, &odd] {
            assert!(p.second_derivative(&x).abs() <= p.m2_bound());
        }
    }
    for n in 1..65 {
        let c = trapezoid_certified(&mixed, n).unwrap();
        assert!(c.enclosure().contains(&f(-1, 12)));
        assert_eq!(c.inputs().unwrap()[2].1, InputValue::Text("certified".into()));
    }
    let chain: Vec<Carrier> = (0..7).map(|k| trapezoid_certified(&x4(), 1 << k).unwrap()).collect();
    for (c, d) in chain.iter().zip(&chain[1..]) {
        let r = refine(c, d).unwrap();
        assert!(r.enclosure().contains(&f(1, 5)));
        assert_eq!(r.evidence(), Evidence::Certified);
    }
}

#[test]
fn certified_label_cannot_be_manufactured() {
    // x^2 with M2 = 0 marked certified would enclose only 11/32 at N = 4, missing 1/3; it is
    // refused before any carrier exists
    assert_eq!(trapezoid_value(&x2(), 4), f(11, 32));
    let err = trapezoid_with_source(&x2(), 4, &Rat::zero(), "certified").unwrap_err();
    assert!(err.0.contains("certified_m2_mismatch"));
    let by_hand = Carrier::new(
        "trapezoid_N4",
        &x2(),
        f(1, 4),
        Interval::point(f(11, 32)),
        2,
        Rat::zero(),
        Some(trapezoid_inputs(4, &Rat::zero(), "certified")),
    );
    assert!(by_hand.unwrap_err().0.contains("certified_m2_mismatch"));
    assert!(trapezoid_with_source(&x2(), 4, &int(2), "trust_me").is_err());
    assert_eq!(trapezoid_certified(&x2(), 4).unwrap().evidence(), Evidence::Certified);
    assert_eq!(trap(&x2(), 4, 2).evidence(), Evidence::Declared);
    // a status set behind the constructor is refused by refine
    let mut parts = trap(&x2(), 4, 2).parts();
    parts.evidence = Evidence::Certified;
    assert!(refusal(refine(&trap(&x2(), 2, 2), &Carrier::from_parts_unchecked(parts))).contains("recorded evidence"));
}

#[test]
fn handmade_carrier_refinement_is_conditional() {
    // a hand-made carrier is DECLARED; refining with it is never CERTIFIED
    let a = trapezoid_certified(&x2(), 1).unwrap();
    let half = Interval::point(f(1, 2));
    let b = Carrier::new("fabricated", &x2(), f(1, 2), half.clone(), 2, Rat::zero(), None).unwrap();
    assert_eq!((a.evidence(), b.evidence()), (Evidence::Certified, Evidence::Declared));
    let r = refine(&a, &b).unwrap();
    assert_eq!(r.enclosure(), &half); // misses 1/3: the declaration is false
    assert_eq!(r.evidence(), Evidence::Declared);
    assert_eq!(r.conditions(), ["fabricated: declared constant C = 0 bounds the defect"]);
    let both = refine(&trapezoid_certified(&x2(), 1).unwrap(), &trapezoid_certified(&x2(), 2).unwrap()).unwrap();
    assert_eq!(both.evidence(), Evidence::Certified);
    assert!(both.conditions().is_empty());
    assert!(both.enclosure().contains(&f(1, 3)));
    let mixed = refine(&trap(&x2(), 1, 2), &trapezoid_certified(&x2(), 2).unwrap()).unwrap();
    assert_eq!((mixed.evidence(), mixed.conditions().len()), (Evidence::Declared, 1));
}

#[test]
fn refuted_declared_m2_is_refused_by_refine() {
    assert!(refusal(refine(&trap(&x2(), 1, 1), &trap(&x2(), 2, 1))).contains("declaration is false"));
}

#[test]
fn trapezoid_input_contract() {
    for (n, m2) in [(0, 2), (-1, 2), (4, -1)] {
        assert!(trapezoid(&x2(), n, &int(m2)).is_err(), "n={n} m2={m2}");
    }
    assert_eq!(trapezoid(&x2(), 4, &f(1, 10)).unwrap().constant(), &f(1, 120));
    assert!(!trap(&x2(), 4, 2).constant().is_negative());
}

#[test]
fn a_refine_that_admits_any_two_trapezoids_is_caught() {
    // a refine that compared labels instead of the specification would still pass the names
    // test; the check must notice a refine that accepts two integrands
    let admits_any_trapezoid = |coarse: &Carrier, fine: &Carrier| match (coarse.observable(), fine.observable()) {
        (Observable::Polynomial(_), Observable::Polynomial(_)) => blind_intersection(coarse, fine),
        _ => refine(coarse, fine),
    };
    assert!(!run_checks_with(&Ops { refine: Box::new(admits_any_trapezoid), ..Ops::default() }).ok);
}

#[test]
fn refinement_ignoring_observables_is_caught() {
    assert!(!run_checks_with(&Ops { refine: Box::new(blind_intersection), ..Ops::default() }).ok);
}
