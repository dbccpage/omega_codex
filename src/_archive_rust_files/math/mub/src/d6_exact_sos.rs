
use num_rational::BigRational;
use num_traits::Zero;

use crate::native::exact::d6_exact_curvature_cochain::{ExactVec, D};
use crate::native::exact::mub6_cyclotomic_enclosure::{
    cyc24_real_imag_enclosure, sqrt_enclosure, SqrtBox,
};
use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::rational::ri;

pub type Form = [[Cyc24; D]; D];

pub fn curvature_form(e: &ExactVec) -> Form {
    let sixth = Cyc24::rat(ri(1) / ri(6));
    std::array::from_fn(|j| {
        std::array::from_fn(|k| {
            let mut a = e[j].mul(&e[k].conj());
            if j == k {
                a = a.sub(&sixth);
            }
            a
        })
    })
}

pub fn quad_form(a: &Form, v: &ExactVec) -> Cyc24 {
    let mut acc = Cyc24::zero();
    for j in 0..D {
        for k in 0..D {
            acc = acc.add(&v[j].conj().mul(&a[j][k]).mul(&v[k]));
        }
    }
    acc
}

pub fn obstruction_value(forms: &[Form], v: &ExactVec) -> Cyc24 {
    let mut acc = Cyc24::zero();
    for a in forms {
        let q = quad_form(a, v);
        acc = acc.add(&q.mul(&q));
    }
    acc
}

pub fn canonical_forms() -> Vec<Form> {
    crate::native::exact::d6_exact_curvature_cochain::canonical_triple_exact()
        .iter()
        .map(curvature_form)
        .collect()
}

fn sqrtbox_prec(iters: u32) -> SqrtBox {
    SqrtBox {
        sqrt2: sqrt_enclosure(2, iters),
        sqrt3: sqrt_enclosure(3, iters),
        sqrt6: sqrt_enclosure(6, iters),
    }
}

pub fn real_sign_cyc24(z: &Cyc24) -> i32 {
    if z.is_zero() {
        return 0;
    }
    for &iters in &[60u32, 120, 240, 480, 960] {
        let sb = sqrtbox_prec(iters);
        let (re, _im) = cyc24_real_imag_enclosure(z, &sb);
        if re.lo() > &BigRational::zero() {
            return 1;
        }
        if re.hi() < &BigRational::zero() {
            return -1;
        }
    }
    0
}

fn zero_pivot_off_diagonal_clean(a: &[Vec<Cyc24>], k: usize, n: usize) -> bool {
    for i in (k + 1)..n {
        if !a[k][i].is_zero() || !a[i][k].is_zero() {
            return false;
        }
    }
    true
}

fn schur_update_cyc24(a: &mut [Vec<Cyc24>], k: usize, n: usize, pinv: &Cyc24) {
    for i in (k + 1)..n {
        if a[i][k].is_zero() {
            continue;
        }
        let factor = a[i][k].mul(pinv);
        for j in k..n {
            let delta = factor.mul(&a[k][j]);
            a[i][j] = a[i][j].sub(&delta);
        }
    }
}

pub fn is_psd_cyc24(m: &[Vec<Cyc24>]) -> bool {
    let n = m.len();
    if m.iter().any(|row| row.len() != n) {
        return false;
    }
    if (0..n).any(|i| (0..=i).any(|j| m[i][j] != m[j][i].conj())) {
        return false;
    }
    let mut a: Vec<Vec<Cyc24>> = m.to_vec();
    for k in 0..n {
        let pivot = a[k][k].clone();
        if pivot.is_zero() {
            if !zero_pivot_off_diagonal_clean(&a, k, n) {
                return false;
            }
            continue;
        }
        if real_sign_cyc24(&pivot) != 1 {
            return false;
        }
        let pinv = pivot.inv();
        schur_update_cyc24(&mut a, k, n, &pinv);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::exact::d6_exact_curvature_cochain::{abs_sq, canonical_triple_exact, inner};
    use linear_algebra::exact_ldlt::is_psd_rational;

    use engine_number_theory::rational::rq;

    #[test]
    fn cyclotomic_psd_rejects_non_hermitian_inputs() {
        let triangular = vec![
            vec![Cyc24::one(), Cyc24::from_int(3)],
            vec![Cyc24::zero(), Cyc24::one()],
        ];
        assert!(!is_psd_cyc24(&triangular));
        assert!(!is_psd_cyc24(&[vec![Cyc24::one().add(&Cyc24::zeta24(6))]]));
    }

    fn mat(rows: &[&[(i64, i64)]]) -> Vec<Vec<BigRational>> {
        rows.iter()
            .map(|r| r.iter().map(|&(n, d)| rq(n, d)).collect())
            .collect()
    }

    #[test]
    fn psd_accepts_identity_and_positive_definite() {
        let id = mat(&[&[(1, 1), (0, 1)], &[(0, 1), (1, 1)]]);
        assert!(is_psd_rational(&id));
        let pd = mat(&[&[(2, 1), (1, 1)], &[(1, 1), (2, 1)]]);
        assert!(is_psd_rational(&pd));
    }

    #[test]
    fn psd_rejects_indefinite_and_negative() {
        let indef = mat(&[&[(0, 1), (1, 1)], &[(1, 1), (0, 1)]]);
        assert!(!is_psd_rational(&indef));
        let indef2 = mat(&[&[(1, 1), (2, 1)], &[(2, 1), (1, 1)]]);
        assert!(!is_psd_rational(&indef2));
        let neg = mat(&[&[(-1, 1), (0, 1)], &[(0, 1), (1, 1)]]);
        assert!(!is_psd_rational(&neg));
    }

    #[test]
    fn psd_accepts_rank_deficient_psd() {
        let rank1 = mat(&[&[(1, 1), (1, 1)], &[(1, 1), (1, 1)]]);
        assert!(is_psd_rational(&rank1));
        let d3 = mat(&[
            &[(1, 1), (0, 1), (0, 1)],
            &[(0, 1), (0, 1), (0, 1)],
            &[(0, 1), (0, 1), (1, 1)],
        ]);
        assert!(is_psd_rational(&d3));
    }

    #[test]
    fn curvature_form_reproduces_cochain_omega_on_unit_vectors() {
        let t0 = canonical_triple_exact();
        let sixth = Cyc24::rat(ri(1) / ri(6));
        for idx in 0..D {
            let mut v: ExactVec = std::array::from_fn(|_| Cyc24::zero());
            v[idx] = Cyc24::rat(ri(1));
            for e in &t0 {
                let a = curvature_form(e);
                let viaform = quad_form(&a, &v);
                let viacochain = abs_sq(&inner(e, &v)).sub(&sixth);
                assert_eq!(viaform, viacochain, "v† A v == |<e,v>|² − 1/6 on unit v");
            }
        }
    }

    #[test]
    fn curvature_form_reproduces_cochain_omega_on_complex_vectors() {
        let t0 = canonical_triple_exact();
        let v: ExactVec = std::array::from_fn(|k| Cyc24::zeta24(5 * k as i32 + 1));
        let norm_sq = v.iter().fold(Cyc24::zero(), |acc, z| acc.add(&abs_sq(z)));
        let target = norm_sq.mul(&Cyc24::rat(ri(1) / ri(6)));
        for e in &t0 {
            let viaform = quad_form(&curvature_form(e), &v);
            let viacochain = abs_sq(&inner(e, &v)).sub(&target);
            assert_eq!(viaform, viacochain, "v† A v == |<e,v>|² − ‖v‖²/6 on complex v");
        }
    }

    #[test]
    fn obstruction_is_zero_only_at_mu_vectors_sample() {
        let forms = canonical_forms();
        let mut v: ExactVec = std::array::from_fn(|_| Cyc24::zero());
        v[0] = Cyc24::rat(ri(1));
        let p = obstruction_value(&forms, &v);
        assert!(
            !p.is_zero(),
            "e_0 is not MU to T0, so the obstruction is strictly positive"
        );
        assert_eq!(forms.len(), 18);
    }

    fn cr(n: i64, d: i64) -> Cyc24 {
        Cyc24::rat(rq(n, d))
    }

    fn cyc_mat(rows: Vec<Vec<Cyc24>>) -> Vec<Vec<Cyc24>> {
        rows
    }

    #[test]
    fn real_sign_cyc24_resolves_known_values() {
        use engine_number_theory::cyclotomic::Cyc24;
        let s2 = Cyc24::sqrt2();
        assert_eq!(real_sign_cyc24(&Cyc24::zero()), 0);
        assert_eq!(real_sign_cyc24(&s2), 1);
        assert_eq!(real_sign_cyc24(&s2.sub(&cr(7, 5))), 1);
        assert_eq!(real_sign_cyc24(&s2.sub(&cr(3, 2))), -1);
    }

    #[test]
    fn psd_cyc24_agrees_with_rational_on_rational_matrices() {
        assert!(is_psd_cyc24(&cyc_mat(vec![
            vec![cr(2, 1), cr(1, 1)],
            vec![cr(1, 1), cr(2, 1)]
        ])));
        assert!(!is_psd_cyc24(&cyc_mat(vec![
            vec![cr(0, 1), cr(1, 1)],
            vec![cr(1, 1), cr(0, 1)]
        ])));
        assert!(is_psd_cyc24(&cyc_mat(vec![
            vec![cr(1, 1), cr(1, 1)],
            vec![cr(1, 1), cr(1, 1)]
        ])));
        assert!(!is_psd_cyc24(&cyc_mat(vec![
            vec![cr(1, 1)],
            vec![cr(1, 1), cr(1, 1)]
        ])));
    }

    #[test]
    fn psd_cyc24_handles_irrational_entries() {
        use engine_number_theory::cyclotomic::Cyc24;
        let s2 = Cyc24::sqrt2();
        assert!(is_psd_cyc24(&cyc_mat(vec![
            vec![cr(2, 1), s2.clone()],
            vec![s2.clone(), cr(2, 1)],
        ])));
        assert!(!is_psd_cyc24(&cyc_mat(vec![
            vec![cr(1, 1), s2.clone()],
            vec![s2.clone(), cr(1, 1)],
        ])));
        assert!(is_psd_cyc24(&cyc_mat(vec![
            vec![cr(2, 1), s2.clone()],
            vec![s2.clone(), cr(1, 1)],
        ])));
    }

    #[test]
    fn curvature_form_is_indefinite_through_the_verifier() {
        for e in canonical_triple_exact() {
            let a = curvature_form(&e);
            let m: Vec<Vec<Cyc24>> = (0..D)
                .map(|j| (0..D).map(|k| a[j][k].clone()).collect())
                .collect();
            assert!(!is_psd_cyc24(&m), "each curvature form is indefinite");
        }
    }
}

pub mod d6_exact_sos_gram {

    use num_rational::BigRational;

    use crate::native::exact::d6_exact_curvature_cochain::{ExactVec, D};
    use crate::native::exact::d6_exact_sos::canonical_forms;
    use engine_number_theory::cyclotomic::Cyc24;
    use engine_number_theory::rational::ri;

    pub fn monomials() -> Vec<(usize, usize)> {
        let mut m = Vec::new();
        for j in 0..D {
            for k in j..D {
                m.push((j, k));
            }
        }
        m
    }

    pub fn mon_index(j: usize, k: usize) -> usize {
        let (a, b) = if j <= k { (j, k) } else { (k, j) };
        (0..a).map(|i| D - i).sum::<usize>() + (b - a)
    }

    fn accumulate_form_pair_into_gram(
        g: &mut [Vec<Cyc24>],
        a: &crate::native::exact::d6_exact_sos::Form,
        p: usize,
        q: usize,
    ) {
        for r in 0..D {
            let ma = mon_index(p, r);
            for s in 0..D {
                let mb = mon_index(q, s);
                let coeff = a[p][q].mul(&a[r][s]);
                g[ma][mb] = g[ma][mb].add(&coeff);
            }
        }
    }

    pub fn obstruction_gram() -> Vec<Vec<Cyc24>> {
        let forms = canonical_forms();
        let n = monomials().len();
        let mut g = vec![vec![Cyc24::zero(); n]; n];
        for a in &forms {
            for p in 0..D {
                for q in 0..D {
                    accumulate_form_pair_into_gram(&mut g, a, p, q);
                }
            }
        }
        g
    }

    pub fn norm4_gram() -> Vec<Vec<Cyc24>> {
        let n = monomials().len();
        let mut g = vec![vec![Cyc24::zero(); n]; n];
        let one = Cyc24::rat(ri(1));
        for p in 0..D {
            for r in 0..D {
                let idx = mon_index(p, r);
                g[idx][idx] = g[idx][idx].add(&one);
            }
        }
        g
    }

    pub fn eval_gram(g: &[Vec<Cyc24>], v: &ExactVec) -> Cyc24 {
        let mons = monomials();
        let mvec: Vec<Cyc24> = mons.iter().map(|&(j, k)| v[j].mul(&v[k])).collect();
        let mvec_conj: Vec<Cyc24> = mvec.iter().map(|m| m.conj()).collect();
        let mut acc = Cyc24::zero();
        for a in 0..mvec.len() {
            for b in 0..mvec.len() {
                acc = acc.add(&mvec_conj[a].mul(&g[a][b]).mul(&mvec[b]));
            }
        }
        acc
    }

    pub fn gram_minus_c_norm4(
        g_p: &[Vec<Cyc24>],
        g4: &[Vec<Cyc24>],
        c: &BigRational,
    ) -> Vec<Vec<Cyc24>> {
        let cc = Cyc24::rat(c.clone());
        g_p.iter()
            .zip(g4.iter())
            .map(|(rp, r4)| {
                rp.iter()
                    .zip(r4.iter())
                    .map(|(xp, x4)| xp.sub(&cc.mul(x4)))
                    .collect()
            })
            .collect()
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::native::exact::d6_exact_curvature_cochain::{canonical_triple_exact, norm_sq};
        use crate::native::exact::d6_exact_sos::{is_psd_cyc24, obstruction_value};

        use engine_number_theory::rational::rq;

        fn sample_vecs() -> Vec<ExactVec> {
            let mut out = Vec::new();
            for idx in 0..D {
                let mut v: ExactVec = std::array::from_fn(|_| Cyc24::zero());
                v[idx] = Cyc24::rat(ri(1));
                out.push(v);
            }
            let mut v1: ExactVec = std::array::from_fn(|_| Cyc24::zero());
            v1[0] = Cyc24::rat(rq(1, 2));
            v1[1] = Cyc24::rat(rq(1, 3));
            v1[3] = Cyc24::rat(rq(-2, 5));
            out.push(v1);
            let mut v2: ExactVec = std::array::from_fn(|_| Cyc24::zero());
            v2[0] = Cyc24::rat(rq(1, 2));
            v2[2] = Cyc24::zeta24(2).mul(&Cyc24::rat(rq(1, 3)));
            v2[4] = Cyc24::rat(rq(1, 4));
            out.push(v2);
            out
        }

        #[test]
        fn mon_index_matches_monomial_order_without_underflow() {
            let mons = monomials();
            for (idx, &(j, k)) in mons.iter().enumerate() {
                assert_eq!(mon_index(j, k), idx);
                assert_eq!(mon_index(k, j), idx);
            }
            assert_eq!(mon_index(0, 0), 0);
            assert_eq!(mon_index(0, D - 1), D - 1);
        }

        #[test]
        #[allow(non_snake_case)]
        fn obstruction_gram_reproduces_P() {
            let forms = canonical_forms();
            let g = obstruction_gram();
            for v in sample_vecs() {
                assert_eq!(
                    eval_gram(&g, &v),
                    obstruction_value(&forms, &v),
                    "m† G_P m = P(v)"
                );
            }
        }

        #[test]
        fn norm4_gram_reproduces_norm_squared_squared() {
            let g4 = norm4_gram();
            for v in sample_vecs() {
                let ns = norm_sq(&v);
                assert_eq!(eval_gram(&g4, &v), ns.mul(&ns), "m† G_4 m = ‖v‖⁴");
            }
        }

        #[test]
        fn obstruction_gram_is_hermitian() {
            let g = obstruction_gram();
            let n = g.len();
            for a in 0..n {
                for b in 0..n {
                    assert_eq!(g[a][b], g[b][a].conj(), "G_P Hermitian");
                }
            }
        }

        #[test]
        fn bare_gram_psd_margin_experiment() {
            let g_p = obstruction_gram();
            let g4 = norm4_gram();
            let psd_at = |c: BigRational| is_psd_cyc24(&gram_minus_c_norm4(&g_p, &g4, &c));
            for (num, den) in [
                (0i64, 1i64),
                (1, 1000),
                (1, 100),
                (1, 40),
                (1, 20),
                (1, 10),
                (1, 1),
            ] {
                let res = psd_at(rq(num, den));
                eprintln!("BARE_GRAM_PSD c={num}/{den}: {res}");
            }
            assert!(
                !psd_at(rq(0, 1)),
                "forced holomorphic Gram of P is not PSD (PSD-SOS gap)"
            );
            assert!(!psd_at(rq(1, 1)), "and a fortiori not at any c > 0");
            assert_eq!(canonical_triple_exact().len(), 18);
        }
    }
}

pub mod d6_exact_sos_real {

    use std::collections::BTreeMap;

    use crate::native::exact::d6_exact_curvature_cochain::D;
    use crate::native::exact::d6_exact_sos::{canonical_forms, quad_form, Form};
    use engine_number_theory::cyclotomic::Cyc24;
    use engine_number_theory::rational::ri;

    pub const RDIM: usize = 2 * D;

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct MomentKernelTerm {
        pub row: usize,
        pub col: usize,
        pub value: Cyc24,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct MomentKernelElement {
        pub terms: Vec<MomentKernelTerm>,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RealSosAffineSpace {
        pub base_gram: Vec<Vec<Cyc24>>,
        pub norm4_gram: Vec<Vec<Cyc24>>,
        pub moment_kernel_basis: Vec<MomentKernelElement>,
    }

    pub fn real_monomials() -> Vec<(usize, usize)> {
        let mut m = Vec::new();
        for p in 0..RDIM {
            for q in p..RDIM {
                m.push((p, q));
            }
        }
        m
    }

    pub fn rmon_index(p: usize, q: usize) -> usize {
        let (a, b) = if p <= q { (p, q) } else { (q, p) };
        (0..a).map(|i| RDIM - i).sum::<usize>() + (b - a)
    }

    pub fn real_degree2_exponents() -> Vec<[u8; RDIM]> {
        real_monomials()
            .iter()
            .map(|&(p, q)| {
                let mut exp = [0u8; RDIM];
                exp[p] += 1;
                exp[q] += 1;
                exp
            })
            .collect()
    }

    pub fn real_moment_fibers() -> BTreeMap<[u8; RDIM], Vec<(usize, usize)>> {
        let exps = real_degree2_exponents();
        let mut fibers: BTreeMap<[u8; RDIM], Vec<(usize, usize)>> = BTreeMap::new();
        for a in 0..exps.len() {
            for b in a..exps.len() {
                let mut exp = [0u8; RDIM];
                for j in 0..RDIM {
                    exp[j] = exps[a][j] + exps[b][j];
                }
                fibers.entry(exp).or_default().push((a, b));
            }
        }
        fibers
    }

    fn symmetric_entry_weight(row: usize, col: usize) -> i64 {
        if row == col {
            1
        } else {
            2
        }
    }

    pub fn real_moment_kernel_basis() -> Vec<MomentKernelElement> {
        let mut basis = Vec::new();
        for pairs in real_moment_fibers().values() {
            let Some(&(pivot_row, pivot_col)) = pairs.first() else {
                continue;
            };
            let pivot_weight = symmetric_entry_weight(pivot_row, pivot_col);
            for &(row, col) in pairs.iter().skip(1) {
                let entry_weight = symmetric_entry_weight(row, col);
                basis.push(MomentKernelElement {
                    terms: vec![
                        MomentKernelTerm {
                            row,
                            col,
                            value: Cyc24::rat(ri(pivot_weight)),
                        },
                        MomentKernelTerm {
                            row: pivot_row,
                            col: pivot_col,
                            value: Cyc24::rat(ri(-entry_weight)),
                        },
                    ],
                });
            }
        }
        basis
    }

    fn v_of_z(z: &[Cyc24; RDIM]) -> [Cyc24; D] {
        let i = Cyc24::zeta24(6);
        std::array::from_fn(|j| z[2 * j].add(&i.mul(&z[2 * j + 1])))
    }

    fn unit(p: usize) -> [Cyc24; RDIM] {
        let mut z: [Cyc24; RDIM] = std::array::from_fn(|_| Cyc24::zero());
        z[p] = Cyc24::rat(ri(1));
        z
    }

    pub fn omega_coeff_vector(a: &Form) -> Vec<Cyc24> {
        let mons = real_monomials();
        let omega = |z: &[Cyc24; RDIM]| quad_form(a, &v_of_z(z));
        let diag: Vec<Cyc24> = (0..RDIM).map(|p| omega(&unit(p))).collect();
        mons.iter()
            .map(|&(p, q)| {
                if p == q {
                    diag[p].clone()
                } else {
                    let mut z = unit(p);
                    z[q] = Cyc24::rat(ri(1));
                    omega(&z).sub(&diag[p]).sub(&diag[q])
                }
            })
            .collect()
    }

    pub fn norm_sq_coeff() -> Vec<Cyc24> {
        let n = real_monomials().len();
        let mut d = vec![Cyc24::zero(); n];
        let one = Cyc24::rat(ri(1));
        for m in 0..RDIM {
            d[rmon_index(m, m)] = one.clone();
        }
        d
    }

    fn outer(c: &[Cyc24]) -> Vec<Vec<Cyc24>> {
        c.iter()
            .map(|ca| c.iter().map(|cb| ca.mul(cb)).collect())
            .collect()
    }

    fn add_into(acc: &mut [Vec<Cyc24>], m: &[Vec<Cyc24>]) {
        for (ra, rm) in acc.iter_mut().zip(m.iter()) {
            for (xa, xm) in ra.iter_mut().zip(rm.iter()) {
                *xa = xa.add(xm);
            }
        }
    }

    pub fn real_obstruction_gram() -> Vec<Vec<Cyc24>> {
        let n = real_monomials().len();
        let mut q = vec![vec![Cyc24::zero(); n]; n];
        for a in &canonical_forms() {
            let c = omega_coeff_vector(a);
            add_into(&mut q, &outer(&c));
        }
        q
    }

    pub fn real_norm4_gram() -> Vec<Vec<Cyc24>> {
        outer(&norm_sq_coeff())
    }

    pub fn real_monomial_values(z: &[Cyc24; RDIM]) -> Vec<Cyc24> {
        real_monomials()
            .iter()
            .map(|&(p, q)| z[p].mul(&z[q]))
            .collect()
    }

    pub fn eval_real_gram(g: &[Vec<Cyc24>], z: &[Cyc24; RDIM]) -> Cyc24 {
        let mv = real_monomial_values(z);
        let mut acc = Cyc24::zero();
        for a in 0..mv.len() {
            for b in 0..mv.len() {
                acc = acc.add(&mv[a].mul(&g[a][b]).mul(&mv[b]));
            }
        }
        acc
    }

    pub fn eval_moment_kernel_element(delta: &MomentKernelElement, z: &[Cyc24; RDIM]) -> Cyc24 {
        let mv = real_monomial_values(z);
        let two = Cyc24::rat(ri(2));
        let mut acc = Cyc24::zero();
        for term in &delta.terms {
            let contrib = term.value.mul(&mv[term.row]).mul(&mv[term.col]);
            if term.row == term.col {
                acc = acc.add(&contrib);
            } else {
                acc = acc.add(&two.mul(&contrib));
            }
        }
        acc
    }

    pub fn add_moment_kernel_scaled(
        gram: &mut [Vec<Cyc24>],
        delta: &MomentKernelElement,
        scale: &Cyc24,
    ) {
        for term in &delta.terms {
            debug_assert!(term.row <= term.col);
            let value = scale.mul(&term.value);
            gram[term.row][term.col] = gram[term.row][term.col].add(&value);
            if term.row != term.col {
                gram[term.col][term.row] = gram[term.col][term.row].add(&value);
            }
        }
    }

    pub fn real_sos_affine_space() -> RealSosAffineSpace {
        RealSosAffineSpace {
            base_gram: real_obstruction_gram(),
            norm4_gram: real_norm4_gram(),
            moment_kernel_basis: real_moment_kernel_basis(),
        }
    }

    pub fn real_gram_minus_c(
        q_p: &[Vec<Cyc24>],
        q4: &[Vec<Cyc24>],
        c: &num_rational::BigRational,
    ) -> Vec<Vec<Cyc24>> {
        let cc = Cyc24::rat(c.clone());
        q_p.iter()
            .zip(q4.iter())
            .map(|(rp, r4)| {
                rp.iter()
                    .zip(r4.iter())
                    .map(|(xp, x4)| xp.sub(&cc.mul(x4)))
                    .collect()
            })
            .collect()
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::native::exact::d6_exact_curvature_cochain::norm_sq;
        use crate::native::exact::d6_exact_sos::{is_psd_cyc24, obstruction_value};

        use engine_number_theory::rational::rq;

        fn sample_z() -> Vec<[Cyc24; RDIM]> {
            let mut out = Vec::new();
            let mut z1: [Cyc24; RDIM] = std::array::from_fn(|_| Cyc24::zero());
            z1[0] = Cyc24::rat(rq(1, 2));
            z1[3] = Cyc24::rat(rq(1, 3));
            z1[6] = Cyc24::rat(rq(-2, 5));
            z1[9] = Cyc24::rat(rq(1, 4));
            out.push(z1);
            let mut z2: [Cyc24; RDIM] = std::array::from_fn(|_| Cyc24::zero());
            z2[1] = Cyc24::rat(rq(1, 3));
            z2[4] = Cyc24::rat(rq(2, 7));
            z2[10] = Cyc24::rat(rq(-1, 2));
            out.push(z2);
            out
        }

        fn eval_coeff(c: &[Cyc24], z: &[Cyc24; RDIM]) -> Cyc24 {
            let mons = real_monomials();
            let mut acc = Cyc24::zero();
            for (a, &(p, qq)) in mons.iter().enumerate() {
                acc = acc.add(&c[a].mul(&z[p]).mul(&z[qq]));
            }
            acc
        }

        #[test]
        fn omega_coeff_vector_reproduces_omega() {
            for a in &canonical_forms() {
                let c = omega_coeff_vector(a);
                for z in sample_z() {
                    let via_c = eval_coeff(&c, &z);
                    let via_form = quad_form(a, &v_of_z(&z));
                    assert_eq!(via_c, via_form, "c_i·μ = ω_i");
                }
            }
        }

        #[test]
        #[allow(non_snake_case)]
        fn real_gram_reproduces_P_and_norm4() {
            let forms = canonical_forms();
            let q_p = real_obstruction_gram();
            let q4 = real_norm4_gram();
            for z in sample_z() {
                let v = v_of_z(&z);
                assert_eq!(
                    eval_real_gram(&q_p, &z),
                    obstruction_value(&forms, &v),
                    "μ^T Q_P μ = P"
                );
                let ns = norm_sq(&v);
                assert_eq!(eval_real_gram(&q4, &z), ns.mul(&ns), "μ^T Q_4 μ = ‖v‖⁴");
            }
        }

        #[test]
        fn moment_kernel_basis_has_expected_dimension() {
            let n = real_monomials().len();
            let symmetric_variables = n * (n + 1) / 2;
            let fibers = real_moment_fibers();
            let basis = real_moment_kernel_basis();
            assert_eq!(n, 78);
            assert_eq!(symmetric_variables, 3081);
            assert_eq!(fibers.len(), 1365);
            assert_eq!(basis.len(), symmetric_variables - fibers.len());
            assert_eq!(basis.len(), 1716);
            assert!(basis.iter().all(|delta| delta.terms.len() == 2));
        }

        #[test]
        fn moment_kernel_basis_evaluates_to_zero_on_exact_samples() {
            for delta in real_moment_kernel_basis() {
                for z in sample_z() {
                    assert_eq!(
                        eval_moment_kernel_element(&delta, &z),
                        Cyc24::zero(),
                        "moment-kernel generator evaluates to zero"
                    );
                }
            }
        }

        #[test]
        fn affine_kernel_perturbations_preserve_represented_polynomial() {
            let q_p = real_obstruction_gram();
            let mut perturbed = q_p.clone();
            let basis = real_moment_kernel_basis();
            let perturbations = [
                (0usize, Cyc24::rat(rq(1, 7))),
                (basis.len() / 2, Cyc24::rat(rq(-2, 5))),
                (basis.len() - 1, Cyc24::rat(rq(3, 11))),
            ];
            for (idx, scale) in perturbations {
                add_moment_kernel_scaled(&mut perturbed, &basis[idx], &scale);
            }
            for z in sample_z() {
                assert_eq!(
                    eval_real_gram(&q_p, &z),
                    eval_real_gram(&perturbed, &z),
                    "moment-kernel perturbation preserves the represented polynomial"
                );
            }
        }

        #[test]
        fn real_sos_affine_space_exposes_stage_a_search_surface() {
            let space = real_sos_affine_space();
            assert_eq!(space.base_gram.len(), 78);
            assert_eq!(space.norm4_gram.len(), 78);
            assert_eq!(space.moment_kernel_basis.len(), 1716);
        }

        #[test]
        fn real_obstruction_gram_is_psd_at_c0() {
            assert!(
                is_psd_cyc24(&real_obstruction_gram()),
                "Q_P is PSD (manifest SOS of P)"
            );
        }

        #[test]
        fn real_base_gram_needs_the_moment_kernel() {
            let q_p = real_obstruction_gram();
            let q4 = real_norm4_gram();
            assert!(
                is_psd_cyc24(&real_gram_minus_c(&q_p, &q4, &rq(0, 1))),
                "Q_P is PSD (manifest SOS)"
            );
            assert!(
                !is_psd_cyc24(&real_gram_minus_c(&q_p, &q4, &rq(1, 1000))),
                "Q_P − c·Q_4 fails for c>0: d ∉ range(Q_P) ⟹ moment-kernel SDP required"
            );
        }
    }
}
