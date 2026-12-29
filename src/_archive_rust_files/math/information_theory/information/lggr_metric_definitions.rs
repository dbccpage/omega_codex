//! LGGR I E1: exact sample rates and distinct weighted kernel error metrics.
//! Raw scalar formulas preserve signed algebra; tagged paper kernels require nonnegative inputs.
use super::lggr_cancellation::Triple;
use crate::ExactRat;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    EmptySample,
    InvalidRational,
    Arithmetic,
    ModeMismatch,
    NegativeKernelInput,
    ZeroNormalizationDenominator,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetricReport {
    pub size: usize,
    pub local: usize,
    pub global: usize,
    pub signed: i128,
    pub ngd: usize,
    pub pgd: usize,
    pub zdr: usize,
    pub egd: usize,
    pub lpr: ExactRat,
    pub gpr: ExactRat,
    pub mean: ExactRat,
    pub ngd_all: ExactRat,
    pub ngd_cond: Option<ExactRat>,
    pub pgd_rate: ExactRat,
    pub zdr_rate: ExactRat,
    pub egd_rate: ExactRat,
    pub absolute_pass_rate_gap: ExactRat,
}
fn arithmetic<T>(r: Result<T, &'static str>) -> Result<T, Refusal> {
    r.map_err(|_| Refusal::Arithmetic)
}
fn valid(q: ExactRat) -> Result<(), Refusal> {
    if q.den() <= 0 || ExactRat::new(q.num(), q.den()).ok() != Some(q) {
        Err(Refusal::InvalidRational)
    } else {
        Ok(())
    }
}
fn ratio(n: i128, d: usize) -> Result<ExactRat, Refusal> {
    arithmetic(ExactRat::new(
        n,
        i128::try_from(d).map_err(|_| Refusal::Arithmetic)?,
    ))
}
pub fn metrics(ts: &[Triple]) -> Result<MetricReport, Refusal> {
    if ts.is_empty() {
        return Err(Refusal::EmptySample);
    }
    let (mut local, mut global, mut ngd, mut pgd, mut zdr) =
        (0usize, 0usize, 0usize, 0usize, 0usize);
    // Classify the local/global contingency table directly, independently of Lean counters.
    for t in ts {
        let l = t.left && t.right;
        local += usize::from(l);
        global += usize::from(t.global);
        match (l, t.global) {
            (true, false) => ngd += 1,
            (false, true) => pgd += 1,
            _ => zdr += 1,
        }
    }
    let n = ts.len();
    let li = i128::try_from(local).map_err(|_| Refusal::Arithmetic)?;
    let gi = i128::try_from(global).map_err(|_| Refusal::Arithmetic)?;
    let signed = gi - li;
    let mean = ratio(signed, n)?;
    let egd = ngd + pgd;
    Ok(MetricReport {
        size: n,
        local,
        global,
        signed,
        ngd,
        pgd,
        zdr,
        egd,
        lpr: ratio(li, n)?,
        gpr: ratio(gi, n)?,
        mean,
        ngd_all: ratio(ngd as i128, n)?,
        ngd_cond: if local == 0 {
            None
        } else {
            Some(ratio(ngd as i128, local)?)
        },
        pgd_rate: ratio(pgd as i128, n)?,
        zdr_rate: ratio(zdr as i128, n)?,
        egd_rate: ratio(egd as i128, n)?,
        absolute_pass_rate_gap: arithmetic(mean.checked_abs())?,
    })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelMode {
    Action,
    ProposalCostRisk,
    Hybrid,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelValue {
    pub mode: KernelMode,
    pub mass: ExactRat,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelError {
    pub absolute: ExactRat,
    pub normalized: Option<ExactRat>,
    pub denominator: ExactRat,
}
pub const DEFAULT_EPSILON: ExactRat = ExactRat::new_reduced(1, 1_000_000_000_000);
/// Source scalar formula, with an explicit undefined value at direct+epsilon=0.
/// This algebraic entry point permits signed scalars; use checked_kernel for the paper domain.
pub fn kernel_error(
    direct: ExactRat,
    composed: ExactRat,
    epsilon: ExactRat,
) -> Result<KernelError, Refusal> {
    for q in [direct, composed, epsilon] {
        valid(q)?
    }
    let absolute = arithmetic(arithmetic(direct.checked_sub(composed))?.checked_abs())?;
    let denominator = arithmetic(direct.checked_add(epsilon))?;
    let normalized = if denominator.num() == 0 {
        None
    } else {
        Some(arithmetic(absolute.checked_div(denominator))?)
    };
    Ok(KernelError {
        absolute,
        normalized,
        denominator,
    })
}
pub fn checked_kernel(
    direct: KernelValue,
    composed: KernelValue,
    epsilon: ExactRat,
) -> Result<KernelError, Refusal> {
    if direct.mode != composed.mode {
        return Err(Refusal::ModeMismatch);
    }
    for q in [direct.mass, composed.mass, epsilon] {
        valid(q)?;
        if q.num() < 0 {
            return Err(Refusal::NegativeKernelInput);
        }
    }
    let out = kernel_error(direct.mass, composed.mass, epsilon)?;
    if out.normalized.is_none() {
        return Err(Refusal::ZeroNormalizationDenominator);
    }
    Ok(out)
}
fn scalar_values() -> [ExactRat; 7] {
    [
        ExactRat::from_int(-2),
        ExactRat::new(-1, 3).unwrap(),
        ExactRat::zero(),
        ExactRat::new(1, 3).unwrap(),
        ExactRat::one(),
        ExactRat::from_int(2),
        ExactRat::from_int(7),
    ]
}
fn eps_values() -> [ExactRat; 5] {
    [
        ExactRat::from_int(-1),
        ExactRat::zero(),
        DEFAULT_EPSILON,
        ExactRat::new(1, 3).unwrap(),
        ExactRat::from_int(2),
    ]
}
fn modes() -> [KernelMode; 3] {
    [
        KernelMode::Action,
        KernelMode::ProposalCostRisk,
        KernelMode::Hybrid,
    ]
}
fn traces(n: u32, mut code: u32) -> Vec<Triple> {
    (0..n)
        .map(|_| {
            let i = code % 8;
            code /= 8;
            Triple {
                left: i / 4 == 1,
                right: (i / 2) % 2 == 1,
                global: i % 2 == 1,
            }
        })
        .collect()
}
fn qtext(q: ExactRat) -> String {
    format!("{}/{}", q.num(), q.den())
}
fn otext(q: Option<ExactRat>) -> String {
    q.map(qtext).unwrap_or_else(|| "NONE".into())
}
pub fn comparison_text() -> String {
    let mut out = String::new();
    for n in 0..=4 {
        for code in 0..8u32.pow(n) {
            match metrics(&traces(n, code)) {
                Err(Refusal::EmptySample) => out += &format!("R {n} {code} NONE\n"),
                Ok(r) => {
                    out += &format!(
                        "R {n} {code} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}\n",
                        r.local,
                        r.global,
                        r.signed,
                        r.ngd,
                        r.pgd,
                        r.zdr,
                        r.egd,
                        qtext(r.lpr),
                        qtext(r.gpr),
                        qtext(r.mean),
                        qtext(r.ngd_all),
                        otext(r.ngd_cond),
                        qtext(r.pgd_rate),
                        qtext(r.zdr_rate),
                        qtext(r.egd_rate),
                        qtext(r.absolute_pass_rate_gap)
                    )
                }
                Err(e) => panic!("unexpected finite metric refusal {e:?}"),
            }
        }
    }
    for (i, a) in scalar_values().into_iter().enumerate() {
        for (j, b) in scalar_values().into_iter().enumerate() {
            for (k, e) in eps_values().into_iter().enumerate() {
                let r = kernel_error(a, b, e).unwrap();
                let mut admission = String::new();
                for ma in modes() {
                    for mb in modes() {
                        admission.push(
                            if checked_kernel(
                                KernelValue { mode: ma, mass: a },
                                KernelValue { mode: mb, mass: b },
                                e,
                            )
                            .is_ok()
                            {
                                '1'
                            } else {
                                '0'
                            },
                        )
                    }
                }
                out += &format!(
                    "K {i} {j} {k} {} {} {} {admission}\n",
                    qtext(r.absolute),
                    otext(r.normalized),
                    qtext(r.denominator)
                );
            }
        }
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e1_rates_partition_conditional_and_duplicates() {
        for n in 1..=4 {
            for code in 0..8u32.pow(n) {
                let mut ts = traces(n, code);
                let r = metrics(&ts).unwrap();
                assert_eq!(r.ngd + r.pgd + r.zdr, r.size);
                assert_eq!(r.egd, r.ngd + r.pgd);
                assert_eq!(r.gpr.checked_sub(r.lpr).unwrap(), r.mean);
                assert_eq!(r.egd_rate.checked_add(r.zdr_rate).unwrap(), ExactRat::one());
                assert_eq!(r.ngd_cond.is_none(), r.local == 0);
                ts.reverse();
                assert_eq!(metrics(&ts).unwrap(), r);
                let doubled: Vec<_> = ts.iter().chain(ts.iter()).copied().collect();
                let d = metrics(&doubled).unwrap();
                assert_eq!(d.size, 2 * r.size);
                assert_eq!(d.ngd, 2 * r.ngd);
                assert_eq!(d.egd, 2 * r.egd);
                assert_eq!(
                    (
                        d.lpr, d.gpr, d.mean, d.ngd_all, d.ngd_cond, d.pgd_rate, d.zdr_rate,
                        d.egd_rate
                    ),
                    (
                        r.lpr, r.gpr, r.mean, r.ngd_all, r.ngd_cond, r.pgd_rate, r.zdr_rate,
                        r.egd_rate
                    )
                );
            }
        }
    }
    #[test]
    fn e1_empty_and_conditional_zero_are_not_zero_rates() {
        assert_eq!(metrics(&[]), Err(Refusal::EmptySample));
        let no_local = metrics(&traces(1, 1)).unwrap();
        assert_eq!(no_local.ngd_cond, None);
        assert_eq!(no_local.ngd_all, ExactRat::zero());
        let pass = metrics(&traces(1, 7)).unwrap();
        assert_eq!(pass.ngd_cond, Some(ExactRat::zero()));
    }
    #[test]
    fn e1_kernel_error_is_not_the_deprecated_pass_rate_alias() {
        let r = metrics(&[traces(1, 6)[0]; 2]).unwrap();
        assert_eq!(r.absolute_pass_rate_gap, ExactRat::one());
        let k = kernel_error(ExactRat::zero(), ExactRat::from_int(2), DEFAULT_EPSILON).unwrap();
        assert_eq!(k.absolute, ExactRat::from_int(2));
        assert_eq!(k.normalized, Some(ExactRat::from_int(2_000_000_000_000)));
        let k = kernel_error(
            ExactRat::new(17, 20).unwrap(),
            ExactRat::new(4, 5).unwrap(),
            ExactRat::zero(),
        )
        .unwrap();
        assert_eq!(k.absolute, ExactRat::new(1, 20).unwrap());
        assert_eq!(k.normalized, Some(ExactRat::new(1, 17).unwrap()));
        assert_eq!(
            kernel_error(ExactRat::zero(), ExactRat::zero(), DEFAULT_EPSILON)
                .unwrap()
                .normalized,
            Some(ExactRat::zero())
        );
        assert_eq!(
            kernel_error(ExactRat::zero(), ExactRat::one(), ExactRat::zero())
                .unwrap()
                .normalized,
            None
        );
        assert_eq!(
            kernel_error(ExactRat::from_int(-1), ExactRat::zero(), ExactRat::zero())
                .unwrap()
                .normalized,
            Some(ExactRat::from_int(-1))
        );
    }
    #[test]
    fn e1_mode_domain_and_normalization_guards() {
        for (i, a) in scalar_values().into_iter().enumerate() {
            for b in scalar_values() {
                for e in eps_values() {
                    for ma in modes() {
                        for mb in modes() {
                            let got = checked_kernel(
                                KernelValue { mode: ma, mass: a },
                                KernelValue { mode: mb, mass: b },
                                e,
                            );
                            if ma != mb {
                                assert_eq!(got, Err(Refusal::ModeMismatch))
                            } else if a.num() < 0 || b.num() < 0 || e.num() < 0 {
                                assert_eq!(got, Err(Refusal::NegativeKernelInput))
                            } else if a.num() == 0 && e.num() == 0 {
                                assert_eq!(got, Err(Refusal::ZeroNormalizationDenominator))
                            } else {
                                assert!(got.is_ok(), "{i}");
                            }
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn e1_malformed_rationals_and_overflow_refused() {
        for bad in [
            // Unreduced, zero- or negative-denominator values can no longer be built here: ExactRat fields are private since 2026-11-17.
            ExactRat::from_int(i128::MIN),
        ] {
            for pos in 0..3 {
                let mut a = [ExactRat::one(); 3];
                a[pos] = bad;
                assert_eq!(
                    kernel_error(a[0], a[1], a[2]),
                    Err(Refusal::InvalidRational)
                );
            }
        }
        assert_eq!(
            kernel_error(
                ExactRat::from_int(i128::MAX),
                ExactRat::from_int(-1),
                ExactRat::zero()
            ),
            Err(Refusal::Arithmetic)
        );
        assert_eq!(
            kernel_error(
                ExactRat::from_int(i128::MAX),
                ExactRat::one(),
                ExactRat::one()
            ),
            Err(Refusal::Arithmetic)
        );
    }
    #[test]
    #[ignore = "requires pinned Lean; compares fresh Rust rows with constructive Lean metrics"]
    fn e1_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let table = comparison_text();
        let committed =
            root.join("dag/derivations/09_information/der_9105/evidence/comparison.tsv");
        if std::env::var("OMEGA_RECORD_E1_COMPARISON").as_deref() == Ok("1") {
            std::fs::write(&committed, &table).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(committed)
                .unwrap()
                .replace("\r\n", "\n"),
            table
        );
        let fresh = root.join(".lake/e1-fresh-rust-comparison.tsv");
        std::fs::write(&fresh, &table).unwrap();
        let b = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIMetricDefinitions"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            b.status.success(),
            "{}{}",
            String::from_utf8_lossy(&b.stdout),
            String::from_utf8_lossy(&b.stderr)
        );
        let o = std::process::Command::new("lake")
            .args([
                "env",
                "lean",
                "--run",
                "fm/lean/ProofChecks/DerivationSources/N09Information/Der9105/Evidence/E1Oracle.lean",
            ])
            .arg(&fresh)
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            o.status.success(),
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
        assert_eq!(
            String::from_utf8(o.stdout).unwrap().trim(),
            "E1 VERIFIED: 4681 samples; 245 scalar cases; 2205 mode/domain cases"
        );
        // Challenge the comparator itself: semantic field changes and coverage loss must fail.
        let rows: Vec<String> = table.lines().map(str::to_owned).collect();
        let kr = rows.iter().position(|x| x.starts_with("K 2 5 2 ")).unwrap();
        let changes = [
            (
                "conditional",
                2usize,
                14usize,
                "0/1".to_string(),
                "conditional NGD 2".to_string(),
            ),
            ("rate_gap", 63, 18, "0/1".into(), "pass rate gap 63".into()),
            ("normalization", kr, 5, "0/1".into(), format!("nRKE {kr}")),
            (
                "denominator",
                kr,
                6,
                "1/1".into(),
                format!("normalization denominator {kr}"),
            ),
            (
                "modes",
                kr,
                7,
                "111111111".into(),
                format!("mode/domain guard {kr}"),
            ),
        ];
        let mut cases = Vec::new();
        for (label, index, field, value, expected) in changes {
            let mut changed = rows.clone();
            let mut fields: Vec<_> = changed[index].split(' ').map(str::to_owned).collect();
            assert_ne!(fields[field], value);
            fields[field] = value;
            changed[index] = fields.join(" ");
            cases.push((label, changed.join("\n") + "\n", expected));
        }
        cases.push((
            "missing",
            rows[..rows.len() - 1].join("\n") + "\n",
            "comparison row coverage".into(),
        ));
        let mut reordered = rows.clone();
        reordered.swap(1, 2);
        cases.push((
            "identity",
            reordered.join("\n") + "\n",
            "sample identity/order".into(),
        ));
        for (label, text, expected) in cases {
            let target = root.join(format!(".lake/e1-oracle-mutant-{label}.tsv"));
            std::fs::write(&target, text).unwrap();
            let bad = std::process::Command::new("lake")
                .args([
                    "env",
                    "lean",
                    "--run",
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9105/Evidence/E1Oracle.lean",
                ])
                .arg(target)
                .current_dir(&root)
                .output()
                .unwrap();
            let output = format!(
                "{}{}",
                String::from_utf8_lossy(&bad.stdout),
                String::from_utf8_lossy(&bad.stderr)
            );
            assert!(!bad.status.success(), "survived {label}");
            assert!(output.contains(&expected), "{label}: {output}");
        }
    }
}
