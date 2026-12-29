use super::{BoundarySlice, ComposedTrajectory, EpkError, EvaluatorVerdictTriple};
use serde_json::{json, Value};
/// Mutable report supports the source's explicit corruption/validation boundary.
/// Signed 64-bit count admission is an explicit Rust host bound; arithmetic checks widen to i128.
#[derive(Clone, Debug, PartialEq)]
pub struct MetricReport {
    pub sample_size: i64,
    pub lpr: f64,
    pub gpr: f64,
    pub mean_delta_e: f64,
    pub ngd_all: f64,
    pub ngd_cond: Option<f64>,
    pub pgd: f64,
    pub zdr: f64,
    pub egd: f64,
    pub ngd_count: i64,
    pub pgd_count: i64,
    pub zdr_count: i64,
    pub local_pass_count: i64,
    pub global_pass_count: i64,
    pub delta_sum: i64,
}
pub type MetricsResult = MetricReport;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompatibilityWarning {
    DeprecatedMetricRke,
}
impl MetricReport {
    pub fn expected_gluing_defect(&self) -> f64 {
        self.mean_delta_e
    }
    pub fn ngd(&self) -> f64 {
        self.ngd_all
    }
    pub fn absolute_pass_rate_gap(&self) -> f64 {
        self.mean_delta_e.abs()
    }
    /// The source warning is explicit data in Rust instead of a process-global Python warning filter.
    pub fn rke(&self) -> (f64, CompatibilityWarning) {
        (
            self.absolute_pass_rate_gap(),
            CompatibilityWarning::DeprecatedMetricRke,
        )
    }
    pub fn to_json(&self) -> Value {
        json!({"sample_size":self.sample_size,"lpr":self.lpr,"gpr":self.gpr,"mean_delta_e":self.mean_delta_e,"ngd_all":self.ngd_all,"ngd_cond":self.ngd_cond,"pgd":self.pgd,"zdr":self.zdr,"egd":self.egd,"ngd_count":self.ngd_count,"pgd_count":self.pgd_count,"zdr_count":self.zdr_count,"local_pass_count":self.local_pass_count,"global_pass_count":self.global_pass_count,"delta_sum":self.delta_sum})
    }
    pub fn from_json(v: &Value) -> Result<Self, EpkError> {
        let count = |k: &'static str| v[k].as_i64().ok_or(EpkError::Type(k));
        let rate = |k: &'static str| v[k].as_f64().ok_or(EpkError::Type(k));
        if !v.is_object() {
            return Err(EpkError::Type("report"));
        }
        Ok(Self {
            sample_size: count("sample_size")?,
            lpr: rate("lpr")?,
            gpr: rate("gpr")?,
            mean_delta_e: rate("mean_delta_e")?,
            ngd_all: rate("ngd_all")?,
            ngd_cond: match v.get("ngd_cond") {
                Some(Value::Null) => None,
                Some(_) => Some(rate("ngd_cond")?),
                None => return Err(EpkError::Type("ngd_cond")),
            },
            pgd: rate("pgd")?,
            zdr: rate("zdr")?,
            egd: rate("egd")?,
            ngd_count: count("ngd_count")?,
            pgd_count: count("pgd_count")?,
            zdr_count: count("zdr_count")?,
            local_pass_count: count("local_pass_count")?,
            global_pass_count: count("global_pass_count")?,
            delta_sum: count("delta_sum")?,
        })
    }
}
pub struct EPKMetrics;
impl EPKMetrics {
    pub fn compute(ts: &[EvaluatorVerdictTriple]) -> Result<MetricReport, EpkError> {
        if ts.is_empty() {
            return Err(EpkError::Value("empty trace set"));
        }
        let n = i64::try_from(ts.len()).map_err(|_| EpkError::Value("sample_size"))?;
        let count = |pred: fn(&EvaluatorVerdictTriple) -> bool| {
            ts.iter().filter(|t| pred(t)).count() as i64
        };
        let l = count(EvaluatorVerdictTriple::local_product);
        let g = count(EvaluatorVerdictTriple::eg);
        let ng = count(EvaluatorVerdictTriple::is_ngd);
        let pg = count(EvaluatorVerdictTriple::is_pgd);
        let z = n - ng - pg;
        let r = |a: i64| a as f64 / n as f64;
        let report = MetricReport {
            sample_size: n,
            lpr: r(l),
            gpr: r(g),
            mean_delta_e: r(g - l),
            ngd_all: r(ng),
            ngd_cond: if l == 0 {
                None
            } else {
                Some(ng as f64 / l as f64)
            },
            pgd: r(pg),
            zdr: r(z),
            egd: r(ng + pg),
            ngd_count: ng,
            pgd_count: pg,
            zdr_count: z,
            local_pass_count: l,
            global_pass_count: g,
            delta_sum: g - l,
        };
        Self::verify_identities(&report)?;
        Ok(report)
    }
    pub fn verify_identities(r: &MetricReport) -> Result<(), EpkError> {
        Self::verify_identities_with_tolerance(r, 1e-12)
    }
    /// Matches the source tolerance parameter, including its lack of tolerance validation.
    pub fn verify_identities_with_tolerance(r: &MetricReport, tol: f64) -> Result<(), EpkError> {
        for (name, x) in [
            ("lpr", r.lpr),
            ("gpr", r.gpr),
            ("mean_delta_e", r.mean_delta_e),
            ("ngd_all", r.ngd_all),
            ("pgd", r.pgd),
            ("zdr", r.zdr),
            ("egd", r.egd),
        ] {
            if !x.is_finite() {
                return Err(EpkError::Identity(name));
            }
        }
        if r.ngd_cond.is_some_and(|x| !x.is_finite()) {
            return Err(EpkError::Identity("ngd_cond"));
        }
        if ((r.gpr - r.lpr) - r.mean_delta_e).abs() > tol {
            return Err(EpkError::Identity("rate gap"));
        }
        if (r.ngd_all + r.pgd + r.zdr - 1.).abs() > tol {
            return Err(EpkError::Identity("rate partition"));
        }
        if (r.egd - (r.ngd_all + r.pgd)).abs() > tol || (r.egd - (1. - r.zdr)).abs() > tol {
            return Err(EpkError::Identity("absolute defect"));
        }
        if r.delta_sum as i128 != r.pgd_count as i128 - r.ngd_count as i128 {
            return Err(EpkError::Identity("signed count"));
        }
        if r.global_pass_count as i128 - r.local_pass_count as i128 != r.delta_sum as i128 {
            return Err(EpkError::Identity("count gap"));
        }
        Ok(())
    }
    pub fn failure_partition(
        ts: &[EvaluatorVerdictTriple],
    ) -> Result<(usize, usize, usize), EpkError> {
        if ts.is_empty() {
            return Err(EpkError::Value("empty trace set"));
        }
        Ok((
            ts.iter().filter(|t| t.is_global_failure()).count(),
            ts.iter().filter(|t| t.is_ngd()).count(),
            ts.iter().filter(|t| t.is_lrgr()).count(),
        ))
    }
    pub fn failure_partition_holds(ts: &[EvaluatorVerdictTriple]) -> Result<bool, EpkError> {
        let (f, n, l) = Self::failure_partition(ts)?;
        Ok(f == n + l)
    }
    pub fn ngd_below_failure_given_both_witnesses(
        ts: &[EvaluatorVerdictTriple],
    ) -> Result<bool, EpkError> {
        let (f, n, l) = Self::failure_partition(ts)?;
        if n == 0 || l == 0 {
            return Err(EpkError::Value("NGD and LRGR witnesses required"));
        }
        Ok(n < f)
    }
    pub fn validate_report(r: &MetricReport) -> Result<(), EpkError> {
        Self::validate_report_with_tolerance(r, 1e-12)
    }
    pub fn validate_report_with_tolerance(r: &MetricReport, tol: f64) -> Result<(), EpkError> {
        if r.sample_size <= 0 {
            return Err(EpkError::Value("sample_size"));
        }
        let n = r.sample_size;
        for (name, c) in [
            ("ngd_count", r.ngd_count),
            ("pgd_count", r.pgd_count),
            ("zdr_count", r.zdr_count),
            ("local_pass_count", r.local_pass_count),
            ("global_pass_count", r.global_pass_count),
        ] {
            if c < 0 || c > n {
                return Err(EpkError::Value(name));
            }
        }
        if r.ngd_count as i128 + r.pgd_count as i128 + r.zdr_count as i128 != n as i128 {
            return Err(EpkError::Identity("count partition"));
        }
        if r.delta_sum as i128 != r.pgd_count as i128 - r.ngd_count as i128 {
            return Err(EpkError::Identity("signed count"));
        }
        if r.global_pass_count as i128 - r.local_pass_count as i128 != r.delta_sum as i128 {
            return Err(EpkError::Identity("count gap"));
        }
        if r.ngd_count > r.local_pass_count {
            return Err(EpkError::Identity("local green exposure"));
        }
        if r.pgd_count > n - r.local_pass_count {
            return Err(EpkError::Identity("local red exposure"));
        }
        for (name, rate, count) in [
            ("lpr", r.lpr, r.local_pass_count),
            ("gpr", r.gpr, r.global_pass_count),
            ("mean_delta_e", r.mean_delta_e, r.delta_sum),
            ("ngd_all", r.ngd_all, r.ngd_count),
            ("pgd", r.pgd, r.pgd_count),
            ("zdr", r.zdr, r.zdr_count),
        ] {
            if !rate.is_finite() || (rate - count as f64 / n as f64).abs() > tol {
                return Err(EpkError::Identity(name));
            }
        }
        let egd = (r.ngd_count as i128 + r.pgd_count as i128) as f64 / n as f64;
        if !r.egd.is_finite() || (r.egd - egd).abs() > tol {
            return Err(EpkError::Identity("egd"));
        }
        if r.local_pass_count == 0 {
            if r.ngd_cond.is_some() {
                return Err(EpkError::Identity("ngd_cond"));
            }
        } else {
            let c = r.ngd_cond.ok_or(EpkError::Identity("ngd_cond"))?;
            if !c.is_finite()
                || (c - r.ngd_count as f64 / r.local_pass_count as f64).abs() > tol
                || !(0. <= c && c <= 1. + tol)
            {
                return Err(EpkError::Identity("ngd_cond"));
            }
        }
        Self::verify_identities_with_tolerance(r, tol)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(non_camel_case_types)]
pub enum DetectorAdequacyStatus {
    NO_LISTED_DEGENERACY_OBSERVED,
    VACUOUS_LOCAL,
    ALL_REJECTING,
    OBSERVED_AGREEMENT_SAMPLE_LEVEL,
    TRIVIAL_SLICE,
    SINGLETON_SLICE_CUT_UNASSESSED,
    CONSTANT_GLOBAL_REJECT,
    CONSTANT_GLOBAL_ACCEPT,
    CONSTANT_LOCAL_PRODUCT_ZERO,
}
impl DetectorAdequacyStatus {
    pub const TAUTOLOGICAL_COUPLING: Self = Self::OBSERVED_AGREEMENT_SAMPLE_LEVEL;
    pub fn value(self) -> &'static str {
        match self {
            Self::NO_LISTED_DEGENERACY_OBSERVED => "NO_LISTED_DEGENERACY_OBSERVED",
            Self::VACUOUS_LOCAL => "VACUOUS_LOCAL",
            Self::ALL_REJECTING => "ALL_REJECTING",
            Self::OBSERVED_AGREEMENT_SAMPLE_LEVEL => "OBSERVED_AGREEMENT",
            Self::TRIVIAL_SLICE => "TRIVIAL_SLICE",
            Self::SINGLETON_SLICE_CUT_UNASSESSED => "SINGLETON_SLICE_CUT_UNASSESSED",
            Self::CONSTANT_GLOBAL_REJECT => "CONSTANT_GLOBAL_REJECT",
            Self::CONSTANT_GLOBAL_ACCEPT => "CONSTANT_GLOBAL_ACCEPT",
            Self::CONSTANT_LOCAL_PRODUCT_ZERO => "CONSTANT_LOCAL_PRODUCT_ZERO",
        }
    }
}
pub type AdequacyWarning = DetectorAdequacyStatus;
pub type AdequacyResult = Vec<DetectorAdequacyStatus>;
pub struct DetectorAdequacyGuard;
impl DetectorAdequacyGuard {
    pub fn audit<M>(
        ts: &[EvaluatorVerdictTriple],
        boundary: Option<&BoundarySlice>,
        composed: Option<&[ComposedTrajectory<M>]>,
    ) -> AdequacyResult {
        use DetectorAdequacyStatus::*;
        if ts.is_empty() {
            return vec![ALL_REJECTING];
        }
        let mut w = vec![];
        let all1 = ts.iter().all(|t| t.e1());
        let all2 = ts.iter().all(|t| t.e2());
        if all1 && all2 {
            w.push(VACUOUS_LOCAL)
        }
        let none1 = ts.iter().all(|t| !t.e1());
        let none2 = ts.iter().all(|t| !t.e2());
        if none1 || none2 {
            w.push(ALL_REJECTING)
        }
        if ts.iter().all(|t| !t.local_product()) && !none1 && !none2 {
            w.push(CONSTANT_LOCAL_PRODUCT_ZERO)
        }
        if ts.iter().all(|t| !t.eg()) {
            w.push(CONSTANT_GLOBAL_REJECT)
        }
        if ts.iter().all(|t| t.eg()) {
            w.push(CONSTANT_GLOBAL_ACCEPT)
        }
        if ts.iter().all(|t| t.is_zdr()) {
            w.push(OBSERVED_AGREEMENT_SAMPLE_LEVEL)
        }
        if boundary.is_some_and(|b| b.states.len() <= 1) {
            let trivial = composed.filter(|cs| !cs.is_empty()).is_some_and(|cs| {
                cs.iter().all(|t| {
                    t.intermediate_state() == t.end_state()
                        || t.intermediate_state() == t.start_state()
                        || (t.segment_2().actions().is_empty() && t.segment_2().raw_action() == 0.)
                })
            });
            w.push(if trivial {
                TRIVIAL_SLICE
            } else {
                SINGLETON_SLICE_CUT_UNASSESSED
            })
        }
        if w.is_empty() {
            w.push(NO_LISTED_DEGENERACY_OBSERVED)
        }
        w
    }
    pub fn check<M>(
        ts: &[EvaluatorVerdictTriple],
        b: Option<&BoundarySlice>,
        c: Option<&[ComposedTrajectory<M>]>,
    ) -> AdequacyResult {
        Self::audit(ts, b, c)
    }
}
