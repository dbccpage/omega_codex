//! Closure under shared reports (Milestone 10.3, DER-13004).
//!
//! Rust form of `fm/lean/Math/Reasoning/ReportClosure.lean`. A readout is recoverable
//! from a family of jointly used reports exactly when no two records that every
//! report identifies differ in the readout. [`closure_check`] returns the
//! decoder on joint reports, a typed shape refusal when tables do not share one
//! record domain, or that residue pair; [`refine`] picks reports one at a time,
//! each splitting a block, so at most `n - |q(X)|` are added to a starting
//! report `q`. Exact integers only; no floating point.

use std::collections::BTreeMap;

/// Two records identified by every report, with different readouts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Residue {
    pub first: usize,
    pub second: usize,
}

/// A report table and the readout table do not share one record domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReportLengthMismatch {
    pub report_index: usize,
    pub report: usize,
    pub readout: usize,
}

/// Why [`closure_check`] or [`refine`] gives no joint decoder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClosureRefusal {
    /// A report table breaks the common-record-domain term.
    Shape(ReportLengthMismatch),
    /// Two records share every report value and differ in the readout.
    Residue(Residue),
}

fn check_domain(reports: &[&[u32]], readout_len: usize) -> Result<(), ReportLengthMismatch> {
    for (report_index, r) in reports.iter().enumerate() {
        if r.len() != readout_len {
            return Err(ReportLengthMismatch {
                report_index,
                report: r.len(),
                readout: readout_len,
            });
        }
    }
    Ok(())
}

fn joint(reports: &[&[u32]], x: usize) -> Vec<u32> {
    reports.iter().map(|r| r[x]).collect()
}

/// The decoder on joint reports, or why not.
pub fn closure_check(
    reports: &[&[u32]],
    readout: &[i64],
) -> Result<BTreeMap<Vec<u32>, i64>, ClosureRefusal> {
    check_domain(reports, readout.len()).map_err(ClosureRefusal::Shape)?;
    let mut seen: BTreeMap<Vec<u32>, (usize, i64)> = BTreeMap::new();
    for (x, &a) in readout.iter().enumerate() {
        let k = joint(reports, x);
        match seen.get(&k) {
            Some(&(first, v)) if v != a => {
                return Err(ClosureRefusal::Residue(Residue { first, second: x }))
            }
            Some(_) => {}
            None => {
                seen.insert(k, (x, a));
            }
        }
    }
    Ok(seen.into_iter().map(|(k, (_, v))| (k, v)).collect())
}

/// Starting from `start`, add available reports (by index) until the readout is
/// recoverable: each added report separates the first residue pair found.
/// Returns the indices added, a shape refusal when any table leaves the record
/// domain (`report_index` 0 for `start`, `i + 1` for `available[i]`), or the
/// residue that no available report splits.
pub fn refine(
    start: &[u32],
    available: &[&[u32]],
    readout: &[i64],
) -> Result<Vec<usize>, ClosureRefusal> {
    let mut all_tables: Vec<&[u32]> = Vec::with_capacity(1 + available.len());
    all_tables.push(start);
    all_tables.extend_from_slice(available);
    check_domain(&all_tables, readout.len()).map_err(ClosureRefusal::Shape)?;

    let mut chosen: Vec<usize> = Vec::new();
    loop {
        let mut fam: Vec<&[u32]> = vec![start];
        fam.extend(chosen.iter().map(|&i| available[i]));
        match closure_check(&fam, readout) {
            Ok(_) => return Ok(chosen),
            Err(ClosureRefusal::Shape(m)) => return Err(ClosureRefusal::Shape(m)),
            Err(ClosureRefusal::Residue(res)) => {
                match (0..available.len())
                    .find(|&i| available[i][res.first] != available[i][res.second])
                {
                    Some(i) => chosen.push(i),
                    None => return Err(ClosureRefusal::Residue(res)),
                }
            }
        }
    }
}

/// Number of distinct values of a report.
pub fn image_size(r: &[u32]) -> usize {
    r.iter().collect::<std::collections::BTreeSet<_>>().len()
}
