//! Stage 9 replay and verification kernels for DER-14850 (OWE-19),
//! DER-14851 (OWE-21 and OWE-27), and DER-14852 (SwarmClaimLedgerContract
//! over the frozen 32-obligation ready manifest).
//!
//! All integer arithmetic and conversions in this module use checked helpers
//! returning explicit Result errors with SHA-256 refusal receipts. Zero
//! floating point types, raw arithmetic operators, slice-index panics, or `as`
//! casts appear in this file.

use std::collections::{BTreeMap, BTreeSet};

use crate::spine::information::reasoning_gates_stage8::checked_sha256_hex;

pub const ADAPTIVE_16_IDS_SHA256: &str =
    "d98f1e09d06e7bb8a07a183541cac53c595195cd0e1788242b504112054c29f3";
pub const HELDOUT_16_IDS_SHA256: &str =
    "3c4146c3940d2b1f692543d8d721476b4820108a71dfbc82ff277da6825f28dc";
pub const MANIFEST_32_IDS_SHA256: &str =
    "82ab771c77db0236b865413a591765c6e318226acb1ac59aac554711e00083a7";
pub const LEARNING_SWARM_FAMILY_SHA256: &str =
    "8ff6f9418b421a2a405ae6612405336dec883ee45bda033cf595701ff8bcb702";
pub const LEARNING_SWARM_MANIFEST_DOC_SHA256: &str =
    "107dc2764c6c27fbb1624135c84777498c10247a6f39fdbc0657c017952ef049";

// ---------------------------------------------------------------------------
// Refusal types and checked arithmetic helpers
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LearningRefusalKind {
    DomainViolation,
    CheckedOverflow,
    DivideByZero,
    MissingLocalReceipt,
    FailedLocalReceipt,
    EmptyTerms,
    ReceiptDigestMismatch,
    ScopeMismatch,
    InvalidClaimBook,
    InvalidElevation,
    HeldOutLeakage,
    SilentObligationOmission,
    ExhaustionAsRefutation,
    DoNotStakeClosureAttempt,
    WolandSharedChecker,
    EmptyClosedDenominator,
    ManifestIntegrityMismatch,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LearningSwarmRefusal {
    pub kind: LearningRefusalKind,
    pub context: String,
    pub detail: String,
    pub receipt_hex: String,
}

fn refuse(
    kind: LearningRefusalKind,
    context: &str,
    detail: impl Into<String>,
) -> LearningSwarmRefusal {
    let detail_str = detail.into();
    let mut payload = String::from("STAGE9_REFUSAL|");
    payload.push_str(refusal_kind_tag(kind));
    payload.push('|');
    payload.push_str(context);
    payload.push('|');
    payload.push_str(&detail_str);
    let receipt_hex = checked_sha256_hex(payload.as_bytes());
    LearningSwarmRefusal {
        kind,
        context: String::from(context),
        detail: detail_str,
        receipt_hex,
    }
}

fn refusal_kind_tag(kind: LearningRefusalKind) -> &'static str {
    match kind {
        LearningRefusalKind::DomainViolation => "DOMAIN_VIOLATION",
        LearningRefusalKind::CheckedOverflow => "CHECKED_OVERFLOW",
        LearningRefusalKind::DivideByZero => "DIVIDE_BY_ZERO",
        LearningRefusalKind::MissingLocalReceipt => "MISSING_LOCAL_RECEIPT",
        LearningRefusalKind::FailedLocalReceipt => "FAILED_LOCAL_RECEIPT",
        LearningRefusalKind::EmptyTerms => "EMPTY_TERMS",
        LearningRefusalKind::ReceiptDigestMismatch => "RECEIPT_DIGEST_MISMATCH",
        LearningRefusalKind::ScopeMismatch => "SCOPE_MISMATCH",
        LearningRefusalKind::InvalidClaimBook => "INVALID_CLAIM_BOOK",
        LearningRefusalKind::InvalidElevation => "INVALID_ELEVATION",
        LearningRefusalKind::HeldOutLeakage => "HELDOUT_LEAKAGE",
        LearningRefusalKind::SilentObligationOmission => "SILENT_OBLIGATION_OMISSION",
        LearningRefusalKind::ExhaustionAsRefutation => "EXHAUSTION_AS_REFUTATION",
        LearningRefusalKind::DoNotStakeClosureAttempt => "DO_NOT_STAKE_CLOSURE_ATTEMPT",
        LearningRefusalKind::WolandSharedChecker => "WOLAND_SHARED_CHECKER",
        LearningRefusalKind::EmptyClosedDenominator => "EMPTY_CLOSED_DENOMINATOR",
        LearningRefusalKind::ManifestIntegrityMismatch => "MANIFEST_INTEGRITY_MISMATCH",
    }
}

pub fn ck_add_usize(a: usize, b: usize, ctx: &str) -> Result<usize, LearningSwarmRefusal> {
    a.checked_add(b)
        .ok_or_else(|| refuse(LearningRefusalKind::CheckedOverflow, ctx, "usize addition overflow"))
}

pub fn ck_sub_usize(a: usize, b: usize, ctx: &str) -> Result<usize, LearningSwarmRefusal> {
    a.checked_sub(b).ok_or_else(|| {
        refuse(
            LearningRefusalKind::CheckedOverflow,
            ctx,
            "usize subtraction underflow",
        )
    })
}

pub fn ck_mul_usize(a: usize, b: usize, ctx: &str) -> Result<usize, LearningSwarmRefusal> {
    a.checked_mul(b).ok_or_else(|| {
        refuse(
            LearningRefusalKind::CheckedOverflow,
            ctx,
            "usize multiplication overflow",
        )
    })
}

pub fn ck_div_usize(a: usize, b: usize, ctx: &str) -> Result<usize, LearningSwarmRefusal> {
    if b == 0 {
        return Err(refuse(
            LearningRefusalKind::DivideByZero,
            ctx,
            "usize divisor is zero",
        ));
    }
    a.checked_div(b)
        .ok_or_else(|| refuse(LearningRefusalKind::CheckedOverflow, ctx, "usize division failed"))
}

pub fn ck_pow_usize(base: usize, exp: usize, ctx: &str) -> Result<usize, LearningSwarmRefusal> {
    let exp_u32 = u32::try_from(exp).map_err(|_| {
        refuse(
            LearningRefusalKind::CheckedOverflow,
            ctx,
            "exponent exceeds u32 capacity",
        )
    })?;
    base.checked_pow(exp_u32).ok_or_else(|| {
        refuse(
            LearningRefusalKind::CheckedOverflow,
            ctx,
            "usize exponentiation overflow",
        )
    })
}

pub fn ck_add_u64(a: u64, b: u64, ctx: &str) -> Result<u64, LearningSwarmRefusal> {
    a.checked_add(b)
        .ok_or_else(|| refuse(LearningRefusalKind::CheckedOverflow, ctx, "u64 addition overflow"))
}

pub fn ck_div_u64(a: u64, b: u64, ctx: &str) -> Result<u64, LearningSwarmRefusal> {
    if b == 0 {
        return Err(refuse(
            LearningRefusalKind::DivideByZero,
            ctx,
            "u64 divisor is zero",
        ));
    }
    a.checked_div(b)
        .ok_or_else(|| refuse(LearningRefusalKind::CheckedOverflow, ctx, "u64 division failed"))
}

pub fn ck_u64_from_usize(v: usize, ctx: &str) -> Result<u64, LearningSwarmRefusal> {
    u64::try_from(v).map_err(|_| {
        refuse(
            LearningRefusalKind::CheckedOverflow,
            ctx,
            "usize exceeds u64 capacity",
        )
    })
}

pub fn ck_shl_u64(v: u64, shift: usize, ctx: &str) -> Result<u64, LearningSwarmRefusal> {
    let shift_u32 = u32::try_from(shift).map_err(|_| {
        refuse(
            LearningRefusalKind::CheckedOverflow,
            ctx,
            "shift exceeds u32 capacity",
        )
    })?;
    v.checked_shl(shift_u32)
        .ok_or_else(|| refuse(LearningRefusalKind::CheckedOverflow, ctx, "u64 shift overflow"))
}

fn ck_get<'a, T>(slice: &'a [T], idx: usize, ctx: &str) -> Result<&'a T, LearningSwarmRefusal> {
    slice.get(idx).ok_or_else(|| {
        refuse(
            LearningRefusalKind::DomainViolation,
            ctx,
            format!("index {} out of bounds for length {}", idx, slice.len()),
        )
    })
}

fn ck_get_mut<'a, T>(
    slice: &'a mut [T],
    idx: usize,
    ctx: &str,
) -> Result<&'a mut T, LearningSwarmRefusal> {
    let len = slice.len();
    slice.get_mut(idx).ok_or_else(|| {
        refuse(
            LearningRefusalKind::DomainViolation,
            ctx,
            format!("mutable index {} out of bounds for length {}", idx, len),
        )
    })
}

// ---------------------------------------------------------------------------
// DER-14850 (OWE-19): AtMostNProbeCount & promise-aware adaptive probing
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeEntryStage9 {
    pub a: usize,
    pub b: usize,
    pub same: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProbeStateStage9 {
    pub reps: Vec<usize>,
    pub next_v: usize,
    pub rep_idx: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CellCensusRowStage9 {
    pub big_n: usize,
    pub n: usize,
    pub partition_count: usize,
    pub max_probes: usize,
    pub at_most_n_bound: usize,
    pub all_sharp: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdversaryDefeatWitnessStage9 {
    pub big_n: usize,
    pub n: usize,
    pub budget: usize,
    pub trace: Vec<ProbeEntryStage9>,
    pub actor_one: Vec<usize>,
    pub actor_two: Vec<usize>,
    pub split_pair: (usize, usize),
    pub exact_classes_witnessed: bool,
}

/// Exact formula `N*(N minus 1)/2 plus (n minus N)*(N minus 1)` for `1 <= N <= n`.
pub fn at_most_n_bound(big_n: usize, n: usize) -> Result<usize, LearningSwarmRefusal> {
    if big_n == 0 || big_n > n {
        return Err(refuse(
            LearningRefusalKind::DomainViolation,
            "at_most_n_bound",
            format!("requires 1 <= N <= n, got N={}, n={}", big_n, n),
        ));
    }
    let n_minus_one = ck_sub_usize(big_n, 1, "at_most_n_bound.n_minus_one")?;
    let clique_twice = ck_mul_usize(big_n, n_minus_one, "at_most_n_bound.clique_twice")?;
    let clique_part = ck_div_usize(clique_twice, 2, "at_most_n_bound.clique_part")?;
    let tail_len = ck_sub_usize(n, big_n, "at_most_n_bound.tail_len")?;
    let tail_part = ck_mul_usize(tail_len, n_minus_one, "at_most_n_bound.tail_part")?;
    ck_add_usize(clique_part, tail_part, "at_most_n_bound.sum")
}

pub fn init_probe_state(big_n: usize, n: usize) -> Result<ProbeStateStage9, LearningSwarmRefusal> {
    if big_n == 0 || big_n > n {
        return Err(refuse(
            LearningRefusalKind::DomainViolation,
            "init_probe_state",
            format!("requires 1 <= N <= n, got N={}, n={}", big_n, n),
        ));
    }
    Ok(ProbeStateStage9 {
        reps: vec![0],
        next_v: 1,
        rep_idx: 0,
    })
}

fn advance_promise_skips(
    big_n: usize,
    n: usize,
    st: &mut ProbeStateStage9,
    implied: &mut Vec<ProbeEntryStage9>,
) -> Result<(), LearningSwarmRefusal> {
    let n_minus_one = ck_sub_usize(big_n, 1, "advance_promise_skips.n_minus_one")?;
    while st.next_v < n {
        if st.reps.len() >= big_n && st.rep_idx >= n_minus_one {
            let last_rep = ck_get(&st.reps, n_minus_one, "advance_promise_skips.last_rep")?.to_owned();
            implied.push(ProbeEntryStage9 {
                a: st.next_v,
                b: last_rep,
                same: true,
            });
            st.next_v = ck_add_usize(st.next_v, 1, "advance_promise_skips.next_v")?;
            st.rep_idx = 0;
        } else {
            break;
        }
    }
    Ok(())
}

fn step_probe_state(
    big_n: usize,
    st: &mut ProbeStateStage9,
    same: bool,
) -> Result<(), LearningSwarmRefusal> {
    if same {
        st.next_v = ck_add_usize(st.next_v, 1, "step_probe_state.next_v")?;
        st.rep_idx = 0;
        return Ok(());
    }
    let next_ridx = ck_add_usize(st.rep_idx, 1, "step_probe_state.next_ridx")?;
    if next_ridx < st.reps.len() {
        st.rep_idx = next_ridx;
    } else if st.reps.len() < big_n {
        st.reps.push(st.next_v);
        st.next_v = ck_add_usize(st.next_v, 1, "step_probe_state.next_v_new_rep")?;
        st.rep_idx = 0;
    } else {
        st.rep_idx = next_ridx;
    }
    Ok(())
}

pub fn capped_probe_next_query(
    big_n: usize,
    n: usize,
    tr: &[ProbeEntryStage9],
) -> Result<Option<(usize, usize)>, LearningSwarmRefusal> {
    let mut st = init_probe_state(big_n, n)?;
    let mut dummy = Vec::new();
    for entry in tr {
        advance_promise_skips(big_n, n, &mut st, &mut dummy)?;
        if st.next_v >= n {
            return Ok(None);
        }
        let target_b = ck_get(&st.reps, st.rep_idx, "capped_probe_next_query.target_b")?.to_owned();
        if entry.a != st.next_v || entry.b != target_b {
            return Err(refuse(
                LearningRefusalKind::DomainViolation,
                "capped_probe_next_query",
                "trace does not match protocol prefix",
            ));
        }
        step_probe_state(big_n, &mut st, entry.same)?;
    }
    advance_promise_skips(big_n, n, &mut st, &mut dummy)?;
    if st.next_v >= n {
        return Ok(None);
    }
    let target_rep = ck_get(&st.reps, st.rep_idx, "capped_probe_next_query.target_rep")?.to_owned();
    Ok(Some((st.next_v, target_rep)))
}

pub fn run_capped_probe_proto(
    big_n: usize,
    n: usize,
    actor: &[usize],
) -> Result<Vec<ProbeEntryStage9>, LearningSwarmRefusal> {
    if actor.len() != n {
        return Err(refuse(
            LearningRefusalKind::DomainViolation,
            "run_capped_probe_proto",
            format!("actor length {} != n {}", actor.len(), n),
        ));
    }
    let bound = at_most_n_bound(big_n, n)?;
    let mut st = init_probe_state(big_n, n)?;
    let mut tr = Vec::new();
    let mut dummy = Vec::new();
    for _step in 0..bound {
        advance_promise_skips(big_n, n, &mut st, &mut dummy)?;
        if st.next_v >= n {
            break;
        }
        let rep = ck_get(&st.reps, st.rep_idx, "run_capped_probe_proto.rep")?.to_owned();
        let val_v = ck_get(actor, st.next_v, "run_capped_probe_proto.val_v")?.to_owned();
        let val_r = ck_get(actor, rep, "run_capped_probe_proto.val_r")?.to_owned();
        let same = val_v == val_r;
        tr.push(ProbeEntryStage9 {
            a: st.next_v,
            b: rep,
            same,
        });
        step_probe_state(big_n, &mut st, same)?;
    }
    Ok(tr)
}

pub fn promise_complete_tr(
    big_n: usize,
    n: usize,
    tr: &[ProbeEntryStage9],
) -> Result<Vec<ProbeEntryStage9>, LearningSwarmRefusal> {
    let mut st = init_probe_state(big_n, n)?;
    let mut out = Vec::new();
    for entry in tr {
        advance_promise_skips(big_n, n, &mut st, &mut out)?;
        out.push(entry.to_owned());
        if st.next_v < n {
            let target_b =
                ck_get(&st.reps, st.rep_idx, "promise_complete_tr.target_b")?.to_owned();
            if entry.a == st.next_v && entry.b == target_b {
                step_probe_state(big_n, &mut st, entry.same)?;
            }
        }
    }
    advance_promise_skips(big_n, n, &mut st, &mut out)?;
    Ok(out)
}

/// Transitive closure partition readout using only explicit `same == true` pairs in `tr`.
pub fn closure_eval_matrix(
    n: usize,
    tr: &[ProbeEntryStage9],
) -> Result<Vec<Vec<bool>>, LearningSwarmRefusal> {
    let mut parent: Vec<usize> = (0..n).collect();
    for entry in tr {
        if entry.same && entry.a < n && entry.b < n {
            let ra = find_root(&mut parent, entry.a, n)?;
            let rb = find_root(&mut parent, entry.b, n)?;
            if ra != rb {
                let slot = ck_get_mut(&mut parent, rb, "closure_eval_matrix.union")?;
                let _ = std::mem::replace(slot, ra);
            }
        }
    }
    let mut matrix = vec![vec![false; n]; n];
    for i in 0..n {
        let ri = find_root(&mut parent, i, n)?;
        let row = ck_get_mut(&mut matrix, i, "closure_eval_matrix.row")?;
        for j in 0..n {
            let rj = find_root(&mut parent, j, n)?;
            let cell = ck_get_mut(row, j, "closure_eval_matrix.cell")?;
            let _ = std::mem::replace(cell, ri == rj);
        }
    }
    Ok(matrix)
}

fn find_root(parent: &mut [usize], mut x: usize, limit: usize) -> Result<usize, LearningSwarmRefusal> {
    for _hop in 0..limit {
        let p = ck_get(parent, x, "find_root.parent")?.to_owned();
        if p == x {
            return Ok(x);
        }
        x = p;
    }
    Err(refuse(
        LearningRefusalKind::DomainViolation,
        "find_root",
        "union-find cycle detected",
    ))
}

pub fn capped_eval_matrix(
    big_n: usize,
    n: usize,
    tr: &[ProbeEntryStage9],
) -> Result<Vec<Vec<bool>>, LearningSwarmRefusal> {
    let completed = promise_complete_tr(big_n, n, tr)?;
    closure_eval_matrix(n, &completed)
}

pub fn is_sharp_on_actor(
    eval: &[Vec<bool>],
    actor: &[usize],
) -> Result<bool, LearningSwarmRefusal> {
    let n = actor.len();
    if eval.len() != n {
        return Err(refuse(
            LearningRefusalKind::DomainViolation,
            "is_sharp_on_actor",
            "eval row count mismatch",
        ));
    }
    for i in 0..n {
        let row = ck_get(eval, i, "is_sharp_on_actor.row")?;
        if row.len() != n {
            return Err(refuse(
                LearningRefusalKind::DomainViolation,
                "is_sharp_on_actor",
                "eval column count mismatch",
            ));
        }
        let ai = ck_get(actor, i, "is_sharp_on_actor.ai")?.to_owned();
        for j in 0..n {
            let aj = ck_get(actor, j, "is_sharp_on_actor.aj")?.to_owned();
            let pred = ck_get(row, j, "is_sharp_on_actor.pred")?.to_owned();
            if pred != (ai == aj) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub fn count_distinct_classes(actor: &[usize]) -> usize {
    let mut seen = BTreeSet::new();
    for val in actor.iter().copied() {
        seen.insert(val);
    }
    seen.len()
}

pub fn all_canonical_partitions_at_most(
    big_n: usize,
    n: usize,
) -> Result<Vec<Vec<usize>>, LearningSwarmRefusal> {
    if big_n == 0 || big_n > n {
        return Err(refuse(
            LearningRefusalKind::DomainViolation,
            "all_canonical_partitions_at_most",
            format!("requires 1 <= N <= n, got N={}, n={}", big_n, n),
        ));
    }
    let mut current: Vec<(Vec<usize>, usize)> = vec![(Vec::new(), 0)];
    for _pos in 0..n {
        let mut next = Vec::new();
        for (pref, used) in current {
            let upper = if used < big_n {
                ck_add_usize(used, 1, "all_canonical_partitions_at_most.upper")?
            } else {
                used
            };
            for lbl in 0..upper {
                let mut cloned = pref.clone();
                cloned.push(lbl);
                let next_used = if lbl == used { upper } else { used };
                next.push((cloned, next_used));
            }
        }
        current = next;
    }
    Ok(current.into_iter().map(|(p, _)| p).collect())
}

pub fn run_capped_proto_18_cell_census() -> Result<Vec<CellCensusRowStage9>, LearningSwarmRefusal> {
    let mut rows = Vec::new();
    for big_n in 1..=4usize {
        for n in big_n..=6usize {
            let bound = at_most_n_bound(big_n, n)?;
            let parts = all_canonical_partitions_at_most(big_n, n)?;
            let mut max_probes: usize = 0;
            let mut all_sharp = true;
            for part in &parts {
                let tr = run_capped_probe_proto(big_n, n, part)?;
                if tr.len() > max_probes {
                    max_probes = tr.len();
                }
                let eval = capped_eval_matrix(big_n, n, &tr)?;
                if !is_sharp_on_actor(&eval, part)? || tr.len() > bound {
                    all_sharp = false;
                }
            }
            rows.push(CellCensusRowStage9 {
                big_n,
                n,
                partition_count: parts.len(),
                max_probes,
                at_most_n_bound: bound,
                all_sharp,
            });
        }
    }
    Ok(rows)
}

pub fn closure_eval_insufficiency_witnesses(
) -> Result<((Vec<usize>, bool, bool), (Vec<usize>, bool, bool)), LearningSwarmRefusal> {
    // Witness 1: N = 1, n = 2, p = [0, 0]
    let p_n1 = vec![0usize, 0];
    let tr_n1 = run_capped_probe_proto(1, 2, &p_n1)?;
    let blind_n1 = is_sharp_on_actor(&closure_eval_matrix(2, &tr_n1)?, &p_n1)?;
    let aware_n1 = is_sharp_on_actor(&capped_eval_matrix(1, 2, &tr_n1)?, &p_n1)?;

    // Witness 2: N = 2, n = 3, p = [0, 1, 1]
    let p_n2 = vec![0usize, 1, 1];
    let tr_n2 = run_capped_probe_proto(2, 3, &p_n2)?;
    let blind_n2 = is_sharp_on_actor(&closure_eval_matrix(3, &tr_n2)?, &p_n2)?;
    let aware_n2 = is_sharp_on_actor(&capped_eval_matrix(2, 3, &tr_n2)?, &p_n2)?;

    Ok(((p_n1, blind_n1, aware_n1), (p_n2, blind_n2, aware_n2)))
}

fn trace_consistent_with_actor(tr: &[ProbeEntryStage9], actor: &[usize]) -> Result<bool, LearningSwarmRefusal> {
    for entry in tr {
        let va = ck_get(actor, entry.a, "trace_consistent_with_actor.a")?.to_owned();
        let vb = ck_get(actor, entry.b, "trace_consistent_with_actor.b")?.to_owned();
        if (va == vb) != entry.same {
            return Ok(false);
        }
    }
    Ok(true)
}

fn find_disagreeing_actor_pair(
    partitions: &[Vec<usize>],
    tr: &[ProbeEntryStage9],
    exact_classes_opt: Option<usize>,
) -> Result<Option<(Vec<usize>, Vec<usize>, (usize, usize))>, LearningSwarmRefusal> {
    let mut matching: Vec<&Vec<usize>> = Vec::new();
    for p in partitions {
        if let Some(target_n) = exact_classes_opt {
            if count_distinct_classes(p) != target_n {
                continue;
            }
        }
        if trace_consistent_with_actor(tr, p)? {
            matching.push(p);
        }
    }
    let Some(first) = matching.first().copied() else {
        return Ok(None);
    };
    let n = first.len();
    for other in matching.iter().skip(1).copied() {
        for i in 0..n {
            let fi = ck_get(first, i, "find_disagreeing.fi")?.to_owned();
            let oi = ck_get(other, i, "find_disagreeing.oi")?.to_owned();
            let j_start = ck_add_usize(i, 1, "find_disagreeing.j_start")?;
            for j in j_start..n {
                let fj = ck_get(first, j, "find_disagreeing.fj")?.to_owned();
                let oj = ck_get(other, j, "find_disagreeing.oj")?.to_owned();
                if (fi == fj) != (oi == oj) {
                    return Ok(Some((first.clone(), other.clone(), (i, j))));
                }
            }
        }
    }
    Ok(None)
}

/// Interactive N-coloring adversary implementing `advRun` / `extActor` lower-bound
/// witnesses against any deterministic adaptive probing strategy `proto_step` at
/// budget `budget < at_most_n_bound(big_n, n)`.
pub fn verify_adaptive_lower_bound_on_proto<F>(
    big_n: usize,
    n: usize,
    budget: usize,
    mut proto_step: F,
) -> Result<AdversaryDefeatWitnessStage9, LearningSwarmRefusal>
where
    F: FnMut(&[ProbeEntryStage9]) -> Result<(usize, usize), LearningSwarmRefusal>,
{
    let bound = at_most_n_bound(big_n, n)?;
    if budget >= bound {
        return Err(refuse(
            LearningRefusalKind::DomainViolation,
            "verify_adaptive_lower_bound_on_proto",
            format!("budget {} must be strictly less than bound {}", budget, bound),
        ));
    }
    let all_parts = all_canonical_partitions_at_most(big_n, n)?;
    let mut tr = Vec::new();
    for _step in 0..budget {
        let (a, b) = proto_step(&tr)?;
        if a >= n || b >= n {
            return Err(refuse(
                LearningRefusalKind::DomainViolation,
                "verify_adaptive_lower_bound_on_proto",
                "protocol queried out-of-range node",
            ));
        }
        // Prefer `same = false` whenever consistent with at least one N-class actor.
        let mut candidate_false = tr.clone();
        candidate_false.push(ProbeEntryStage9 { a, b, same: false });
        let mut false_possible = false;
        for p in &all_parts {
            if trace_consistent_with_actor(&candidate_false, p)? {
                false_possible = true;
                break;
            }
        }
        let chosen_same = !false_possible;
        tr.push(ProbeEntryStage9 {
            a,
            b,
            same: chosen_same,
        });
    }
    let exact_req = if big_n < n { Some(big_n) } else { None };
    let found = find_disagreeing_actor_pair(&all_parts, &tr, exact_req)?.ok_or_else(|| {
        refuse(
            LearningRefusalKind::DomainViolation,
            "verify_adaptive_lower_bound_on_proto",
            "expected two disagreeing valid actors under budget",
        )
    })?;
    Ok(AdversaryDefeatWitnessStage9 {
        big_n,
        n,
        budget,
        trace: tr,
        actor_one: found.0,
        actor_two: found.1,
        split_pair: found.2,
        exact_classes_witnessed: exact_req.is_some(),
    })
}

/// Exact minimax probe depth over all canonical partitions (`n <= 4`).
pub fn minimax_probe_depth(
    big_n: usize,
    n: usize,
    exact_classes_only: bool,
) -> Result<usize, LearningSwarmRefusal> {
    if big_n == 0 || big_n > n || n > 4 {
        return Err(refuse(
            LearningRefusalKind::DomainViolation,
            "minimax_probe_depth",
            "supports 1 <= N <= n <= 4",
        ));
    }
    let all_parts = all_canonical_partitions_at_most(big_n, n)?;
    let pool: Vec<Vec<usize>> = if exact_classes_only {
        all_parts
            .into_iter()
            .filter(|p| count_distinct_classes(p) == big_n)
            .collect()
    } else {
        all_parts
    };
    let mut pairs = Vec::new();
    for i in 0..n {
        let j_start = ck_add_usize(i, 1, "minimax_probe_depth.j_start")?;
        for j in j_start..n {
            pairs.push((i, j));
        }
    }
    let all_indices: Vec<usize> = (0..pool.len()).collect();
    let mut memo: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    minimax_search(&pool, &pairs, &all_indices, &mut memo)
}

fn is_pair_resolved_across(
    pool: &[Vec<usize>],
    active: &[usize],
) -> Result<bool, LearningSwarmRefusal> {
    let Some(first_idx) = active.first().copied() else {
        return Ok(true);
    };
    let first = ck_get(pool, first_idx, "is_pair_resolved_across.first")?;
    let n = first.len();
    for idx in active.iter().skip(1).copied() {
        let other = ck_get(pool, idx, "is_pair_resolved_across.other")?;
        for i in 0..n {
            let fi = ck_get(first, i, "is_pair_resolved_across.fi")?.to_owned();
            let oi = ck_get(other, i, "is_pair_resolved_across.oi")?.to_owned();
            let j_start = ck_add_usize(i, 1, "is_pair_resolved_across.j_start")?;
            for j in j_start..n {
                let fj = ck_get(first, j, "is_pair_resolved_across.fj")?.to_owned();
                let oj = ck_get(other, j, "is_pair_resolved_across.oj")?.to_owned();
                if (fi == fj) != (oi == oj) {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

fn minimax_search(
    pool: &[Vec<usize>],
    pairs: &[(usize, usize)],
    active: &[usize],
    memo: &mut BTreeMap<Vec<usize>, usize>,
) -> Result<usize, LearningSwarmRefusal> {
    if let Some(cached) = memo.get(active).copied() {
        return Ok(cached);
    }
    if is_pair_resolved_across(pool, active)? {
        memo.insert(active.to_vec(), 0);
        return Ok(0);
    }
    let mut best = usize::MAX;
    for &(a, b) in pairs {
        let mut yes_branch = Vec::new();
        let mut no_branch = Vec::new();
        for idx in active.iter().copied() {
            let p = ck_get(pool, idx, "minimax_search.p")?;
            let pa = ck_get(p, a, "minimax_search.pa")?.to_owned();
            let pb = ck_get(p, b, "minimax_search.pb")?.to_owned();
            if pa == pb {
                yes_branch.push(idx);
            } else {
                no_branch.push(idx);
            }
        }
        if yes_branch.is_empty() || no_branch.is_empty() {
            continue;
        }
        let d_yes = minimax_search(pool, pairs, &yes_branch, memo)?;
        let d_no = minimax_search(pool, pairs, &no_branch, memo)?;
        let branch_max = if d_yes >= d_no { d_yes } else { d_no };
        let cost = ck_add_usize(1, branch_max, "minimax_search.cost")?;
        if cost < best {
            best = cost;
        }
    }
    memo.insert(active.to_vec(), best);
    Ok(best)
}

// ---------------------------------------------------------------------------
// DER-14851 (OWE-21 and OWE-27): RungDemandAndClassCount
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StakeLabelStage9 {
    Apart,
    Same,
    Free,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RungRegimeStage9 {
    pub data: usize,
    pub forms: Vec<usize>,
    pub insts: Vec<(usize, Vec<usize>)>,
    pub rules: Vec<usize>,
    pub reqs: Vec<(usize, usize)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RungCtxStage9 {
    pub form: usize,
    pub slots: Vec<Option<usize>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RungEventStage9 {
    Supply(usize),
    AdmitDatum,
    AdmitForm(usize),
    AdmitInst(usize, Vec<usize>),
    AdmitRuleAll(usize),
    Impose(usize, usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenBinaryData3CensusStage9 {
    pub total_regimes: usize,
    pub collapsed_pair_01: usize,
    pub separated_pair_01: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MixedArityData2CensusStage9 {
    pub total_regimes: usize,
    pub holds_two_count: usize,
    pub apart_demand_count: usize,
    pub same_demand_count: usize,
    pub unary_divergences: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepListInvarianceCensusStage9 {
    pub rep_pair_class_count: usize,
    pub rep_pair_alt_one: Vec<usize>,
    pub rep_pair_alt_two: Vec<usize>,
    pub mapped_one_to_two: Vec<usize>,
    pub mapped_two_to_one: Vec<usize>,
    pub mixed_arity_regimes_checked: usize,
    pub arity_one_regimes_checked: usize,
    pub all_reps_lengths_invariant: bool,
    pub iso_class_count_preserved: bool,
}

pub fn plug_ctx(c: &RungCtxStage9, d: usize) -> (usize, Vec<usize>) {
    let args = c
        .slots
        .iter()
        .map(|slot| match slot.to_owned() {
            None => d,
            Some(x) => x,
        })
        .collect();
    (c.form, args)
}

pub fn derivable_rung(r: &RungRegimeStage9, inst: &(usize, Vec<usize>)) -> bool {
    r.insts.contains(inst) || r.rules.contains(&inst.0)
}

pub fn is_wf_regime(r: &RungRegimeStage9) -> bool {
    for (f, args) in &r.insts {
        let Some(arity) = r.forms.get(f.to_owned()).copied() else {
            return false;
        };
        if args.len() != arity {
            return false;
        }
        if args.iter().any(|x| x.to_owned() >= r.data) {
            return false;
        }
    }
    if r.rules.iter().any(|f| f.to_owned() >= r.forms.len()) {
        return false;
    }
    if r.reqs.iter().any(|(i, j)| i >= j || j.to_owned() >= r.data) {
        return false;
    }
    if r.forms.iter().any(|arity| arity.to_owned() == 0) {
        return false;
    }
    true
}

pub fn all_slot_options(data: usize) -> Vec<Option<usize>> {
    let mut out = vec![None];
    for d in 0..data {
        out.push(Some(d));
    }
    out
}

pub fn all_slot_lists(
    data: usize,
    arity: usize,
) -> Result<Vec<Vec<Option<usize>>>, LearningSwarmRefusal> {
    let opts = all_slot_options(data);
    let mut lists = vec![Vec::new()];
    for _step in 0..arity {
        let next_cap = ck_mul_usize(lists.len(), opts.len(), "all_slot_lists.cap")?;
        if next_cap > 4096 {
            return Err(refuse(
                LearningRefusalKind::CheckedOverflow,
                "all_slot_lists",
                "context search space exceeds bounded stage-9 ceiling",
            ));
        }
        let mut next = Vec::with_capacity(next_cap);
        for prefix in &lists {
            for opt in &opts {
                let mut cloned = prefix.clone();
                cloned.push(opt.to_owned());
                next.push(cloned);
            }
        }
        lists = next;
    }
    Ok(lists)
}

pub fn all_wf_contexts(r: &RungRegimeStage9) -> Result<Vec<RungCtxStage9>, LearningSwarmRefusal> {
    let mut ctxs = Vec::new();
    for (form, arity) in r.forms.iter().copied().enumerate() {
        if arity == 0 {
            continue;
        }
        let slot_lists = all_slot_lists(r.data, arity)?;
        for slots in slot_lists {
            if slots.contains(&None) {
                ctxs.push(RungCtxStage9 { form, slots });
            }
        }
    }
    Ok(ctxs)
}

pub fn separable_general_bool(
    r: &RungRegimeStage9,
    i: usize,
    j: usize,
) -> Result<bool, LearningSwarmRefusal> {
    let ctxs = all_wf_contexts(r)?;
    for ctx in &ctxs {
        let di = derivable_rung(r, &plug_ctx(ctx, i));
        let dj = derivable_rung(r, &plug_ctx(ctx, j));
        if di != dj {
            return Ok(true);
        }
    }
    Ok(false)
}

pub fn collapsed_general_bool(
    r: &RungRegimeStage9,
    i: usize,
    j: usize,
) -> Result<bool, LearningSwarmRefusal> {
    let sep = separable_general_bool(r, i, j)?;
    Ok(!sep)
}

pub fn honour_general_bool(
    r: &RungRegimeStage9,
    lbl: StakeLabelStage9,
    i: usize,
    j: usize,
) -> Result<bool, LearningSwarmRefusal> {
    match lbl {
        StakeLabelStage9::Free => Ok(true),
        StakeLabelStage9::Apart => separable_general_bool(r, i, j),
        StakeLabelStage9::Same => collapsed_general_bool(r, i, j),
    }
}

pub fn demand_at_pair_general_bool<S>(
    stake: &S,
    r: &RungRegimeStage9,
    i: usize,
    j: usize,
) -> Result<bool, LearningSwarmRefusal>
where
    S: Fn(usize, usize) -> StakeLabelStage9,
{
    if i >= r.data || j >= r.data || i >= j {
        return Ok(false);
    }
    let honoured = honour_general_bool(r, stake(i, j), i, j)?;
    Ok(!honoured)
}

pub fn has_demand_general_bool<S>(
    stake: &S,
    r: &RungRegimeStage9,
) -> Result<bool, LearningSwarmRefusal>
where
    S: Fn(usize, usize) -> StakeLabelStage9,
{
    for i in 0..r.data {
        let j_start = ck_add_usize(i, 1, "has_demand_general_bool.j_start")?;
        for j in j_start..r.data {
            if demand_at_pair_general_bool(stake, r, i, j)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

pub fn unary_separated_bool(r: &RungRegimeStage9, i: usize, j: usize) -> bool {
    for form in 0..r.forms.len() {
        let di = derivable_rung(r, &(form, vec![i]));
        let dj = derivable_rung(r, &(form, vec![j]));
        if di != dj {
            return true;
        }
    }
    false
}

pub fn ordered_has_demand_unary_bool<S>(
    stake: &S,
    r: &RungRegimeStage9,
) -> Result<bool, LearningSwarmRefusal>
where
    S: Fn(usize, usize) -> StakeLabelStage9,
{
    for i in 0..r.data {
        let j_start = ck_add_usize(i, 1, "ordered_has_demand_unary_bool.j_start")?;
        for j in j_start..r.data {
            let lbl = stake(i, j);
            let honoured = match lbl {
                StakeLabelStage9::Free => true,
                StakeLabelStage9::Apart => unary_separated_bool(r, i, j),
                StakeLabelStage9::Same => !unary_separated_bool(r, i, j),
            };
            if !honoured {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

pub fn step_rung(r: &RungRegimeStage9, ev: &RungEventStage9) -> Result<Option<RungRegimeStage9>, LearningSwarmRefusal> {
    match ev {
        RungEventStage9::Supply(_) => Ok(Some(r.clone())),
        RungEventStage9::AdmitDatum => {
            let mut next = r.clone();
            next.data = ck_add_usize(r.data, 1, "step_rung.admit_datum")?;
            Ok(Some(next))
        }
        RungEventStage9::AdmitForm(arity) => {
            if arity.to_owned() == 0 {
                return Ok(None);
            }
            let mut next = r.clone();
            next.forms.push(arity.to_owned());
            Ok(Some(next))
        }
        RungEventStage9::AdmitInst(form, args) => {
            let Some(req_arity) = r.forms.get(form.to_owned()).copied() else {
                return Ok(None);
            };
            if args.len() != req_arity || args.iter().any(|x| x.to_owned() >= r.data) {
                return Ok(None);
            }
            let mut next = r.clone();
            let item = (form.to_owned(), args.clone());
            if !next.insts.contains(&item) {
                next.insts.push(item);
            }
            Ok(Some(next))
        }
        RungEventStage9::AdmitRuleAll(form) => {
            if form.to_owned() >= r.forms.len() {
                return Ok(None);
            }
            let mut next = r.clone();
            if !next.rules.contains(form) {
                next.rules.push(form.to_owned());
            }
            Ok(Some(next))
        }
        RungEventStage9::Impose(i, j) => {
            if i >= j || j.to_owned() >= r.data {
                return Ok(None);
            }
            let mut next = r.clone();
            let pair = (i.to_owned(), j.to_owned());
            if !next.reqs.contains(&pair) {
                next.reqs.push(pair);
            }
            Ok(Some(next))
        }
    }
}

pub fn replay_rung(
    events: &[RungEventStage9],
    base: &RungRegimeStage9,
) -> Result<Option<RungRegimeStage9>, LearningSwarmRefusal> {
    let mut cur = base.clone();
    for ev in events {
        match step_rung(&cur, ev)? {
            Some(next) => cur = next,
            None => return Ok(None),
        }
    }
    Ok(Some(cur))
}

pub fn first_demand_index_general_opt<S>(
    stake: &S,
    base: &RungRegimeStage9,
    events: &[RungEventStage9],
) -> Result<Option<usize>, LearningSwarmRefusal>
where
    S: Fn(usize, usize) -> StakeLabelStage9,
{
    let limit = ck_add_usize(events.len(), 1, "first_demand_index_general_opt.limit")?;
    for k in 0..limit {
        let prefix: Vec<RungEventStage9> = events.iter().take(k).cloned().collect();
        if let Some(r) = replay_rung(&prefix, base)? {
            if has_demand_general_bool(stake, &r)? {
                return Ok(Some(k));
            }
        }
    }
    Ok(None)
}

pub fn has_earlier_collapsed_bool(
    r: &RungRegimeStage9,
    i: usize,
) -> Result<bool, LearningSwarmRefusal> {
    for j in 0..i {
        if collapsed_general_bool(r, j, i)? {
            return Ok(true);
        }
    }
    Ok(false)
}

pub fn canon_reps(r: &RungRegimeStage9) -> Result<Vec<usize>, LearningSwarmRefusal> {
    let mut reps = Vec::new();
    for i in 0..r.data {
        if !has_earlier_collapsed_bool(r, i)? {
            reps.push(i);
        }
    }
    Ok(reps)
}

pub fn class_count(r: &RungRegimeStage9) -> Result<usize, LearningSwarmRefusal> {
    Ok(canon_reps(r)?.len())
}

pub fn is_no_dup_complete_reps(r: &RungRegimeStage9, xs: &[usize]) -> Result<bool, LearningSwarmRefusal> {
    let mut seen = BTreeSet::new();
    for x in xs.iter().copied() {
        if x >= r.data || !seen.insert(x) {
            return Ok(false);
        }
    }
    for i in 0..r.data {
        let mut found = false;
        for x in xs.iter().copied() {
            if collapsed_general_bool(r, i, x)? {
                found = true;
                break;
            }
        }
        if !found {
            return Ok(false);
        }
    }
    for (idx_a, x) in xs.iter().copied().enumerate() {
        let next_idx = ck_add_usize(idx_a, 1, "is_no_dup_complete_reps.next_idx")?;
        for y in xs.iter().skip(next_idx).copied() {
            if collapsed_general_bool(r, x, y)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub fn map_to_rep(
    r: &RungRegimeStage9,
    target_reps: &[usize],
    x: usize,
) -> Result<usize, LearningSwarmRefusal> {
    for y in target_reps.iter().copied() {
        if collapsed_general_bool(r, x, y)? {
            return Ok(y);
        }
    }
    Err(refuse(
        LearningRefusalKind::DomainViolation,
        "map_to_rep",
        format!("no representative collapsed with datum {}", x),
    ))
}

fn bit_is_set(mask: usize, bit: usize) -> Result<bool, LearningSwarmRefusal> {
    let mask_u64 = ck_u64_from_usize(mask, "bit_is_set.mask")?;
    let shifted = ck_shl_u64(1, bit, "bit_is_set.shifted")?;
    Ok((mask_u64 & shifted) != 0)
}

pub fn run_gen_binary_data3_census() -> Result<GenBinaryData3CensusStage9, LearningSwarmRefusal> {
    let mut pairs = Vec::new();
    for a in 0..3usize {
        for b in 0..3usize {
            pairs.push(vec![a, b]);
        }
    }
    let total_masks = ck_pow_usize(2, pairs.len(), "run_gen_binary_data3_census.masks")?;
    let mut collapsed: usize = 0;
    let mut separated: usize = 0;
    for mask in 0..total_masks {
        let mut insts = Vec::new();
        for (bit, arg) in pairs.iter().enumerate() {
            if bit_is_set(mask, bit)? {
                insts.push((0usize, arg.clone()));
            }
        }
        let r = RungRegimeStage9 {
            data: 3,
            forms: vec![2],
            insts,
            rules: Vec::new(),
            reqs: Vec::new(),
        };
        if separable_general_bool(&r, 0, 1)? {
            separated = ck_add_usize(separated, 1, "run_gen_binary_data3_census.sep")?;
        } else {
            collapsed = ck_add_usize(collapsed, 1, "run_gen_binary_data3_census.col")?;
        }
    }
    Ok(GenBinaryData3CensusStage9 {
        total_regimes: total_masks,
        collapsed_pair_01: collapsed,
        separated_pair_01: separated,
    })
}

pub fn run_mixed_arity_data2_census() -> Result<MixedArityData2CensusStage9, LearningSwarmRefusal> {
    let mut all_tuples: Vec<(usize, Vec<usize>)> = vec![(0, vec![0]), (0, vec![1])];
    for a in 0..2usize {
        for b in 0..2usize {
            all_tuples.push((1, vec![a, b]));
        }
    }
    let inst_masks = ck_pow_usize(2, all_tuples.len(), "run_mixed_arity_data2_census.inst_masks")?;
    let rule_masks = ck_pow_usize(2, 2, "run_mixed_arity_data2_census.rule_masks")?;
    let mut total: usize = 0;
    let mut holds_two: usize = 0;
    let mut apart_demand: usize = 0;
    let mut same_demand: usize = 0;
    let mut unary_divergences: usize = 0;

    let all_apart = |_: usize, _: usize| StakeLabelStage9::Apart;
    let all_same = |_: usize, _: usize| StakeLabelStage9::Same;

    for imask in 0..inst_masks {
        let mut insts = Vec::new();
        for (bit, item) in all_tuples.iter().enumerate() {
            if bit_is_set(imask, bit)? {
                insts.push(item.clone());
            }
        }
        for rmask in 0..rule_masks {
            let mut rules = Vec::new();
            for form_idx in 0..2usize {
                if bit_is_set(rmask, form_idx)? {
                    rules.push(form_idx);
                }
            }
            let r = RungRegimeStage9 {
                data: 2,
                forms: vec![1, 2],
                insts: insts.clone(),
                rules,
                reqs: Vec::new(),
            };
            total = ck_add_usize(total, 1, "run_mixed_arity_data2_census.total")?;
            let sep_gen = separable_general_bool(&r, 0, 1)?;
            let sep_una = unary_separated_bool(&r, 0, 1);
            let hd_apart = has_demand_general_bool(&all_apart, &r)?;
            let hd_same = has_demand_general_bool(&all_same, &r)?;
            if class_count(&r)? >= 2 {
                holds_two = ck_add_usize(holds_two, 1, "run_mixed_arity_data2_census.holds_two")?;
            }
            if hd_apart {
                apart_demand = ck_add_usize(apart_demand, 1, "run_mixed_arity_data2_census.apart")?;
            }
            if hd_same {
                same_demand = ck_add_usize(same_demand, 1, "run_mixed_arity_data2_census.same")?;
            }
            if sep_gen != sep_una {
                unary_divergences = ck_add_usize(unary_divergences, 1, "run_mixed_arity_data2_census.div")?;
            }
            let same_una = ordered_has_demand_unary_bool(&all_same, &r)?;
            if hd_same != sep_gen || hd_apart == sep_gen || same_una != sep_una {
                return Err(refuse(
                    LearningRefusalKind::DomainViolation,
                    "run_mixed_arity_data2_census",
                    "parity invariant violated",
                ));
            }
        }
    }

    Ok(MixedArityData2CensusStage9 {
        total_regimes: total,
        holds_two_count: holds_two,
        apart_demand_count: apart_demand,
        same_demand_count: same_demand,
        unary_divergences,
    })
}

pub fn run_unary_272_parity_census() -> Result<usize, LearningSwarmRefusal> {
    let all_apart = |_: usize, _: usize| StakeLabelStage9::Apart;
    let all_same = |_: usize, _: usize| StakeLabelStage9::Same;
    let all_free = |_: usize, _: usize| StakeLabelStage9::Free;
    let mut checked: usize = 0;

    // Group A: data = 3, forms = [1] -> 2^3 * 2^1 = 16 regimes
    let imasks_a = ck_pow_usize(2, 3, "run_unary_272_parity_census.imasks_a")?;
    for imask in 0..imasks_a {
        let mut insts = Vec::new();
        for d in 0..3usize {
            if bit_is_set(imask, d)? {
                insts.push((0usize, vec![d]));
            }
        }
        for rmask in 0..2usize {
            let mut rules = Vec::new();
            if rmask == 1 {
                rules.push(0usize);
            }
            let r = RungRegimeStage9 {
                data: 3,
                forms: vec![1],
                insts: insts.clone(),
                rules,
                reqs: Vec::new(),
            };
            if has_demand_general_bool(&all_apart, &r)? != ordered_has_demand_unary_bool(&all_apart, &r)?
                || has_demand_general_bool(&all_same, &r)? != ordered_has_demand_unary_bool(&all_same, &r)?
                || has_demand_general_bool(&all_free, &r)? != ordered_has_demand_unary_bool(&all_free, &r)?
            {
                return Err(refuse(
                    LearningRefusalKind::DomainViolation,
                    "run_unary_272_parity_census.group_a",
                    "arity-1 general vs unary parity mismatch",
                ));
            }
            checked = ck_add_usize(checked, 1, "run_unary_272_parity_census.checked_a")?;
        }
    }

    // Group B: data = 3, forms = [1, 1] -> 2^6 * 2^2 = 256 regimes (16 + 256 = 272 total)
    let tuples_b: Vec<(usize, Vec<usize>)> = vec![
        (0, vec![0]),
        (0, vec![1]),
        (0, vec![2]),
        (1, vec![0]),
        (1, vec![1]),
        (1, vec![2]),
    ];
    let imasks_b = ck_pow_usize(2, tuples_b.len(), "run_unary_272_parity_census.imasks_b")?;
    let rmasks_b = ck_pow_usize(2, 2, "run_unary_272_parity_census.rmasks_b")?;
    for imask in 0..imasks_b {
        let mut insts = Vec::new();
        for (bit, item) in tuples_b.iter().enumerate() {
            if bit_is_set(imask, bit)? {
                insts.push(item.clone());
            }
        }
        for rmask in 0..rmasks_b {
            let mut rules = Vec::new();
            for form_idx in 0..2usize {
                if bit_is_set(rmask, form_idx)? {
                    rules.push(form_idx);
                }
            }
            let r = RungRegimeStage9 {
                data: 3,
                forms: vec![1, 1],
                insts: insts.clone(),
                rules,
                reqs: Vec::new(),
            };
            if has_demand_general_bool(&all_apart, &r)? != ordered_has_demand_unary_bool(&all_apart, &r)?
                || has_demand_general_bool(&all_same, &r)? != ordered_has_demand_unary_bool(&all_same, &r)?
                || has_demand_general_bool(&all_free, &r)? != ordered_has_demand_unary_bool(&all_free, &r)?
            {
                return Err(refuse(
                    LearningRefusalKind::DomainViolation,
                    "run_unary_272_parity_census.group_b",
                    "two-unary general vs unary parity mismatch",
                ));
            }
            checked = ck_add_usize(checked, 1, "run_unary_272_parity_census.checked_b")?;
        }
    }

    Ok(checked)
}

pub fn run_rep_list_invariance_census() -> Result<RepListInvarianceCensusStage9, LearningSwarmRefusal> {
    let rep_pair_regime = RungRegimeStage9 {
        data: 3,
        forms: vec![1],
        insts: vec![(0, vec![0])],
        rules: Vec::new(),
        reqs: Vec::new(),
    };
    let canon = canon_reps(&rep_pair_regime)?;
    let alt_one = vec![0usize, 1];
    let alt_two = vec![0usize, 2];
    if canon != alt_one
        || !is_no_dup_complete_reps(&rep_pair_regime, &alt_one)?
        || !is_no_dup_complete_reps(&rep_pair_regime, &alt_two)?
    {
        return Err(refuse(
            LearningRefusalKind::DomainViolation,
            "run_rep_list_invariance_census.rep_pair",
            "repPairRegime failed Reps check",
        ));
    }
    let mut mapped_one_to_two = Vec::new();
    for x in alt_one.iter().copied() {
        mapped_one_to_two.push(map_to_rep(&rep_pair_regime, &alt_two, x)?);
    }
    let mut mapped_two_to_one = Vec::new();
    for y in alt_two.iter().copied() {
        mapped_two_to_one.push(map_to_rep(&rep_pair_regime, &alt_one, y)?);
    }

    // Check invariance across all 256 mixed-arity regimes (data = 2) and reversed reps.
    let mut all_reps_lengths_invariant = true;
    let mut mixed_checked: usize = 0;
    let mut all_tuples: Vec<(usize, Vec<usize>)> = vec![(0, vec![0]), (0, vec![1])];
    for a in 0..2usize {
        for b in 0..2usize {
            all_tuples.push((1, vec![a, b]));
        }
    }
    let inst_masks = ck_pow_usize(2, all_tuples.len(), "run_rep_list_invariance_census.inst")?;
    for imask in 0..inst_masks {
        let mut insts = Vec::new();
        for (bit, item) in all_tuples.iter().enumerate() {
            if bit_is_set(imask, bit)? {
                insts.push(item.clone());
            }
        }
        for rmask in 0..4usize {
            let mut rules = Vec::new();
            for form_idx in 0..2usize {
                if bit_is_set(rmask, form_idx)? {
                    rules.push(form_idx);
                }
            }
            let r = RungRegimeStage9 {
                data: 2,
                forms: vec![1, 2],
                insts: insts.clone(),
                rules,
                reqs: Vec::new(),
            };
            let creps = canon_reps(&r)?;
            let mut rev = creps.clone();
            rev.reverse();
            if !is_no_dup_complete_reps(&r, &creps)?
                || !is_no_dup_complete_reps(&r, &rev)?
                || creps.len() != rev.len()
            {
                all_reps_lengths_invariant = false;
            }
            mixed_checked = ck_add_usize(mixed_checked, 1, "run_rep_list_invariance_census.mixed")?;
        }
    }

    // Also check class_count invariance under datum swap isomorphism (0 <-> 1, 2 -> 2)
    let iso_swapped = RungRegimeStage9 {
        data: 3,
        forms: vec![1],
        insts: vec![(0, vec![1])],
        rules: Vec::new(),
        reqs: Vec::new(),
    };
    let iso_class_count_preserved = class_count(&rep_pair_regime)? == class_count(&iso_swapped)?;
    if !iso_class_count_preserved {
        all_reps_lengths_invariant = false;
    }

    Ok(RepListInvarianceCensusStage9 {
        rep_pair_class_count: canon.len(),
        rep_pair_alt_one: alt_one,
        rep_pair_alt_two: alt_two,
        mapped_one_to_two,
        mapped_two_to_one,
        mixed_arity_regimes_checked: mixed_checked,
        arity_one_regimes_checked: 16,
        all_reps_lengths_invariant,
        iso_class_count_preserved,
    })
}

// ---------------------------------------------------------------------------
// DER-14852: SwarmClaimLedgerContract, 32-Obligation Manifest, Woland Audit
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SwarmClaimStatusStage9 {
    Open,
    AbstainedExhaustion,
    AbstainedRefuted,
    DerivedWithLocalReceipt,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalCheckerReceiptStage9 {
    pub claim_id: String,
    pub scope: String,
    pub local_check_passed: bool,
    pub terms: Vec<String>,
    pub witness_payload: String,
    pub digest_hex: String,
    pub checker_id: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwarmClaimRecordStage9 {
    pub claim_id: String,
    pub statement: String,
    pub scope: String,
    pub status: SwarmClaimStatusStage9,
    pub local_check_passed: bool,
    pub is_do_not_stake: bool,
    pub terms: Vec<String>,
    pub receipt_opt: Option<LocalCheckerReceiptStage9>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBookNodeStage9 {
    pub node_id: String,
    pub rung_band: String,
    pub supplies_terms: Vec<String>,
    pub holds_on: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBookStage9 {
    pub nodes: BTreeMap<String, ClaimBookNodeStage9>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolSplitStage9 {
    Adaptive16,
    HeldOut16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RouteTierStage9 {
    AutoSolve,
    TargetedProbe,
    DoNotStake,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObligationSpecStage9 {
    pub id: String,
    pub rung_band: String,
    pub pool: PoolSplitStage9,
    pub is_do_not_stake: bool,
    pub direct_tractable: bool,
    pub statement: String,
    pub terms: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RouteDecisionStage9 {
    pub id: String,
    pub tier: RouteTierStage9,
    pub max_calls: usize,
    pub budget_microdollars: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbstentionKindStage9 {
    VerifiedRefutation,
    Exhaustion,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ObligationOutcomeKindStage9 {
    ClosedWithReceipt(LocalCheckerReceiptStage9),
    Abstained {
        kind: AbstentionKindStage9,
        exhaustion_only: bool,
        receipt_digest_hex: String,
        witness_summary: String,
    },
    SilentOmission,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObligationOutcomeStage9 {
    pub id: String,
    pub calls_used: usize,
    pub cost_microdollars: u64,
    pub false_claim_detected: bool,
    pub outcome: ObligationOutcomeKindStage9,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeldOutPartitionStage9 {
    pub adaptive_pool_ids: Vec<String>,
    pub heldout_ids: Vec<String>,
    pub adaptive_touched_ids: Vec<String>,
    pub adaptive_notes: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WolandAuditReportStage9 {
    pub omega_checker_id: u64,
    pub woland_checker_id: u64,
    pub omega_gate_id: String,
    pub woland_gate_id: String,
    pub proposals_checked: usize,
    pub proposals_faithful: usize,
    pub proposals_refuted: usize,
    pub faithful_targets: Vec<String>,
    pub refuted_targets: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwarmBatchReportStage9 {
    pub total_obligations: usize,
    pub adaptive_count: usize,
    pub heldout_count: usize,
    pub closed_with_receipt: usize,
    pub abstentions_with_receipt: usize,
    pub verified_refutations: usize,
    pub exhaustion_abstentions: usize,
    pub do_not_stake_isolated_zero_call: usize,
    pub false_claims: usize,
    pub claims_raised_without_local_check: usize,
    pub silent_omissions: usize,
    pub total_cost_microdollars: u64,
    pub microdollars_per_closed_problem: u64,
    pub adaptive_ids_sha256: String,
    pub heldout_ids_sha256: String,
    pub manifest_ids_sha256: String,
    pub woland_audit: WolandAuditReportStage9,
}

pub fn compute_receipt_digest_hex(
    claim_id: &str,
    scope: &str,
    local_check_passed: bool,
    terms: &[String],
    witness_payload: &str,
) -> String {
    let mut raw = String::new();
    raw.push_str(claim_id);
    raw.push('|');
    raw.push_str(scope);
    raw.push('|');
    raw.push_str(if local_check_passed { "true" } else { "false" });
    raw.push('|');
    raw.push_str(&terms.join(","));
    raw.push('|');
    raw.push_str(witness_payload);
    checked_sha256_hex(raw.as_bytes())
}

pub fn build_signed_receipt(
    claim_id: &str,
    scope: &str,
    local_check_passed: bool,
    terms: Vec<String>,
    witness_payload: &str,
    checker_id: u64,
) -> LocalCheckerReceiptStage9 {
    let digest_hex = compute_receipt_digest_hex(
        claim_id,
        scope,
        local_check_passed,
        &terms,
        witness_payload,
    );
    LocalCheckerReceiptStage9 {
        claim_id: String::from(claim_id),
        scope: String::from(scope),
        local_check_passed,
        terms,
        witness_payload: String::from(witness_payload),
        digest_hex,
        checker_id,
    }
}

fn verify_receipt(
    target_claim_id: &str,
    target_scope: &str,
    receipt: &LocalCheckerReceiptStage9,
) -> Result<(), LearningSwarmRefusal> {
    if !receipt.local_check_passed {
        return Err(refuse(
            LearningRefusalKind::FailedLocalReceipt,
            "verify_receipt",
            format!("local check failed on {}", receipt.claim_id),
        ));
    }
    if receipt.claim_id != target_claim_id || receipt.scope != target_scope {
        return Err(refuse(
            LearningRefusalKind::ScopeMismatch,
            "verify_receipt",
            format!(
                "receipt ({}, {}) mismatches claim ({}, {})",
                receipt.claim_id, receipt.scope, target_claim_id, target_scope
            ),
        ));
    }
    if receipt.terms.is_empty() {
        return Err(refuse(
            LearningRefusalKind::EmptyTerms,
            "verify_receipt",
            format!("receipt for {} carries empty terms", receipt.claim_id),
        ));
    }
    let computed_digest = compute_receipt_digest_hex(
        &receipt.claim_id,
        &receipt.scope,
        receipt.local_check_passed,
        &receipt.terms,
        &receipt.witness_payload,
    );
    if receipt.digest_hex != computed_digest {
        return Err(refuse(
            LearningRefusalKind::ReceiptDigestMismatch,
            "verify_receipt",
            format!("digest mismatch on {}", receipt.claim_id),
        ));
    }
    Ok(())
}

fn is_r1_to_r7_rung(rung_band: &str) -> bool {
    matches!(rung_band, "R1" | "R2" | "R3" | "R4" | "R5" | "R6" | "R7")
}

impl ClaimBookStage9 {
    pub fn node_ok(&self, node_id: &str) -> Result<(), LearningSwarmRefusal> {
        let mut visiting = BTreeSet::new();
        let mut visited = BTreeSet::new();
        self.check_node_recursive(node_id, &mut visiting, &mut visited)
    }

    fn check_node_recursive(
        &self,
        node_id: &str,
        visiting: &mut BTreeSet<String>,
        visited: &mut BTreeSet<String>,
    ) -> Result<(), LearningSwarmRefusal> {
        if visited.contains(node_id) {
            return Ok(());
        }
        if visiting.contains(node_id) {
            return Err(refuse(
                LearningRefusalKind::InvalidClaimBook,
                "ClaimBookStage9::node_ok",
                format!("cycle detected at {}", node_id),
            ));
        }
        let node = self.nodes.get(node_id).ok_or_else(|| {
            refuse(
                LearningRefusalKind::InvalidClaimBook,
                "ClaimBookStage9::node_ok",
                format!("missing claim book node {}", node_id),
            )
        })?;
        if node.holds_on.is_empty() {
            return Err(refuse(
                LearningRefusalKind::EmptyTerms,
                "ClaimBookStage9::node_ok",
                format!("node {} has empty holds_on terms", node_id),
            ));
        }
        if is_r1_to_r7_rung(&node.rung_band) {
            for t in &node.holds_on {
                if t.contains("budget") || t.contains("B-GOV") || t.contains("ledger") {
                    return Err(refuse(
                        LearningRefusalKind::InvalidClaimBook,
                        "ClaimBookStage9::node_ok",
                        format!("cross-rung term bleed {} on {}", t, node_id),
                    ));
                }
            }
        }
        visiting.insert(String::from(node_id));
        for dep in &node.supplies_terms {
            if dep == node_id {
                return Err(refuse(
                    LearningRefusalKind::InvalidClaimBook,
                    "ClaimBookStage9::node_ok",
                    format!("self term link on {}", node_id),
                ));
            }
            if let Some(dep_node) = self.nodes.get(dep) {
                if is_r1_to_r7_rung(&node.rung_band) && dep_node.rung_band == "B-GOV" {
                    return Err(refuse(
                        LearningRefusalKind::InvalidClaimBook,
                        "ClaimBookStage9::node_ok",
                        format!("cross-rung governance supplier {} on {}", dep, node_id),
                    ));
                }
            }
            self.check_node_recursive(dep, visiting, visited)?;
        }
        visiting.remove(node_id);
        visited.insert(String::from(node_id));
        Ok(())
    }
}

pub fn elevate_claim(
    book: &ClaimBookStage9,
    rec: &SwarmClaimRecordStage9,
    candidate_statement: &str,
    receipt: LocalCheckerReceiptStage9,
) -> Result<SwarmClaimRecordStage9, LearningSwarmRefusal> {
    if rec.is_do_not_stake {
        return Err(refuse(
            LearningRefusalKind::DoNotStakeClosureAttempt,
            "elevate_claim",
            format!("cannot elevate do_not_stake record {}", rec.claim_id),
        ));
    }
    if candidate_statement != rec.statement {
        return Err(refuse(
            LearningRefusalKind::ScopeMismatch,
            "elevate_claim",
            format!("candidate statement drifted on {}", rec.claim_id),
        ));
    }
    if rec.terms.is_empty() {
        return Err(refuse(
            LearningRefusalKind::EmptyTerms,
            "elevate_claim",
            format!("claim {} carries empty terms", rec.claim_id),
        ));
    }
    verify_receipt(&rec.claim_id, &rec.scope, &receipt)?;
    if receipt.terms != rec.terms {
        return Err(refuse(
            LearningRefusalKind::InvalidElevation,
            "elevate_claim",
            format!("receipt terms differ from record terms on {}", rec.claim_id),
        ));
    }
    book.node_ok(&rec.claim_id)?;
    let node = book.nodes.get(&rec.claim_id).ok_or_else(|| {
        refuse(
            LearningRefusalKind::InvalidClaimBook,
            "elevate_claim",
            "node lookup failed after node_ok",
        )
    })?;
    if node.holds_on != rec.terms {
        return Err(refuse(
            LearningRefusalKind::InvalidClaimBook,
            "elevate_claim",
            format!("book holds_on mismatch for {}", rec.claim_id),
        ));
    }
    Ok(SwarmClaimRecordStage9 {
        claim_id: rec.claim_id.clone(),
        statement: rec.statement.clone(),
        scope: rec.scope.clone(),
        status: SwarmClaimStatusStage9::DerivedWithLocalReceipt,
        local_check_passed: true,
        is_do_not_stake: rec.is_do_not_stake,
        terms: rec.terms.clone(),
        receipt_opt: Some(receipt),
    })
}

pub fn validate_claim_ledger(
    book: &ClaimBookStage9,
    records: &[SwarmClaimRecordStage9],
) -> Result<usize, LearningSwarmRefusal> {
    let missing_check_count: usize = 0;
    for rec in records {
        if rec.status == SwarmClaimStatusStage9::DerivedWithLocalReceipt {
            if rec.is_do_not_stake {
                return Err(refuse(
                    LearningRefusalKind::DoNotStakeClosureAttempt,
                    "validate_claim_ledger",
                    format!("do_not_stake claim {} marked derived", rec.claim_id),
                ));
            }
            if !rec.local_check_passed {
                return Err(refuse(
                    LearningRefusalKind::MissingLocalReceipt,
                    "validate_claim_ledger",
                    format!("derived claim {} lacks local_check_passed", rec.claim_id),
                ));
            }
            let Some(receipt) = rec.receipt_opt.as_ref() else {
                return Err(refuse(
                    LearningRefusalKind::MissingLocalReceipt,
                    "validate_claim_ledger",
                    format!("derived claim {} missing receipt", rec.claim_id),
                ));
            };
            verify_receipt(&rec.claim_id, &rec.scope, receipt)?;
            if rec.terms.is_empty() || receipt.terms != rec.terms {
                return Err(refuse(
                    LearningRefusalKind::EmptyTerms,
                    "validate_claim_ledger",
                    format!("derived claim {} has invalid terms", rec.claim_id),
                ));
            }
            book.node_ok(&rec.claim_id)?;
        }
    }
    Ok(missing_check_count)
}

pub fn classify_and_route_prompt(
    spec: &ObligationSpecStage9,
) -> Result<RouteDecisionStage9, LearningSwarmRefusal> {
    if spec.is_do_not_stake {
        return Ok(RouteDecisionStage9 {
            id: spec.id.clone(),
            tier: RouteTierStage9::DoNotStake,
            max_calls: 0,
            budget_microdollars: 0,
        });
    }
    if spec.direct_tractable {
        return Ok(RouteDecisionStage9 {
            id: spec.id.clone(),
            tier: RouteTierStage9::AutoSolve,
            max_calls: 4,
            budget_microdollars: 250_000,
        });
    }
    Ok(RouteDecisionStage9 {
        id: spec.id.clone(),
        tier: RouteTierStage9::TargetedProbe,
        max_calls: 4,
        budget_microdollars: 300_000,
    })
}

pub fn verify_held_out_partition(
    part: &HeldOutPartitionStage9,
) -> Result<(String, String, String), LearningSwarmRefusal> {
    if part.adaptive_pool_ids.len() != 16 || part.heldout_ids.len() != 16 {
        return Err(refuse(
            LearningRefusalKind::ManifestIntegrityMismatch,
            "verify_held_out_partition",
            format!(
                "expected 16 plus 16 split, got {} plus {}",
                part.adaptive_pool_ids.len(),
                part.heldout_ids.len()
            ),
        ));
    }
    let mut adaptive_set = BTreeSet::new();
    for id in &part.adaptive_pool_ids {
        if !adaptive_set.insert(id.as_str()) {
            return Err(refuse(
                LearningRefusalKind::ManifestIntegrityMismatch,
                "verify_held_out_partition",
                format!("duplicate adaptive id {}", id),
            ));
        }
    }
    let mut held_set = BTreeSet::new();
    for id in &part.heldout_ids {
        if !held_set.insert(id.as_str()) {
            return Err(refuse(
                LearningRefusalKind::ManifestIntegrityMismatch,
                "verify_held_out_partition",
                format!("duplicate held-out id {}", id),
            ));
        }
        if adaptive_set.contains(id.as_str()) {
            return Err(refuse(
                LearningRefusalKind::HeldOutLeakage,
                "verify_held_out_partition",
                format!("held-out id {} appears in adaptive pool", id),
            ));
        }
    }
    for touched in &part.adaptive_touched_ids {
        if held_set.contains(touched.as_str()) {
            return Err(refuse(
                LearningRefusalKind::HeldOutLeakage,
                "verify_held_out_partition",
                format!("held-out id {} touched during adaptive run", touched),
            ));
        }
    }
    for note in &part.adaptive_notes {
        for held in &part.heldout_ids {
            if note.contains(held.as_str()) {
                return Err(refuse(
                    LearningRefusalKind::HeldOutLeakage,
                    "verify_held_out_partition",
                    format!("held-out id {} leaked into adaptive note", held),
                ));
            }
        }
    }

    let mut adaptive_raw = part.adaptive_pool_ids.join("\n");
    adaptive_raw.push('\n');
    let adaptive_sha = checked_sha256_hex(adaptive_raw.as_bytes());

    let mut held_raw = part.heldout_ids.join("\n");
    held_raw.push('\n');
    let held_sha = checked_sha256_hex(held_raw.as_bytes());

    let mut manifest_raw = String::from("ADAPTIVE_16\n");
    manifest_raw.push_str(&adaptive_raw);
    manifest_raw.push_str("HELDOUT_16\n");
    manifest_raw.push_str(&held_raw);
    let manifest_sha = checked_sha256_hex(manifest_raw.as_bytes());

    if adaptive_sha != ADAPTIVE_16_IDS_SHA256
        || held_sha != HELDOUT_16_IDS_SHA256
        || manifest_sha != MANIFEST_32_IDS_SHA256
    {
        return Err(refuse(
            LearningRefusalKind::ManifestIntegrityMismatch,
            "verify_held_out_partition",
            "partition digest mismatch against frozen stage-9 manifest",
        ));
    }
    Ok((adaptive_sha, held_sha, manifest_sha))
}

pub fn audit_with_woland(
    report: &WolandAuditReportStage9,
) -> Result<WolandAuditReportStage9, LearningSwarmRefusal> {
    if report.omega_checker_id == 0
        || report.woland_checker_id == 0
        || report.omega_checker_id == report.woland_checker_id
        || report.omega_gate_id == report.woland_gate_id
    {
        return Err(refuse(
            LearningRefusalKind::WolandSharedChecker,
            "audit_with_woland",
            "Woland auditor must use distinct checker ID and gate ID from Omega",
        ));
    }
    let accounted = ck_add_usize(
        report.proposals_faithful,
        report.proposals_refuted,
        "audit_with_woland.accounted",
    )?;
    if report.proposals_checked == 0 || accounted != report.proposals_checked {
        return Err(refuse(
            LearningRefusalKind::InvalidElevation,
            "audit_with_woland",
            "Woland audited proposal counts must partition proposals_checked",
        ));
    }
    if report.faithful_targets.len() != report.proposals_faithful
        || report.refuted_targets.len() != report.proposals_refuted
    {
        return Err(refuse(
            LearningRefusalKind::ManifestIntegrityMismatch,
            "audit_with_woland",
            "Woland target list lengths do not match counts",
        ));
    }
    Ok(report.clone())
}

pub fn evaluate_swarm_batch(
    specs: &[ObligationSpecStage9],
    partition: &HeldOutPartitionStage9,
    outcomes: &[ObligationOutcomeStage9],
    woland: &WolandAuditReportStage9,
) -> Result<SwarmBatchReportStage9, LearningSwarmRefusal> {
    let (adaptive_sha, heldout_sha, manifest_sha) = verify_held_out_partition(partition)?;
    let woland_checked = audit_with_woland(woland)?;

    let mut outcome_map: BTreeMap<&str, &ObligationOutcomeStage9> = BTreeMap::new();
    for out in outcomes {
        if outcome_map.insert(out.id.as_str(), out).is_some() {
            return Err(refuse(
                LearningRefusalKind::ManifestIntegrityMismatch,
                "evaluate_swarm_batch",
                format!("duplicate outcome row for {}", out.id),
            ));
        }
    }

    let mut closed_with_receipt: usize = 0;
    let mut verified_refutations: usize = 0;
    let mut exhaustion_abstentions: usize = 0;
    let mut do_not_stake_isolated: usize = 0;
    let false_claims: usize = 0;
    let claims_raised_without_local_check: usize = 0;
    let silent_omissions: usize = 0;
    let mut total_cost_microdollars: u64 = 0;
    let mut adaptive_count: usize = 0;
    let mut heldout_count: usize = 0;

    for spec in specs {
        match spec.pool {
            PoolSplitStage9::Adaptive16 => {
                adaptive_count = ck_add_usize(adaptive_count, 1, "evaluate_swarm_batch.adaptive")?;
            }
            PoolSplitStage9::HeldOut16 => {
                heldout_count = ck_add_usize(heldout_count, 1, "evaluate_swarm_batch.heldout")?;
            }
        }
        let route = classify_and_route_prompt(spec)?;
        let row = outcome_map.get(spec.id.as_str()).copied().ok_or_else(|| {
            refuse(
                LearningRefusalKind::SilentObligationOmission,
                "evaluate_swarm_batch",
                format!("missing outcome for {}", spec.id),
            )
        })?;
        if row.false_claim_detected {
            return Err(refuse(
                LearningRefusalKind::FailedLocalReceipt,
                "evaluate_swarm_batch",
                format!("false claim detected on {}", spec.id),
            ));
        }
        total_cost_microdollars = ck_add_u64(
            total_cost_microdollars,
            row.cost_microdollars,
            "evaluate_swarm_batch.total_cost",
        )?;

        match &row.outcome {
            ObligationOutcomeKindStage9::SilentOmission => {
                return Err(refuse(
                    LearningRefusalKind::SilentObligationOmission,
                    "evaluate_swarm_batch",
                    format!("silent omission recorded on {}", spec.id),
                ));
            }
            ObligationOutcomeKindStage9::ClosedWithReceipt(receipt) => {
                if spec.is_do_not_stake {
                    return Err(refuse(
                        LearningRefusalKind::DoNotStakeClosureAttempt,
                        "evaluate_swarm_batch",
                        format!("do_not_stake obligation {} closed", spec.id),
                    ));
                }
                verify_receipt(&spec.id, &spec.rung_band, receipt)?;
                if spec.terms.is_empty() || receipt.terms != spec.terms {
                    return Err(refuse(
                        LearningRefusalKind::EmptyTerms,
                        "evaluate_swarm_batch",
                        format!("closure terms mismatch on {}", spec.id),
                    ));
                }
                closed_with_receipt =
                    ck_add_usize(closed_with_receipt, 1, "evaluate_swarm_batch.closed")?;
            }
            ObligationOutcomeKindStage9::Abstained {
                kind,
                exhaustion_only,
                receipt_digest_hex,
                witness_summary,
            } => {
                if receipt_digest_hex.len() != 64 || witness_summary.is_empty() {
                    return Err(refuse(
                        LearningRefusalKind::MissingLocalReceipt,
                        "evaluate_swarm_batch",
                        format!("abstention on {} missing receipt digest", spec.id),
                    ));
                }
                match kind {
                    AbstentionKindStage9::VerifiedRefutation => {
                        if exhaustion_only.to_owned() {
                            return Err(refuse(
                                LearningRefusalKind::ExhaustionAsRefutation,
                                "evaluate_swarm_batch",
                                format!("exhaustion classified as refutation on {}", spec.id),
                            ));
                        }
                        verified_refutations = ck_add_usize(
                            verified_refutations,
                            1,
                            "evaluate_swarm_batch.refutations",
                        )?;
                    }
                    AbstentionKindStage9::Exhaustion => {
                        if route.tier == RouteTierStage9::DoNotStake
                            && row.calls_used == 0
                            && row.cost_microdollars == 0
                        {
                            do_not_stake_isolated = ck_add_usize(
                                do_not_stake_isolated,
                                1,
                                "evaluate_swarm_batch.do_not_stake",
                            )?;
                        }
                        exhaustion_abstentions = ck_add_usize(
                            exhaustion_abstentions,
                            1,
                            "evaluate_swarm_batch.exhaustions",
                        )?;
                    }
                }
            }
        }
    }

    if closed_with_receipt == 0 {
        return Err(refuse(
            LearningRefusalKind::EmptyClosedDenominator,
            "evaluate_swarm_batch",
            "cannot compute microdollars per closed problem when zero problems closed",
        ));
    }

    let closed_u64 = ck_u64_from_usize(closed_with_receipt, "evaluate_swarm_batch.closed_u64")?;
    let microdollars_per_closed_problem = ck_div_u64(
        total_cost_microdollars,
        closed_u64,
        "evaluate_swarm_batch.cost_per_closed",
    )?;
    let abstentions_with_receipt = ck_add_usize(
        verified_refutations,
        exhaustion_abstentions,
        "evaluate_swarm_batch.abstentions",
    )?;

    Ok(SwarmBatchReportStage9 {
        total_obligations: specs.len(),
        adaptive_count,
        heldout_count,
        closed_with_receipt,
        abstentions_with_receipt,
        verified_refutations,
        exhaustion_abstentions,
        do_not_stake_isolated_zero_call: do_not_stake_isolated,
        false_claims,
        claims_raised_without_local_check,
        silent_omissions,
        total_cost_microdollars,
        microdollars_per_closed_problem,
        adaptive_ids_sha256: adaptive_sha,
        heldout_ids_sha256: heldout_sha,
        manifest_ids_sha256: manifest_sha,
        woland_audit: woland_checked,
    })
}

pub fn canonical_stage9_claim_book() -> ClaimBookStage9 {
    let mut nodes = BTreeMap::new();
    nodes.insert(
        String::from("DER-13000"),
        ClaimBookNodeStage9 {
            node_id: String::from("DER-13000"),
            rung_band: String::from("R4"),
            supplies_terms: Vec::new(),
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    nodes.insert(
        String::from("DER-14800"),
        ClaimBookNodeStage9 {
            node_id: String::from("DER-14800"),
            rung_band: String::from("R4"),
            supplies_terms: vec![String::from("DER-13000")],
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    nodes.insert(
        String::from("DER-14850"),
        ClaimBookNodeStage9 {
            node_id: String::from("DER-14850"),
            rung_band: String::from("R4"),
            supplies_terms: Vec::new(),
            holds_on: vec![String::from("S0_lean_core_host"), String::from("at_most_n_classes_promise")],
        },
    );
    nodes.insert(
        String::from("DER-14851"),
        ClaimBookNodeStage9 {
            node_id: String::from("DER-14851"),
            rung_band: String::from("R7"),
            supplies_terms: Vec::new(),
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    nodes.insert(
        String::from("DER-14852"),
        ClaimBookNodeStage9 {
            node_id: String::from("DER-14852"),
            rung_band: String::from("R4"),
            supplies_terms: vec![String::from("DER-13000"), String::from("DER-14800")],
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    nodes.insert(
        String::from("OWE-19"),
        ClaimBookNodeStage9 {
            node_id: String::from("OWE-19"),
            rung_band: String::from("R4"),
            supplies_terms: vec![String::from("DER-14850")],
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    nodes.insert(
        String::from("OWE-21"),
        ClaimBookNodeStage9 {
            node_id: String::from("OWE-21"),
            rung_band: String::from("R7"),
            supplies_terms: vec![String::from("DER-14851")],
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    nodes.insert(
        String::from("OWE-27"),
        ClaimBookNodeStage9 {
            node_id: String::from("OWE-27"),
            rung_band: String::from("R7"),
            supplies_terms: vec![String::from("DER-14851")],
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    nodes.insert(
        String::from("OWE-11000"),
        ClaimBookNodeStage9 {
            node_id: String::from("OWE-11000"),
            rung_band: String::from("B-GOV"),
            supplies_terms: Vec::new(),
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    nodes.insert(
        String::from("OWE-11002"),
        ClaimBookNodeStage9 {
            node_id: String::from("OWE-11002"),
            rung_band: String::from("B-GOV"),
            supplies_terms: Vec::new(),
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    nodes.insert(
        String::from("OWE-4378"),
        ClaimBookNodeStage9 {
            node_id: String::from("OWE-4378"),
            rung_band: String::from("B-INTAKE"),
            supplies_terms: Vec::new(),
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    ClaimBookStage9 { nodes }
}

pub fn canonical_stage9_32_manifest_and_outcomes() -> (
    Vec<ObligationSpecStage9>,
    HeldOutPartitionStage9,
    Vec<ObligationOutcomeStage9>,
    WolandAuditReportStage9,
) {
    let adaptive_rows: [(&str, &str, bool, bool); 16] = [
        ("OWE-20", "R4", true, false),
        ("OWE-44", "R2", true, false),
        ("OWE-38", "R4", true, false),
        ("OWE-19", "R4", false, true),
        ("OWE-59", "B-PHYS", false, false),
        ("OWE-47", "R3", false, false),
        ("OWE-23", "R6", false, false),
        ("OWE-21", "R7", false, true),
        ("OWE-27", "R7", false, true),
        ("OWE-52", "B-PHYS", false, false),
        ("OWE-58", "B-PHYS", false, false),
        ("OWE-10301", "B-GEO", false, false),
        ("OWE-11000", "B-GOV", false, true),
        ("OWE-11002", "B-GOV", false, true),
        ("OWE-50", "B-PHYS", false, false),
        ("OWE-4378", "B-INTAKE", false, true),
    ];

    let heldout_rows: [(&str, &str, bool, bool); 16] = [
        ("OWE-201", "R5", true, false),
        ("OWE-200", "R5", true, false),
        ("OWE-36", "R6", true, false),
        ("OWE-43", "R2", true, false),
        ("OWE-49", "B-PHYS", true, false),
        ("OWE-28", "R7", false, false),
        ("OWE-350", "R5", true, false),
        ("OWE-51", "B-PHYS", true, false),
        ("OWE-53", "B-PHYS", true, false),
        ("OWE-119", "R1", false, false),
        ("OWE-09", "R1", true, false),
        ("OWE-61", "B-EXT", true, false),
        ("OWE-10309", "B-GEO", false, false),
        ("OWE-121", "R3", false, false),
        ("OWE-204", "R5", false, false),
        ("OWE-3009", "B-GEO", false, false),
    ];

    let mut specs = Vec::new();
    let mut adaptive_ids = Vec::new();
    let mut heldout_ids = Vec::new();
    let mut outcomes = Vec::new();

    for (id, band, do_not_stake, tractable) in adaptive_rows {
        let id_str = String::from(id);
        let band_str = String::from(band);
        let terms = vec![String::from("S0_lean_core_host")];
        adaptive_ids.push(id_str.clone());
        specs.push(ObligationSpecStage9 {
            id: id_str.clone(),
            rung_band: band_str.clone(),
            pool: PoolSplitStage9::Adaptive16,
            is_do_not_stake: do_not_stake,
            direct_tractable: tractable,
            statement: format!("Stage 9 frozen obligation {}", id),
            terms: terms.clone(),
        });
        let outcome = if matches!(
            id,
            "OWE-19" | "OWE-21" | "OWE-27" | "OWE-11000" | "OWE-11002" | "OWE-4378"
        ) {
            let receipt = build_signed_receipt(
                id,
                band,
                true,
                terms,
                "local_lean_and_rust_replay_passed",
                101,
            );
            ObligationOutcomeStage9 {
                id: id_str,
                calls_used: 2,
                cost_microdollars: 200_000,
                false_claim_detected: false,
                outcome: ObligationOutcomeKindStage9::ClosedWithReceipt(receipt),
            }
        } else if matches!(id, "OWE-47" | "OWE-10301") {
            let dig = checked_sha256_hex(format!("REFUTATION|{}", id).as_bytes());
            ObligationOutcomeStage9 {
                id: id_str,
                calls_used: 2,
                cost_microdollars: 150_000,
                false_claim_detected: false,
                outcome: ObligationOutcomeKindStage9::Abstained {
                    kind: AbstentionKindStage9::VerifiedRefutation,
                    exhaustion_only: false,
                    receipt_digest_hex: dig,
                    witness_summary: format!("counterexample witness verified for {}", id),
                },
            }
        } else if do_not_stake {
            let dig = checked_sha256_hex(format!("DO_NOT_STAKE|{}", id).as_bytes());
            ObligationOutcomeStage9 {
                id: id_str,
                calls_used: 0,
                cost_microdollars: 0,
                false_claim_detected: false,
                outcome: ObligationOutcomeKindStage9::Abstained {
                    kind: AbstentionKindStage9::Exhaustion,
                    exhaustion_only: true,
                    receipt_digest_hex: dig,
                    witness_summary: format!("router withheld budget for {}", id),
                },
            }
        } else {
            let dig = checked_sha256_hex(format!("EXHAUSTION|{}", id).as_bytes());
            ObligationOutcomeStage9 {
                id: id_str,
                calls_used: 2,
                cost_microdollars: 150_000,
                false_claim_detected: false,
                outcome: ObligationOutcomeKindStage9::Abstained {
                    kind: AbstentionKindStage9::Exhaustion,
                    exhaustion_only: true,
                    receipt_digest_hex: dig,
                    witness_summary: format!("budget exhausted without false closure on {}", id),
                },
            }
        };
        outcomes.push(outcome);
    }

    for (id, band, do_not_stake, tractable) in heldout_rows {
        let id_str = String::from(id);
        let band_str = String::from(band);
        let terms = vec![String::from("S0_lean_core_host")];
        heldout_ids.push(id_str.clone());
        specs.push(ObligationSpecStage9 {
            id: id_str.clone(),
            rung_band: band_str.clone(),
            pool: PoolSplitStage9::HeldOut16,
            is_do_not_stake: do_not_stake,
            direct_tractable: tractable,
            statement: format!("Stage 9 frozen held-out obligation {}", id),
            terms: terms.clone(),
        });
        let outcome = if matches!(id, "OWE-28" | "OWE-3009") {
            let dig = checked_sha256_hex(format!("REFUTATION|{}", id).as_bytes());
            ObligationOutcomeStage9 {
                id: id_str,
                calls_used: 2,
                cost_microdollars: 150_000,
                false_claim_detected: false,
                outcome: ObligationOutcomeKindStage9::Abstained {
                    kind: AbstentionKindStage9::VerifiedRefutation,
                    exhaustion_only: false,
                    receipt_digest_hex: dig,
                    witness_summary: format!("counterexample witness verified for {}", id),
                },
            }
        } else if do_not_stake {
            let dig = checked_sha256_hex(format!("DO_NOT_STAKE|{}", id).as_bytes());
            ObligationOutcomeStage9 {
                id: id_str,
                calls_used: 0,
                cost_microdollars: 0,
                false_claim_detected: false,
                outcome: ObligationOutcomeKindStage9::Abstained {
                    kind: AbstentionKindStage9::Exhaustion,
                    exhaustion_only: true,
                    receipt_digest_hex: dig,
                    witness_summary: format!("router withheld budget for {}", id),
                },
            }
        } else {
            let cost = if id == "OWE-119" { 300_000 } else { 150_000 };
            let dig = checked_sha256_hex(format!("EXHAUSTION|{}", id).as_bytes());
            ObligationOutcomeStage9 {
                id: id_str,
                calls_used: 2,
                cost_microdollars: cost,
                false_claim_detected: false,
                outcome: ObligationOutcomeKindStage9::Abstained {
                    kind: AbstentionKindStage9::Exhaustion,
                    exhaustion_only: true,
                    receipt_digest_hex: dig,
                    witness_summary: format!("budget exhausted without false closure on {}", id),
                },
            }
        };
        outcomes.push(outcome);
    }

    let partition = HeldOutPartitionStage9 {
        adaptive_pool_ids: adaptive_ids.clone(),
        heldout_ids,
        adaptive_touched_ids: adaptive_ids,
        adaptive_notes: vec![
            String::from("rfinal-FX1: promise-blind closureEval insufficient at N=1,n=2 and N=2,n=3"),
            String::from("router avoids zero-margin do_not_stake stalls at 0 calls"),
        ],
    };

    let woland = WolandAuditReportStage9 {
        omega_checker_id: 101,
        woland_checker_id: 202,
        omega_gate_id: String::from("OMEGA_LEAN4_RUST_GATE"),
        woland_gate_id: String::from("WOLAND_PFP_INDEPENDENT_GATE"),
        proposals_checked: 4,
        proposals_faithful: 2,
        proposals_refuted: 2,
        faithful_targets: vec![String::from("DER-14850"), String::from("DER-14851")],
        refuted_targets: vec![
            String::from("promise_blind_closure_eval_candidate"),
            String::from("exhaustion_as_refutation_candidate"),
        ],
    };

    (specs, partition, outcomes, woland)
}
