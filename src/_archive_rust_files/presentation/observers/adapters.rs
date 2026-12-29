//! Observer adapters: descent of reports, partial operations and predicates
//! along sectioned maps; repair annihilation; policy infima.

use super::finite::{factor_through, fiber_constant, Res};
use std::collections::BTreeMap;

// ---------------------------------------------------------------------------
// DER-59, TFQ-0638 — `fm/lean/WitnessedDifference/ObserverAdapterCompleteness.lean`.
// Mirrors `FiberConstant`, `PartialFiberMatch`, `JointImage`,
// `jointCompletion`, and `unique_factorization_iff`, `tuple_map_onto`,
// `mapped_partial_eq_iff`, `adapted_undefined_iff`,
// `unique_partial_operation_adapter_iff`, `partial_adapter_reflects_definedness`,
// `partial_operation_family_adapter_iff`, `partial_operation_family_adapter_unique`,
// `unique_predicate_adapter_iff`, `total_semantic_family_adapter_iff`,
// `total_semantic_family_adapter_unique`, `complete_recovery_iff_injective`,
// `joint_report_kernel_iff`, `faithful_completion_retains_joint_report`,
// `faithful_completion_iff_joint_fiber_constancy`, `joint_completion_onto`,
// `joint_completion_recovers_both_fields`,
// `unique_joint_completion_comparison_iff`,
// `indistinguishable_admitted_completions_refute_recovery`,
// `missing_product_field_cannot_be_recovered`, `partial_definedness_countermodel`,
// `partial_output_fiber_countermodel`, `predicate_truth_countermodel`,
// `missing_surjectivity_refutes_uniqueness`, `missing_memory_update_countermodel`,
// `missing_terminalizer_countermodel`, `missing_policy_countermodel`.
// Provenance: new. TFQM@e45ed2e:code/rust/src/wdp/observer_adapter_completeness.rs
// was consulted and not ported: it binds string-labelled sorts and receipts
// to a descent crate that is not part of this crate.
// A section is an explicit witness, as in the Lean port; nothing here says a
// forgotten layer or an unrecovered source vocabulary is known.
// ---------------------------------------------------------------------------

/// An explicit section of `q : 0..n -> 0..m` (least preimage of each target);
/// refused when `q` is not onto `0..m`.
pub fn section_of(q: &[usize], m: usize) -> Res<Vec<usize>> {
    if q.iter().any(|&b| b >= m) {
        return Err("map outside its codomain refused");
    }
    (0..m)
        .map(|b| q.iter().position(|&v| v == b).ok_or("map is not onto: no section"))
        .collect()
}

/// `unique_factorization_iff`: the adapter `g : 0..m -> T` with `g (q a) = f a`,
/// built through an explicit section. Refused when `q` has no section or `f`
/// is not constant on the fibres of `q`.
pub fn unique_factorization<T: Eq + Clone>(q: &[usize], f: &[T], m: usize) -> Res<Vec<T>> {
    if q.len() != f.len() {
        return Err("carrier length mismatch refused");
    }
    let sec = section_of(q, m)?;
    if !fiber_constant(q, f)? {
        return Err("not constant on a fibre: no factorisation");
    }
    Ok(sec.iter().map(|&a| f[a].clone()).collect())
}

/// Every `g` (from a declared candidate list) with `g (q a) = f a`.
pub fn factorizations<T: Eq + Clone>(q: &[usize], f: &[T], candidates: &[Vec<T>]) -> Res<Vec<Vec<T>>> {
    if q.len() != f.len() {
        return Err("carrier length mismatch refused");
    }
    let mut found = Vec::new();
    for g in candidates {
        if q.iter().any(|&b| b >= g.len()) {
            return Err("map outside its codomain refused");
        }
        if (0..q.len()).all(|a| g[q[a]] == f[a]) {
            found.push(g.clone());
        }
    }
    Ok(found)
}

/// `tuple_map_onto`: componentwise sections give an input tuple over any
/// tuple of target values.
pub fn tuple_section(sections: &[Vec<usize>], values: &[usize]) -> Res<Vec<usize>> {
    if sections.len() != values.len() {
        return Err("tuple arity mismatch refused");
    }
    sections
        .iter()
        .zip(values)
        .map(|(sec, &y)| sec.get(y).copied().ok_or("value outside its sort refused"))
        .collect()
}

/// Lean `PartialFiberMatch q left right`.
pub fn partial_fiber_match(q: &[usize], left: Option<usize>, right: Option<usize>) -> Res<bool> {
    match (left, right) {
        (None, None) => Ok(true),
        (Some(x), Some(y)) => match (q.get(x), q.get(y)) {
            (Some(a), Some(b)) => Ok(a == b),
            _ => Err("output outside its sort refused"),
        },
        _ => Ok(false),
    }
}

/// `Option.map q`.
pub fn map_partial(q: &[usize], value: Option<usize>) -> Res<Option<usize>> {
    match value {
        None => Ok(None),
        Some(x) => q.get(x).copied().map(Some).ok_or("output outside its sort refused"),
    }
}

/// `unique_partial_operation_adapter_iff`: the adapted partial operation on
/// `0..m`, refused unless every input fibre passes `PartialFiberMatch`.
pub fn partial_operation_adapter(
    qin: &[usize],
    qout: &[usize],
    operation: &[Option<usize>],
    m: usize,
) -> Res<Vec<Option<usize>>> {
    if qin.len() != operation.len() {
        return Err("carrier length mismatch refused");
    }
    let sec = section_of(qin, m)?;
    for a in 0..qin.len() {
        for b in 0..a {
            if qin[a] == qin[b] && !partial_fiber_match(qout, operation[a], operation[b])? {
                return Err("partial operation not constant on an input fibre: no adapter");
            }
        }
    }
    sec.iter().map(|&a| map_partial(qout, operation[a])).collect()
}

/// `complete_recovery_iff_injective`: the inverse of a visible projection on
/// its image, refused when two complete states share a visible value.
pub fn complete_recovery<V: Ord + Clone>(forget: &[V]) -> Res<BTreeMap<V, usize>> {
    let states: Vec<usize> = (0..forget.len()).collect();
    factor_through(forget, &states)
}

/// The joint report `x |-> (presentation x, layer x)`.
pub fn joint_report<P: Clone, L: Clone>(presentation: &[P], layer: &[L]) -> Res<Vec<(P, L)>> {
    if presentation.len() != layer.len() {
        return Err("carrier length mismatch refused");
    }
    Ok(presentation.iter().cloned().zip(layer.iter().cloned()).collect())
}

/// `faithful_completion_iff_joint_fiber_constancy` and
/// `unique_joint_completion_comparison_iff`: the comparison from a completion
/// to the joint image, refused unless the completion's fibres respect the
/// joint report. Its two components are the two recovery maps.
pub fn joint_completion_comparison<C: Ord + Clone, P: Eq + Clone, L: Eq + Clone>(
    completion: &[C],
    presentation: &[P],
    layer: &[L],
) -> Res<BTreeMap<C, (P, L)>> {
    factor_through(completion, &joint_report(presentation, layer)?)
}

/// `indistinguishable_admitted_completions_refute_recovery`: a recovery of the
/// missing semantics from visible data on the admitted completions, refused
/// when two admitted completions agree visibly and differ in that field.
pub fn admitted_recovery<V: Ord + Clone, L: Eq + Clone>(
    forget: &[V],
    semantics: &[L],
    admitted: &[bool],
) -> Res<BTreeMap<V, L>> {
    if forget.len() != semantics.len() || forget.len() != admitted.len() {
        return Err("carrier length mismatch refused");
    }
    let keep: Vec<usize> = (0..forget.len()).filter(|&c| admitted[c]).collect();
    let visible: Vec<V> = keep.iter().map(|&c| forget[c].clone()).collect();
    let field: Vec<L> = keep.iter().map(|&c| semantics[c].clone()).collect();
    factor_through(&visible, &field)
}

// ---------------------------------------------------------------------------
// TFQ-0636 — `fm/lean/WitnessedDifference/LegacyObserverAdapters.lean`.
// Mirrors `MemoryPacket`, `staticMemory`, `togglingMemory`, `eraseUpdates`,
// and `repair_invariance_iff_annihilates`, `erased_packets_identical`,
// `actual_packets_distinct`, `no_recovery_after_update_erasure`,
// `reaccess_uses_declared_comparison`.
// Provenance: new. TFQM@e45ed2e:code/rust/src/wdp/legacy_observer_adapters.rs
// was consulted and not ported (custody strings, serde packets, rational
// matrices). The linear report here is an integer matrix acting on
// `(Z/modulus)^d`, a finite additive carrier on which "for all x" is checked
// exhaustively. No archival vocabulary is introduced.
// ---------------------------------------------------------------------------

/// `report x = M x` over `Z/modulus`, checked.
pub fn linear_report(matrix: &[Vec<i128>], x: &[i128], modulus: i128) -> Res<Vec<i128>> {
    if modulus <= 0 {
        return Err("non-positive modulus refused");
    }
    let mut out = Vec::with_capacity(matrix.len());
    for row in matrix {
        if row.len() != x.len() {
            return Err("matrix shape refused");
        }
        let mut total: i128 = 0;
        for (&m, &v) in row.iter().zip(x) {
            let term = m.checked_mul(v).ok_or("report overflow refused")?;
            total = total.checked_add(term).ok_or("report overflow refused")?;
        }
        out.push(total.rem_euclid(modulus));
    }
    Ok(out)
}

fn all_vectors(d: usize, modulus: i128) -> Res<Vec<Vec<i128>>> {
    let m = usize::try_from(modulus).map_err(|_| "modulus too large refused")?;
    Ok(super::finite::all_maps(d, m)?
        .into_iter()
        .map(|v| v.into_iter().map(|e| e as i128).collect())
        .collect())
}

/// Left side of `repair_invariance_iff_annihilates`:
/// `forall x a, report (x + repair a) = report x`, over all of `(Z/modulus)^d`.
pub fn repair_invariant(matrix: &[Vec<i128>], repairs: &[Vec<i128>], d: usize, modulus: i128) -> Res<bool> {
    for x in all_vectors(d, modulus)? {
        let base = linear_report(matrix, &x, modulus)?;
        for repair in repairs {
            if repair.len() != d {
                return Err("repair shape refused");
            }
            let moved: Vec<i128> = x
                .iter()
                .zip(repair)
                .map(|(&a, &b)| a.checked_add(b).ok_or("repair overflow refused"))
                .collect::<Res<_>>()?;
            if linear_report(matrix, &moved, modulus)? != base {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Right side: `forall a, report (repair a) = 0`.
pub fn annihilates_repairs(matrix: &[Vec<i128>], repairs: &[Vec<i128>], modulus: i128) -> Res<bool> {
    for repair in repairs {
        if linear_report(matrix, repair, modulus)?.iter().any(|&v| v != 0) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Lean `MemoryPacket`: `update[m][i]`, `report[m]`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct MemoryPacket {
    pub update: Vec<Vec<usize>>,
    pub report: Vec<u64>,
}

/// Lean `staticMemory` on Bool memory, one input, one report value.
pub fn static_memory() -> MemoryPacket {
    MemoryPacket { update: vec![vec![0], vec![1]], report: vec![0, 0] }
}

/// Lean `togglingMemory`.
pub fn toggling_memory() -> MemoryPacket {
    MemoryPacket { update: vec![vec![1], vec![0]], report: vec![0, 0] }
}

/// Lean `eraseUpdates`: only the report function is kept.
pub fn erase_updates(packet: &MemoryPacket) -> Vec<u64> {
    packet.report.clone()
}

/// A recovery of full packets from their erased reports over a declared
/// family; refused when two distinct packets erase to the same report.
pub fn recover_after_erasure(packets: &[MemoryPacket]) -> Res<BTreeMap<Vec<u64>, MemoryPacket>> {
    let erased: Vec<Vec<u64>> = packets.iter().map(erase_updates).collect();
    factor_through(&erased, packets)
}

/// `reaccess_uses_declared_comparison`: for each stored `p` the witness
/// `(m, compare (readout m) p)` with `m = store p`. Refused if an index is
/// outside its carrier. The comparison is the declared one; no equality.
pub fn reaccess(
    store: &[usize],
    readout: &[usize],
    compare: impl Fn(usize, usize) -> bool,
) -> Res<Vec<(usize, bool)>> {
    store
        .iter()
        .enumerate()
        .map(|(p, &m)| {
            let back = readout.get(m).copied().ok_or("store outside memory refused")?;
            Ok((m, compare(back, p)))
        })
        .collect()
}

// ---------------------------------------------------------------------------
// TFQ-0637 — `fm/lean/WitnessedDifference/PolicyObserverAdapter.lean`.
// Mirrors `LowerBound`, `IsInfimum`, `directedComparison`, and
// `lowerBound_reindex_iff`, `infimum_reindex_iff`, `infimum_unique`,
// `gauge_evaluation_invariant`, `status_requires_declared_terminalizer`,
// `no_terminal_default`, `symmetrization_changes_declared_comparison`,
// `reflexivization_changes_declared_comparison`.
// Provenance: new. TFQM@e45ed2e:code/rust/src/wdp/policy_observer_adapter.rs
// was consulted and not ported (source-digest binding, signed permutations
// and BigRational matrices). Values are `0..values` with a declared Bool
// order `le`; a lower bound or infimum is relative to that order and that
// cost table, and is not a minimum over any other comparison class.
// ---------------------------------------------------------------------------

/// Lean `LowerBound le cost value`.
pub fn lower_bound(le: &dyn Fn(usize, usize) -> bool, cost: &[usize], value: usize) -> bool {
    cost.iter().all(|&c| le(value, c))
}

/// Lean `IsInfimum le cost value`, with "every lower bound" ranging over the
/// declared finite value carrier `0..values`.
pub fn is_infimum(le: &dyn Fn(usize, usize) -> bool, cost: &[usize], value: usize, values: usize) -> bool {
    lower_bound(le, cost, value)
        && (0..values).all(|lower| !lower_bound(le, cost, lower) || le(lower, value))
}

/// All infima of a cost table in `0..values` (at most one if `le` is antisymmetric).
pub fn infima(le: &dyn Fn(usize, usize) -> bool, cost: &[usize], values: usize) -> Vec<usize> {
    (0..values).filter(|&v| is_infimum(le, cost, v, values)).collect()
}

/// `a |-> cost (f a)`; refused when `f` leaves the repair carrier.
pub fn reindex(cost: &[usize], f: &[usize]) -> Res<Vec<usize>> {
    f.iter().map(|&a| cost.get(a).copied().ok_or("reindexing outside carrier refused")).collect()
}

pub fn is_onto(f: &[usize], n: usize) -> bool {
    (0..n).all(|b| f.contains(&b))
}

/// Lean `directedComparison a b := a = false /\ b = true`.
pub fn directed_comparison(a: bool, b: bool) -> bool {
    !a && b
}
