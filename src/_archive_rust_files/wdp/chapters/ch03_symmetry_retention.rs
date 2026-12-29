//! Chapter 3: symmetry and nonselection. Common fixed points of permutation
//! generators, the fixed-point check for the transposition (0 1) and the n-cycle, and
//! the coarsest readout-respecting congruence by partition refinement.
//!
//! Port of `ch03_symmetry_retention.py` (reconstructed from the Python). Generators are
//! now checked to be permutations of 0..n. `verify_no_equivariant_selection` checks
//! that the two generators have no common fixed point; that they generate Sym(n) is a
//! standard fact, not checked here. The refinement repeatedly splits blocks by
//! (symbol, target block) signatures until stable, which yields the coarsest
//! congruence that refines the readout partition.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, Outcome, Value};

/// A finite group action given by permutation generators on a carrier
/// (generator g maps carrier index i to index g[i]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermutationAction {
    pub carrier: Vec<i64>,
    pub generators: Vec<Vec<usize>>,
}

impl PermutationAction {
    pub fn new(carrier: Vec<i64>, generators: Vec<Vec<usize>>) -> Outcome<Self> {
        let n = carrier.len();
        for g in &generators {
            if g.len() != n {
                return Err(invalid("Generator permutation length mismatch with carrier"));
            }
            let image: BTreeSet<usize> = g.iter().copied().collect();
            if image.len() != n || image.iter().any(|&i| i >= n) {
                return Err(invalid("Generator is not a permutation of the carrier indices"));
            }
        }
        Ok(Self { carrier, generators })
    }
}

/// Carrier elements fixed by every generator.
pub fn find_fixed_points(action: &PermutationAction) -> Vec<i64> {
    action
        .carrier
        .iter()
        .enumerate()
        .filter(|(i, _)| action.generators.iter().all(|g| g[*i] == *i))
        .map(|(_, x)| *x)
        .collect()
}

/// For n >= 2: whether (0 1) and (0 1 ... n-1) have no common fixed point on Fin(n).
/// Returns false for n < 2.
pub fn verify_no_equivariant_selection(n: i64) -> Outcome<bool> {
    if n < 2 {
        return Ok(false);
    }
    let n = usize::try_from(n).map_err(|_| invalid("n out of range"))?;
    let mut swap: Vec<usize> = (0..n).collect();
    swap.swap(0, 1);
    let cycle: Vec<usize> = (0..n).map(|i| (i + 1) % n).collect();
    let action = PermutationAction::new((0..n as i64).collect(), vec![swap, cycle])?;
    Ok(find_fixed_points(&action).is_empty())
}

/// Coarsest partition refining `readouts` such that states in one block move, under
/// every symbol, into a common block. Blocks are returned sorted. Refuses a state or
/// target without a readout or transition.
pub fn partition_refinement_congruence(
    states: &[i64],
    transitions: &BTreeMap<String, BTreeMap<i64, i64>>,
    readouts: &BTreeMap<i64, String>,
) -> Outcome<Vec<BTreeSet<i64>>> {
    let mut first_seen: Vec<String> = Vec::new();
    let mut by_readout: BTreeMap<String, BTreeSet<i64>> = BTreeMap::new();
    for s in states {
        let r = readouts
            .get(s)
            .ok_or_else(|| invalid(format!("State {s} has no readout")))?;
        if !by_readout.contains_key(r) {
            first_seen.push(r.clone());
        }
        by_readout.entry(r.clone()).or_default().insert(*s);
    }
    let mut partition: Vec<BTreeSet<i64>> = first_seen
        .iter()
        .map(|r| by_readout[r].clone())
        .collect();
    loop {
        let block_of = |t: i64, part: &[BTreeSet<i64>]| -> Outcome<usize> {
            part.iter()
                .position(|b| b.contains(&t))
                .ok_or_else(|| invalid(format!("Transition target {t} is not a state")))
        };
        let mut changed = false;
        let mut next: Vec<BTreeSet<i64>> = Vec::new();
        for block in &partition {
            if block.len() <= 1 {
                next.push(block.clone());
                continue;
            }
            let mut order: Vec<Vec<(String, usize)>> = Vec::new();
            let mut split: BTreeMap<Vec<(String, usize)>, BTreeSet<i64>> = BTreeMap::new();
            for &s in block {
                let mut sig = Vec::new();
                for (symbol, table) in transitions {
                    let t = *table.get(&s).ok_or_else(|| {
                        invalid(format!("No '{symbol}' transition from state {s}"))
                    })?;
                    sig.push((symbol.clone(), block_of(t, &partition)?));
                }
                if !split.contains_key(&sig) {
                    order.push(sig.clone());
                }
                split.entry(sig).or_default().insert(s);
            }
            if split.len() > 1 {
                changed = true;
                for sig in order {
                    next.push(split.remove(&sig).unwrap_or_default());
                }
            } else {
                next.push(block.clone());
            }
        }
        partition = next;
        if !changed {
            break;
        }
    }
    partition.sort();
    Ok(partition)
}

/// No common fixed point for n = 2, 3; the 4-state automaton with clone states 1, 2
/// refines to {0}, {1, 2}, {3}.
pub fn evaluate_ch03() -> Outcome<ChapterReport> {
    let no2 = verify_no_equivariant_selection(2)?;
    let no3 = verify_no_equivariant_selection(3)?;
    if !(no2 && no3) {
        return Err(mismatch(
            "Equivariant nonselection verification failed on Sym(2) or Sym(3)",
        ));
    }
    let transitions: BTreeMap<String, BTreeMap<i64, i64>> =
        [("step".to_owned(), [(0, 1), (1, 3), (2, 3), (3, 3)].into_iter().collect())]
            .into_iter()
            .collect();
    let readouts: BTreeMap<i64, String> = [(0, "init"), (1, "mid"), (2, "mid"), (3, "halt")]
        .into_iter()
        .map(|(k, v)| (k, v.to_owned()))
        .collect();
    let blocks = partition_refinement_congruence(&[0, 1, 2, 3], &transitions, &readouts)?;
    let expected: Vec<BTreeSet<i64>> = vec![
        [0].into_iter().collect(),
        [1, 2].into_iter().collect(),
        [3].into_iter().collect(),
    ];
    if blocks != expected {
        return Err(mismatch(format!(
            "Bisimulation partition mismatch: expected {expected:?}, got {blocks:?}"
        )));
    }
    Ok(report([
        ("chapter", Value::from(3i64)),
        ("no_equivariant_selection_sym2", Value::from(no2)),
        ("no_equivariant_selection_sym3", Value::from(no3)),
        ("bisimulation_partition_blocks", Value::from(blocks.len())),
        ("bisimilar_clones_merged", Value::from(blocks.contains(&expected[1]))),
    ]))
}
