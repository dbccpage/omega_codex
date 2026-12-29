//! DER-16203 (`CONTRACTCORRESPONDENCE`).
//!
//! Finite census of `fm/lean/ProofChecks/WitnessedDifference/ContractCorrespondence.lean`.
//! The Lean file is not changed. `equal_history_replay`, `bcnf_implies_3nf`,
//! and `axis_energy_quadrature` stay there. This census does not range over
//! every grid, every attribute type, or every event list.
//!
//! Task: check that the superkey test implies the superkey-or-prime test, that
//! equal event lists replay to the same state, and that the named axis square
//! meets the cleared trapezoid identities. Comparison class: grids `n` from 1
//! through 8; nontrivial dependency lists of length 0 through 3 whose sides are
//! the four subsets of `{0, 1}`; equal event lists of length 0 through 4 on the
//! 14-event alphabet below, replayed from `genesisP`. Cost measure: nine
//! comparisons of `E(i, 0)` with `sq(i)` for `i` from 0 through 8; for each of
//! the eight grids, one `trapScaled` of `sq`, one equality with `2 n^3 + n`,
//! and one strict comparison of `6 * trapScaled(sq, n) - n` with `4 n^3`; for
//! each of the 400 dependency lists, 16 superkey tables and 4 prime tables,
//! and one superkey-or-prime scan on each of the 6944 rows whose determinants
//! are all superkeys; for each of the 41371 event lists, two replays of equal
//! copies from `genesisP`. A grid outside 1 through 8 is not a row. An
//! attribute outside `{0, 1}`, a side that is not one of the four subsets, or a
//! dependency list longer than 3 is not a row. An event outside the 14, a list
//! longer than 4, or a start state other than `genesisP` is not a row.
//!
//! `sq` here is `EnclosureAlgebra.sq` (`i * i`), not the two-argument path sum.

use super::primitive_passage::{genesis, replay, PEvent, PState};

/// Lowest grid in the comparison class. `axis_energy_quadrature` also requires `0 < n`.
pub const GRID_MIN: u128 = 1;

/// Highest grid in the comparison class.
pub const GRID_MAX: u128 = 8;

/// Longest dependency list in the comparison class.
pub const DEP_LEN_MAX: usize = 3;

/// Longest event list in the comparison class.
pub const EVENT_LEN_MAX: usize = 4;

/// Attribute set `{0, 1}`.
pub const ATTRIBUTES: [u8; 2] = [0, 1];

/// Subsets of `{0, 1}` in increasing order: `[]`, `[0]`, `[1]`, `[0, 1]`.
const SIDE_BITS: [u8; 4] = [0b00, 0b01, 0b10, 0b11];

/// Hand values of `trapScaled sq n` for `n` from 1 through 8.
const TRAP_SQ: [u128; 8] = [1, 6, 19, 44, 85, 146, 231, 344];

/// One nontrivial dependency. Each field is an index into [`SIDE_BITS`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dep {
    pub det: u8,
    pub dep: u8,
}

/// One grid row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GridRow {
    pub n: u128,
    pub trap: u128,
    pub identity: bool,
    pub understated_misses: bool,
}

/// Counts for the dependency comparison class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepCensus {
    pub generators: u16,
    pub lists: u16,
    pub max_len: u8,
    pub triples: u32,
    pub hypothesis_rows: u32,
    pub accepted_rows: u32,
    pub lists_longer_than_max: u8,
    pub attributes_outside: u8,
}

/// Counts for equal replays from the named start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplayCensus {
    pub alphabet: u8,
    pub lists: u32,
    pub agreements: u32,
    pub max_len: u8,
    pub lists_longer_than_max: u8,
    pub events_outside: u8,
}

/// `EnclosureAlgebra.sq`.
pub fn sq(i: u128) -> Option<u128> {
    i.checked_mul(i)
}

/// `UnitCalibration.E (i, 0)` read as a natural number: `i * i + 0 * 0`.
pub fn axis_energy(i: u128) -> Option<u128> {
    let on_axis = i.checked_mul(i)?;
    let off_axis = 0u128.checked_mul(0)?;
    on_axis.checked_add(off_axis)
}

/// `partialSum sq n = sq 0 + ... + sq (n - 1)`.
pub fn partial_sum_sq(n: u128) -> Option<u128> {
    let mut acc = 0u128;
    let mut i = 0u128;
    while i < n {
        acc = acc.checked_add(sq(i)?)?;
        i = i.checked_add(1)?;
    }
    Some(acc)
}

/// `trapScaled sq n = sq 0 + sq n + 2 * (partialSum sq n - sq 0)`.
///
/// The difference is exact. This census does not truncate a negative
/// difference the way `Nat` subtraction does, and on `sq` the difference is
/// `partialSum` itself because `sq 0 = 0`.
pub fn trap_scaled_sq(n: u128) -> Option<u128> {
    let g0 = sq(0)?;
    let gn = sq(n)?;
    let interior = partial_sum_sq(n)?.checked_sub(g0)?;
    g0.checked_add(gn)?.checked_add(interior.checked_mul(2)?)
}

fn cube(n: u128) -> Option<u128> {
    n.checked_mul(n)?.checked_mul(n)
}

/// `3 * trapScaled sq n = 2 * n^3 + n`.
pub fn identity_holds(trap: u128, n: u128) -> bool {
    let Some(left) = trap.checked_mul(3) else {
        return false;
    };
    let Some(right) = cube(n).and_then(|n3| n3.checked_mul(2)?.checked_add(n)) else {
        return false;
    };
    left == right
}

/// `6 * trapScaled sq n - n > 4 * n^3`.
pub fn understated_misses(trap: u128, n: u128) -> bool {
    let Some(left) = trap.checked_mul(6).and_then(|six| six.checked_sub(n)) else {
        return false;
    };
    let Some(right) = cube(n).and_then(|n3| n3.checked_mul(4)) else {
        return false;
    };
    left > right
}

/// Grids 1 through 8. No other grid is built.
pub fn grid_rows() -> Vec<GridRow> {
    let mut rows = Vec::with_capacity(8);
    let mut n = GRID_MIN;
    while n <= GRID_MAX {
        let trap = trap_scaled_sq(n).unwrap_or(u128::MAX);
        let known = trap != u128::MAX;
        rows.push(GridRow {
            n,
            trap,
            identity: known && identity_holds(trap, n),
            understated_misses: known && understated_misses(trap, n),
        });
        n += 1;
    }
    rows
}

/// Expected `trapScaled sq n` on the eight grids, in order.
pub fn trap_sq_table() -> &'static [u128] {
    &TRAP_SQ
}

fn side_bits(side: u8) -> Option<u8> {
    SIDE_BITS.get(side as usize).copied()
}

/// The right side sits inside the left side when every attribute of `dep` is an attribute of `det`.
pub fn side_subseteq(dep: u8, det: u8) -> bool {
    match (side_bits(dep), side_bits(det)) {
        (Some(right), Some(left)) => right & !left == 0,
        _ => false,
    }
}

/// The seven nontrivial dependencies on the four subsets. A right side that sits inside its left side is not an input.
pub fn nontrivial_deps() -> Vec<Dep> {
    let mut fds = Vec::new();
    for det in 0..SIDE_BITS.len() as u8 {
        for dep in 0..SIDE_BITS.len() as u8 {
            if !side_subseteq(dep, det) {
                fds.push(Dep { det, dep });
            }
        }
    }
    fds
}

fn superkey(mask: u8, det: u8) -> bool {
    (mask >> det) & 1 == 1
}

fn all_prime(prime: u8, dep: u8) -> bool {
    let Some(bits) = side_bits(dep) else {
        return false;
    };
    (0..ATTRIBUTES.len()).all(|attribute| bits & (1 << attribute) == 0 || (prime >> attribute) & 1 == 1)
}

/// `fds.all (fun fd => superkey fd.1)`.
pub fn bcnf_accepts(mask: u8, fds: &[Dep], list: &[u8]) -> bool {
    list.iter().all(|&index| {
        fds.get(index as usize)
            .is_some_and(|fd| superkey(mask, fd.det))
    })
}

/// `fds.all (fun fd => superkey fd.1 || fd.2.all prime)`.
pub fn nf3_accepts(mask: u8, prime: u8, fds: &[Dep], list: &[u8]) -> bool {
    list.iter().all(|&index| {
        fds.get(index as usize)
            .is_some_and(|fd| superkey(mask, fd.det) || all_prime(prime, fd.dep))
    })
}

fn eval_deps(fds: &[Dep], list: &[u8], census: &mut DepCensus) {
    census.lists = census.lists.saturating_add(1);
    census.max_len = census.max_len.max(list.len() as u8);
    for mask in 0..16u8 {
        let hypothesis = bcnf_accepts(mask, fds, list);
        for prime in 0..4u8 {
            census.triples = census.triples.saturating_add(1);
            if hypothesis {
                census.hypothesis_rows = census.hypothesis_rows.saturating_add(1);
                if nf3_accepts(mask, prime, fds, list) {
                    census.accepted_rows = census.accepted_rows.saturating_add(1);
                }
            }
        }
    }
}

fn walk_deps(fds: &[Dep], list: &mut Vec<u8>, census: &mut DepCensus) {
    eval_deps(fds, list, census);
    if list.len() == DEP_LEN_MAX {
        return;
    }
    for index in 0..fds.len() as u8 {
        list.push(index);
        walk_deps(fds, list, census);
        list.pop();
    }
}

/// One pass over dependency lists of length 0 through 3.
pub fn dep_census() -> DepCensus {
    let fds = nontrivial_deps();
    let mut census = DepCensus {
        generators: u16::try_from(fds.len()).unwrap_or(u16::MAX),
        lists: 0,
        max_len: 0,
        triples: 0,
        hypothesis_rows: 0,
        accepted_rows: 0,
        lists_longer_than_max: 0,
        attributes_outside: 0,
    };
    walk_deps(&fds, &mut Vec::new(), &mut census);
    census
}

/// The 14 events listed for the passage carrier. Payloads outside this list are not rows.
pub fn event_alphabet() -> Vec<PEvent> {
    vec![
        PEvent::AdmitOcc(0),
        PEvent::AdmitOcc(1),
        PEvent::AssertWit(0, 1),
        PEvent::AssertWit(0, 0),
        PEvent::AdmitWit(0, 1),
        PEvent::Protect(0, 1),
        PEvent::DeclareObs,
        PEvent::AddCol(vec![0]),
        PEvent::AddCol(vec![1]),
        PEvent::RefineCol(vec![0], 1),
        PEvent::Refuse(0, 1),
        PEvent::SetBudget(1),
        PEvent::SetLicense(false),
        PEvent::Halt,
    ]
}

/// `genesisP`: empty occurrence, unhalted, licensed, budget 0, no observation.
pub fn named_start() -> PState {
    genesis()
}

fn walk_events(prefix: &mut Vec<PEvent>, alphabet: &[PEvent], start: &PState, census: &mut ReplayCensus) {
    let left = prefix.clone();
    let right = prefix.clone();
    census.lists = census.lists.saturating_add(1);
    census.max_len = census.max_len.max(prefix.len() as u8);
    if left == right && replay(&left, start) == replay(&right, start) {
        census.agreements = census.agreements.saturating_add(1);
    }
    if prefix.len() == EVENT_LEN_MAX {
        return;
    }
    for event in alphabet {
        prefix.push(event.clone());
        walk_events(prefix, alphabet, start, census);
        prefix.pop();
    }
}

/// Equal copies of each list of length 0 through 4, replayed from [`named_start`].
pub fn replay_census() -> ReplayCensus {
    let alphabet = event_alphabet();
    let start = named_start();
    let mut census = ReplayCensus {
        alphabet: u8::try_from(alphabet.len()).unwrap_or(u8::MAX),
        lists: 0,
        agreements: 0,
        max_len: 0,
        lists_longer_than_max: 0,
        events_outside: 0,
    };
    walk_events(&mut Vec::new(), &alphabet, &start, &mut census);
    census
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn contract_correspondence_census_bounds() {
        for i in 0..=GRID_MAX {
            assert_eq!(axis_energy(i), sq(i));
        }
        let rows = grid_rows();
        assert_eq!(rows.len(), 8);
        assert_eq!(
            rows.iter().map(|row| row.trap).collect::<Vec<_>>().as_slice(),
            trap_sq_table()
        );
        for (offset, row) in rows.iter().enumerate() {
            assert_eq!(row.n, GRID_MIN + offset as u128);
            assert!(row.identity);
            assert!(row.understated_misses);
        }

        let deps = dep_census();
        assert_eq!(deps.generators, 7);
        assert_eq!(deps.lists, 400);
        assert_eq!(deps.max_len, 3);
        assert_eq!(deps.triples, 25_600);
        assert_eq!(deps.hypothesis_rows, 6_944);
        assert_eq!(deps.accepted_rows, deps.hypothesis_rows);
        assert_eq!(deps.lists_longer_than_max, 0);
        assert_eq!(deps.attributes_outside, 0);

        let replayed = replay_census();
        assert_eq!(replayed.alphabet, 14);
        assert_eq!(replayed.lists, 41_371);
        assert_eq!(replayed.agreements, replayed.lists);
        assert_eq!(replayed.max_len, 4);
        assert_eq!(replayed.lists_longer_than_max, 0);
        assert_eq!(replayed.events_outside, 0);

        let start = named_start();
        assert!(start.occ.is_empty());
        assert!(start.asserted.is_empty());
        assert!(start.wit.is_empty());
        assert!(start.prot.is_empty());
        assert!(start.obs.is_none());
        assert_eq!(start.budget, 0);
        assert!(start.licensed);
        assert!(start.refusals.is_empty());
        assert!(!start.halted);
        assert_eq!(replay(&[], &start), start);
    }

    /// Grid 0, grid 9, another attribute, a contained right side, and an event
    /// outside the 14 are not rows. A determinant that is not a superkey is not
    /// a hypothesis row, and the superkey-or-prime checker can reject it.
    #[test]
    fn contract_correspondence_outside_rows_are_not_counted() {
        let rows = grid_rows();
        assert!(rows.iter().all(|row| (GRID_MIN..=GRID_MAX).contains(&row.n)));
        assert!(rows.iter().all(|row| row.n != 0 && row.n != 9));

        let fds = nontrivial_deps();
        assert_eq!(fds.len(), 7);
        assert!(fds.iter().all(|fd| !side_subseteq(fd.dep, fd.det)));
        assert!(fds.iter().all(|fd| fd.det < 4 && fd.dep < 4));
        assert!(ATTRIBUTES.iter().all(|attribute| *attribute <= 1));
        assert!(!ATTRIBUTES.contains(&2));

        let contained = Dep { det: 1, dep: 1 };
        assert!(side_subseteq(contained.dep, contained.det));
        assert!(!fds.contains(&contained));

        let open = fds
            .iter()
            .position(|fd| fd.det == 0 && fd.dep == 1)
            .expect("empty determinant to attribute 0 is nontrivial");
        let one = [u8::try_from(open).unwrap()];
        assert!(!bcnf_accepts(0, &fds, &one));
        assert!(!nf3_accepts(0, 0, &fds, &one));

        let alphabet = event_alphabet();
        assert_eq!(alphabet.len(), 14);
        assert!(!alphabet.iter().any(|event| matches!(event, PEvent::AdmitOcc(2))));
        assert!(!alphabet.iter().any(|event| matches!(event, PEvent::SetBudget(0))));
        assert_ne!(named_start().budget, 1);
    }
}
