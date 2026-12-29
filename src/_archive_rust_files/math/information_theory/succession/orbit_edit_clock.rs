//! DER-16225 (`ORBITEDITCLOCK`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/OrbitEditClock.lean`. The Lean
//! file is unchanged. It imports `WitnessedDifference.OrbitCalibration`. This
//! census does not redo that census and does not reopen `calibrated_scale`.
//! `elapsed_bound`, for every path, stays in Lean. DER-16223 is not a row.
//! No floating value is formed. Overflow is a failed check, not a wrapped
//! success.
//!
//! A profile is a list of natural counts. An edit changes one coordinate by
//! +1, or by -1 when that coordinate is at least 1. A path is a chain of
//! edits. The increment path adds the first coordinate up to its count, then
//! the next coordinate, one added occurrence per edit.
//!
//! Task: for every profile of length 0, 1, or 2 with entries in {0, 1, 2},
//! check that this increment path starts at the zero list of that length,
//! ends at the profile, and has length equal to the sum; search same-length
//! profiles with entries in {0, 1, 2, 3}, from that zero list, through depth
//! equal to the sum, and check that the target first appears at that depth;
//! check that every one-step edit from these profiles changes the sum by +1
//! or by -1; from [0, 0], check that one add followed by the matching remove
//! returns in 2 steps and is longer than the zero-length stay; and check
//! a = 3 - 2 = 1 and b = 2 - a = 1, with a path of length 2 from [0, 0] to
//! [1, 1] and a path of length 3 from [0, 0] to [2, 1]. Comparison class:
//! those 13 profiles. An entry of 3 is a search state, not a target row. An
//! entry of 4 is not a search state. A length of 3 is not a row. Cost: the
//! edit count. On each of these profiles it equals the sum. The two cycle
//! prices are the integers 2 and 3. The entry 2 in [2, 1] is a count, not a
//! second price. This census does not claim every profile or every integer
//! price outside this arithmetic.

/// Greatest profile length in the comparison class.
pub const LENGTH_MAX: usize = 2;

/// Greatest entry on a target row. An entry of 3 is not a target row.
pub const TARGET_ENTRY_MAX: u32 = 2;

/// Greatest entry of a search state. An entry of 4 is not a search state.
pub const SEARCH_ENTRY_MAX: u32 = 3;

/// Profiles of length 0, 1, or 2 with entries in {0, 1, 2}: `1 + 3 + 9`.
pub const PROFILES: u32 = 13;

/// One-step edits from those 13 profiles.
pub const ONE_STEP_EDITS: u32 = 35;

/// Price of the cycle profile [1, 1]. This is the path length, not an entry.
pub const PRICE_11: u32 = 2;

/// Price of the cycle profile [2, 1]. The leading entry 2 is not this price.
pub const PRICE_21: u32 = 3;

/// Orbit weight `a` from `a = 3 - 2`.
pub const WEIGHT_A: u32 = 1;

/// Orbit weight `b` from `b = 2 - a`.
pub const WEIGHT_B: u32 = 1;

/// Edits in the checked return to [0, 0].
pub const RETURN_LEN: u32 = 2;

/// The stay at [0, 0] that does not edit.
pub const STAY_LEN: u32 = 0;

/// The two coordinates of [0, 0], each checked as one add and its remove.
pub const RETURN_WITNESSES: u32 = 2;

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub profiles: u32,
    pub increment_exact: u32,
    pub first_at_sum: u32,
    pub one_step_edits: u32,
    pub sum_steps_by_one: u32,
    pub return_len: u32,
    pub stay_len: u32,
    pub return_witnesses: u32,
    pub weight_a: u32,
    pub weight_b: u32,
    pub price_11: u32,
    pub price_21: u32,
    pub path_11: u32,
    pub path_21: u32,
    pub coordinate_two: u32,
    pub length_three_rows: u32,
    pub entry_three_targets: u32,
    pub entry_four_states: u32,
}

/// A target row has length at most 2 and every entry in {0, 1, 2}.
pub fn target_row(profile: &[u32]) -> bool {
    profile.len() <= LENGTH_MAX && profile.iter().all(|entry| *entry <= TARGET_ENTRY_MAX)
}

/// A search state has length at most 2 and every entry in {0, 1, 2, 3}.
pub fn search_state(profile: &[u32]) -> bool {
    profile.len() <= LENGTH_MAX && profile.iter().all(|entry| *entry <= SEARCH_ENTRY_MAX)
}

/// Sum of the entries. Overflow is a failed check.
pub fn profile_sum(profile: &[u32]) -> Option<u32> {
    let mut sum = 0u32;
    for entry in profile {
        sum = sum.checked_add(*entry)?;
    }
    Some(sum)
}

/// Edit count of a path that records every profile, including the start.
pub fn path_edits(path: &[Vec<u32>]) -> Option<u32> {
    u32::try_from(path.len().checked_sub(1)?).ok()
}

/// The 13 target rows. Length 3 is not generated. An entry of 3 is not generated.
pub fn target_profiles() -> Vec<Vec<u32>> {
    let mut rows: Vec<Vec<u32>> = Vec::new();
    rows.push(Vec::new());
    for entry in 0..=TARGET_ENTRY_MAX {
        rows.push(vec![entry]);
    }
    for left in 0..=TARGET_ENTRY_MAX {
        for right in 0..=TARGET_ENTRY_MAX {
            rows.push(vec![left, right]);
        }
    }
    rows
}

fn add_coordinate(profile: &[u32], index: usize) -> Option<Vec<u32>> {
    if index >= profile.len() {
        return None;
    }
    let mut next = profile.to_vec();
    let slot = next.get_mut(index)?;
    *slot = (*slot).checked_add(1)?;
    Some(next)
}

fn remove_coordinate(profile: &[u32], index: usize) -> Option<Vec<u32>> {
    if index >= profile.len() {
        return None;
    }
    let current = profile.get(index).copied()?;
    if current < 1 {
        return None;
    }
    let mut next = profile.to_vec();
    let slot = next.get_mut(index)?;
    *slot = (*slot).checked_sub(1)?;
    Some(next)
}

/// `true` when exactly one coordinate changes, and it changes by 1.
fn one_coordinate_step(before: &[u32], after: &[u32]) -> bool {
    if before.len() != after.len() {
        return false;
    }
    let mut diffs = 0u32;
    for (left, right) in before.iter().zip(after.iter()) {
        if *left == *right {
            continue;
        }
        let gap = if *right > *left {
            right.checked_sub(*left)
        } else {
            left.checked_sub(*right)
        };
        if gap != Some(1) {
            return false;
        }
        diffs = match diffs.checked_add(1) {
            Some(count) => count,
            None => return false,
        };
    }
    diffs == 1
}

fn sum_changes_by_one(before: &[u32], after: &[u32]) -> Option<bool> {
    let left = profile_sum(before)?;
    let right = profile_sum(after)?;
    if right == left.checked_add(1)? {
        return Some(true);
    }
    if left >= 1 && left.checked_sub(1)? == right {
        return Some(true);
    }
    Some(false)
}

/// Every legal one-step edit. A coordinate at 0 has no remove.
pub fn one_step_edits(profile: &[u32]) -> Option<Vec<Vec<u32>>> {
    let mut out = Vec::new();
    for index in 0..profile.len() {
        let up = add_coordinate(profile, index)?;
        if !one_coordinate_step(profile, &up) {
            return None;
        }
        out.push(up);
        if profile.get(index).copied()? >= 1 {
            let down = remove_coordinate(profile, index)?;
            if !one_coordinate_step(profile, &down) {
                return None;
            }
            out.push(down);
        }
    }
    Some(out)
}

/// Head-first increment path from the zero list. One edit per added occurrence.
pub fn increment_path(target: &[u32]) -> Option<Vec<Vec<u32>>> {
    if !target_row(target) {
        return None;
    }
    let mut current = vec![0u32; target.len()];
    let mut path = vec![current.clone()];
    for (index, &count) in target.iter().enumerate() {
        for _ in 0..count {
            let next = add_coordinate(&current, index)?;
            if !one_coordinate_step(&current, &next) || !target_row(&next) {
                return None;
            }
            let before = profile_sum(&current)?;
            let after = profile_sum(&next)?;
            if after != before.checked_add(1)? {
                return None;
            }
            current = next;
            path.push(current.clone());
        }
    }
    if current.as_slice() != target {
        return None;
    }
    let edits = path_edits(&path)?;
    if edits != profile_sum(target)? {
        return None;
    }
    Some(path)
}

/// First depth at which `target` appears in the search box, or nothing if it
/// is not a target row or does not appear by depth equal to the sum.
pub fn first_seen_depth(target: &[u32]) -> Option<u32> {
    if !target_row(target) {
        return None;
    }
    let limit = profile_sum(target)?;
    let start = vec![0u32; target.len()];
    let mut seen = vec![start.clone()];
    let mut queue = vec![(start, 0u32)];
    let mut head = 0usize;
    while head < queue.len() {
        let profile = queue.get(head)?.0.clone();
        let depth = queue.get(head)?.1;
        head = head.checked_add(1)?;
        if profile == target {
            return Some(depth);
        }
        if depth == limit {
            continue;
        }
        let next_depth = depth.checked_add(1)?;
        if next_depth > limit {
            continue;
        }
        for neighbor in one_step_edits(&profile)? {
            if !search_state(&neighbor) || neighbor.len() != target.len() {
                continue;
            }
            if seen.iter().any(|row| row == &neighbor) {
                continue;
            }
            seen.push(neighbor.clone());
            queue.push((neighbor, next_depth));
        }
    }
    None
}

/// One add at `index` of [0, 0], then the remove of that same coordinate.
pub fn return_from_zero(index: usize) -> Option<Vec<Vec<u32>>> {
    if index >= LENGTH_MAX {
        return None;
    }
    let start = vec![0u32, 0];
    let mid = add_coordinate(&start, index)?;
    let back = remove_coordinate(&mid, index)?;
    if back != start || path_edits(&[start.clone(), mid.clone(), back.clone()])? != RETURN_LEN {
        return None;
    }
    Some(vec![start, mid, back])
}

/// `a + b = 2` and `2a + b = 3`, solved by `a = 3 - 2` and `b = 2 - a`.
/// The returned prices are the two sums. The coefficient 2 is a count.
pub fn two_cycle_weights() -> Option<(u32, u32, u32, u32)> {
    let cycle_11 = [1u32, 1];
    let cycle_21 = [2u32, 1];
    let price_11 = profile_sum(&cycle_11)?;
    let price_21 = profile_sum(&cycle_21)?;
    let count_a_11 = cycle_11.first().copied()?;
    let count_b_11 = cycle_11.get(1).copied()?;
    let count_a_21 = cycle_21.first().copied()?;
    let count_b_21 = cycle_21.get(1).copied()?;
    if count_b_11 != count_b_21 {
        return None;
    }
    let a_gap = count_a_21.checked_sub(count_a_11)?;
    if a_gap != 1 {
        return None;
    }
    let a = price_21.checked_sub(price_11)?;
    let b = price_11.checked_sub(a.checked_mul(count_a_11)?)?;
    let first = a
        .checked_mul(count_a_11)?
        .checked_add(b.checked_mul(count_b_11)?)?;
    let second = a
        .checked_mul(count_a_21)?
        .checked_add(b.checked_mul(count_b_21)?)?;
    if first != price_11 || second != price_21 {
        return None;
    }
    if count_a_21 == price_21 {
        return None;
    }
    Some((a, b, price_11, price_21))
}

/// One pass over the 13 profiles. A failed arithmetic step returns nothing.
pub fn orbit_edit_clock_census() -> Option<Census> {
    let profiles = target_profiles();
    if u32::try_from(profiles.len()).ok()? != PROFILES {
        return None;
    }
    let (weight_a, weight_b, price_11, price_21) = two_cycle_weights()?;
    let mut census = Census {
        profiles: 0,
        increment_exact: 0,
        first_at_sum: 0,
        one_step_edits: 0,
        sum_steps_by_one: 0,
        return_len: 0,
        stay_len: STAY_LEN,
        return_witnesses: 0,
        weight_a,
        weight_b,
        price_11,
        price_21,
        path_11: 0,
        path_21: 0,
        coordinate_two: 0,
        length_three_rows: 0,
        entry_three_targets: 0,
        entry_four_states: 0,
    };
    for index in 0..LENGTH_MAX {
        let path = return_from_zero(index)?;
        let steps = path_edits(&path)?;
        if census.return_witnesses == 0 {
            census.return_len = steps;
        } else if census.return_len != steps {
            return None;
        }
        census.return_witnesses = census.return_witnesses.checked_add(1)?;
    }
    if census.return_len <= census.stay_len {
        return None;
    }
    for target in &profiles {
        if !target_row(target) || target.len() > LENGTH_MAX {
            return None;
        }
        if target.iter().any(|entry| *entry > TARGET_ENTRY_MAX) {
            return None;
        }
        census.profiles = census.profiles.checked_add(1)?;
        let path = increment_path(target)?;
        let edits = path_edits(&path)?;
        let sum = profile_sum(target)?;
        if edits == sum {
            census.increment_exact = census.increment_exact.checked_add(1)?;
        }
        let depth = first_seen_depth(target)?;
        if depth == sum {
            census.first_at_sum = census.first_at_sum.checked_add(1)?;
        }
        for neighbor in one_step_edits(target)? {
            census.one_step_edits = census.one_step_edits.checked_add(1)?;
            if neighbor.iter().any(|entry| *entry > SEARCH_ENTRY_MAX) {
                census.entry_four_states = census.entry_four_states.checked_add(1)?;
            }
            if one_coordinate_step(target, &neighbor) && sum_changes_by_one(target, &neighbor)? {
                census.sum_steps_by_one = census.sum_steps_by_one.checked_add(1)?;
            }
        }
        if target.as_slice() == [1, 1] {
            census.path_11 = edits;
        }
        if target.as_slice() == [2, 1] {
            census.path_21 = edits;
            census.coordinate_two = target.first().copied()?;
        }
    }
    if target_row(&[0, 0, 0]) || target_row(&[1, 1, 1]) {
        census.length_three_rows = census.length_three_rows.checked_add(1)?;
    }
    if target_row(&[3]) || target_row(&[0, 3]) || target_row(&[2, 3]) {
        census.entry_three_targets = census.entry_three_targets.checked_add(1)?;
    }
    if search_state(&[4]) || search_state(&[0, 4]) || search_state(&[4, 0]) {
        census.entry_four_states = census.entry_four_states.checked_add(1)?;
    }
    Some(census)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn class_size() -> Option<u32> {
        let mut total = 0u32;
        let mut width = 1u32;
        for _length in 0..=LENGTH_MAX {
            total = total.checked_add(width)?;
            width = width.checked_mul(TARGET_ENTRY_MAX.checked_add(1)?)?;
        }
        Some(total)
    }

    #[test]
    fn orbit_edit_clock_census_counts() {
        assert_eq!(class_size(), Some(PROFILES));
        assert_eq!(profile_sum(&[1, 1]), Some(PRICE_11));
        assert_eq!(profile_sum(&[2, 1]), Some(PRICE_21));
        assert_ne!(2u32, PRICE_21);

        let weights = two_cycle_weights().expect("two cycle arithmetic fits");
        assert_eq!(weights, (WEIGHT_A, WEIGHT_B, PRICE_11, PRICE_21));
        assert_eq!(PRICE_21.checked_sub(PRICE_11), Some(WEIGHT_A));
        assert_eq!(PRICE_11.checked_sub(WEIGHT_A), Some(WEIGHT_B));

        let to_11 = increment_path(&[1, 1]).expect("path to [1, 1]");
        assert_eq!(
            to_11,
            vec![vec![0, 0], vec![1, 0], vec![1, 1]]
        );
        assert_eq!(path_edits(&to_11), Some(PRICE_11));
        assert_eq!(first_seen_depth(&[1, 1]), Some(PRICE_11));

        let to_21 = increment_path(&[2, 1]).expect("path to [2, 1]");
        assert_eq!(
            to_21,
            vec![vec![0, 0], vec![1, 0], vec![2, 0], vec![2, 1]]
        );
        assert_eq!(path_edits(&to_21), Some(PRICE_21));
        assert_eq!(first_seen_depth(&[2, 1]), Some(PRICE_21));
        assert_eq!(to_21.last().and_then(|row| row.first()).copied(), Some(2));
        assert_ne!(
            to_21.last().and_then(|row| row.first()).copied(),
            Some(PRICE_21)
        );

        let stay = vec![vec![0u32, 0]];
        assert_eq!(path_edits(&stay), Some(STAY_LEN));
        let back = return_from_zero(0).expect("return on the first coordinate");
        assert_eq!(back, vec![vec![0, 0], vec![1, 0], vec![0, 0]]);
        assert_eq!(path_edits(&back), Some(RETURN_LEN));
        assert!(RETURN_LEN > STAY_LEN);
        let other = return_from_zero(1).expect("return on the second coordinate");
        assert_eq!(other, vec![vec![0, 0], vec![0, 1], vec![0, 0]]);
        assert_eq!(path_edits(&other), Some(RETURN_LEN));

        let census = orbit_edit_clock_census().expect("census arithmetic fits");
        assert_eq!(census.profiles, PROFILES);
        assert_eq!(census.increment_exact, PROFILES);
        assert_eq!(census.first_at_sum, PROFILES);
        assert_eq!(census.one_step_edits, ONE_STEP_EDITS);
        assert_eq!(census.sum_steps_by_one, ONE_STEP_EDITS);
        assert_eq!(census.return_len, RETURN_LEN);
        assert_eq!(census.stay_len, STAY_LEN);
        assert!(census.return_len > census.stay_len);
        assert_eq!(census.return_witnesses, RETURN_WITNESSES);
        assert_eq!(census.weight_a, WEIGHT_A);
        assert_eq!(census.weight_b, WEIGHT_B);
        assert_eq!(census.price_11, PRICE_11);
        assert_eq!(census.price_21, PRICE_21);
        assert_eq!(census.path_11, PRICE_11);
        assert_eq!(census.path_21, PRICE_21);
        assert_eq!(census.coordinate_two, 2);
        assert_ne!(census.coordinate_two, census.price_21);
        assert_eq!(census.length_three_rows, 0);
        assert_eq!(census.entry_three_targets, 0);
        assert_eq!(census.entry_four_states, 0);
    }

    /// A length of 3 is not a row. An entry of 3 is not a target row.
    /// An entry of 4 is not a search state.
    #[test]
    fn orbit_edit_clock_outside_rows_are_not_counted() {
        assert!(!target_row(&[0, 0, 0]));
        assert!(!target_row(&[1, 1, 1]));
        assert!(!search_state(&[0, 0, 0]));
        assert!(increment_path(&[0, 0, 0]).is_none());
        assert!(first_seen_depth(&[0, 0, 0]).is_none());

        assert!(!target_row(&[3]));
        assert!(!target_row(&[0, 3]));
        assert!(!target_row(&[2, 3]));
        assert!(search_state(&[3]));
        assert!(search_state(&[0, 3]));
        assert!(search_state(&[3, 3]));
        assert!(increment_path(&[3]).is_none());
        assert!(first_seen_depth(&[3]).is_none());

        assert!(!search_state(&[4]));
        assert!(!search_state(&[0, 4]));
        assert!(!search_state(&[4, 0]));
        assert!(!target_row(&[4]));
        assert!(increment_path(&[4]).is_none());
        assert!(return_from_zero(2).is_none());
        assert!(return_from_zero(3).is_none());

        let rows = target_profiles();
        assert_eq!(u32::try_from(rows.len()).ok(), Some(PROFILES));
        assert!(rows.iter().all(|row| target_row(row)));
        assert!(rows.iter().all(|row| row.len() != 3));
        assert!(rows.iter().all(|row| row.iter().all(|entry| *entry != 3 && *entry != 4)));

        let census = orbit_edit_clock_census().expect("census arithmetic fits");
        assert_eq!(census.length_three_rows, 0);
        assert_eq!(census.entry_three_targets, 0);
        assert_eq!(census.entry_four_states, 0);
        assert_eq!(census.profiles, PROFILES);
        assert_ne!(census.coordinate_two, census.price_21);
    }
}
