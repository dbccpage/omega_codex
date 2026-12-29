//! Twenty-second discharge: absolute excess on one finite list.
//!
//! Pin dbccpage/H3V7N5QF at e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
//! Task: evaluate n plus the sum of absolute excess on one finite list,
//! add two parts, undo that merge, record the triple, and compare with seventh n+m.
//! Comparison class: the list [(2, 0), (0, 1)] and the two parts that merge to it, at n = 2.
//! Cost measure: n plus the sum of absolute excess.
//! Bound: the example costs 5, and 2 is at most that cost. Seventh n+m on the positive count is 4.
//!
//! `Record.lean` records the pair (n, plain length). This home uses (n, pos excess, neg excess).

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Slot {
    pub pos: u32,
    pub neg: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecTriple {
    pub n: u32,
    pub pos_excess: u32,
    pub neg_excess: u32,
}

pub fn abs_slot(s: Slot) -> u32 {
    s.pos.abs_diff(s.neg)
}

pub fn abs_sum(e: &[Slot]) -> u32 {
    e.iter().map(|s| abs_slot(*s)).sum()
}

pub fn cost(n: u32, e: &[Slot]) -> u32 {
    n + abs_sum(e)
}

pub fn example_excess() -> [Slot; 2] {
    [Slot { pos: 2, neg: 0 }, Slot { pos: 0, neg: 1 }]
}

pub fn part_left() -> [Slot; 2] {
    [Slot { pos: 1, neg: 0 }, Slot { pos: 0, neg: 0 }]
}

pub fn part_right() -> [Slot; 2] {
    [Slot { pos: 1, neg: 0 }, Slot { pos: 0, neg: 1 }]
}

pub fn merge_slots(a: &[Slot], b: &[Slot]) -> Vec<Slot> {
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| Slot {
            pos: x.pos + y.pos,
            neg: x.neg + y.neg,
        })
        .collect()
}

pub fn undo_slots(merged: &[Slot], left: &[Slot]) -> Vec<Slot> {
    merged
        .iter()
        .zip(left.iter())
        .map(|(m, l)| Slot {
            pos: m.pos - l.pos,
            neg: m.neg - l.neg,
        })
        .collect()
}

fn signed(s: Slot) -> i32 {
    s.pos as i32 - s.neg as i32
}

pub fn sum_pos(e: &[Slot]) -> u32 {
    e.iter().map(|s| s.pos.saturating_sub(s.neg)).sum()
}

pub fn sum_neg(e: &[Slot]) -> u32 {
    e.iter().map(|s| s.neg.saturating_sub(s.pos)).sum()
}

pub fn record_of(n: u32, e: &[Slot]) -> RecTriple {
    RecTriple {
        n,
        pos_excess: sum_pos(e),
        neg_excess: sum_neg(e),
    }
}

pub fn pos_count(e: &[Slot]) -> u32 {
    e.iter().map(|s| s.pos).sum()
}

pub fn seventh_nm(n: u32, m: u32) -> u32 {
    n + m
}

pub fn checks() -> bool {
    let e = example_excess();
    let left = part_left();
    let right = part_right();
    let merged = merge_slots(&left, &right);
    let undone = undo_slots(&merged, &left);
    let rec = record_of(2, &e);
    cost(2, &e) == 2 + abs_sum(&e)
        && abs_sum(&e) == 3
        && cost(2, &e) == 5
        && 2 <= cost(2, &e)
        && merged.as_slice() == e.as_slice()
        && signed(merged[0]) == signed(left[0]) + signed(right[0])
        && signed(merged[1]) == signed(left[1]) + signed(right[1])
        && undone.as_slice() == right.as_slice()
        && rec == RecTriple { n: 2, pos_excess: 2, neg_excess: 1 }
        && sum_neg(&e) == 1
        && seventh_nm(2, pos_count(&e)) == 4
        && cost(2, &e) != seventh_nm(2, pos_count(&e))
}

#[cfg(test)]
mod tests {
    #[test]
    fn h3_discharge_twentysecond_example() {
        assert!(super::checks());
        assert_eq!(super::cost(2, &super::example_excess()), 5);
        assert_eq!(super::seventh_nm(2, super::pos_count(&super::example_excess())), 4);
    }
}
