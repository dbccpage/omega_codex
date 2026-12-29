//! Tenth-seed fragment for reading C-L2.
//!
//! Pin `dbccpage/H3V7N5QF` `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `paper/tenth/paper.md` D12, `lean4/Tenth/Compare.lean`
//! (`tagged_one_nothing`, `tagged_cost_fails`, `tagged_extra`),
//! `code/tenth/changes.py` (`tagged_perform`).
//!
//! The walk is breadth-first on the five tagged changes of the fragment.
//! Task: reach the one-term state tagged clearable from the empty nothing-left start.
//! Comparison class: add a first term, add a second term, add the cross assertion,
//! remove that assertion, identify the two empty terms.
//! Cost measure: number of changes. Additions leave nothing. Identifying two
//! empty terms leaves clearable.

use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Shape {
    Empty,
    One,
    Two,
    Linked,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Tag {
    Nothing,
    Clearable,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct T {
    shape: Shape,
    tag: Tag,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    Add0,
    Add1,
    Link,
    Unlink,
    Identify,
}

fn perform(s: T, step: Step) -> Option<T> {
    match (s, step) {
        (T { shape: Shape::Empty, tag: Tag::Nothing }, Step::Add0) => {
            Some(T { shape: Shape::One, tag: Tag::Nothing })
        }
        (T { shape: Shape::One, tag: Tag::Nothing }, Step::Add1) => {
            Some(T { shape: Shape::Two, tag: Tag::Nothing })
        }
        (T { shape: Shape::Two, tag: Tag::Nothing }, Step::Link) => {
            Some(T { shape: Shape::Linked, tag: Tag::Nothing })
        }
        (T { shape: Shape::Linked, tag: Tag::Nothing }, Step::Unlink) => {
            Some(T { shape: Shape::Two, tag: Tag::Clearable })
        }
        (T { shape: Shape::Two, tag: Tag::Nothing }, Step::Identify) => {
            Some(T { shape: Shape::One, tag: Tag::Clearable })
        }
        _ => None,
    }
}

fn shortest(start: T, goal: T) -> Option<u32> {
    let mut seen = BTreeSet::from([start]);
    let mut q = VecDeque::from([(start, 0u32)]);
    let steps = [Step::Add0, Step::Add1, Step::Link, Step::Unlink, Step::Identify];
    while let Some((s, d)) = q.pop_front() {
        if s == goal {
            return Some(d);
        }
        for step in steps {
            if let Some(t) = perform(s, step) {
                if seen.insert(t) {
                    q.push_back((t, d + 1));
                }
            }
        }
    }
    None
}

#[test]
fn clearable_tag_costs_three_and_nothing_left_costs_one() {
    let start = T { shape: Shape::Empty, tag: Tag::Nothing };
    let nothing = T { shape: Shape::One, tag: Tag::Nothing };
    let clear = T { shape: Shape::One, tag: Tag::Clearable };
    let clear_rounds = shortest(start, clear).expect("clearable tag is reached");
    let nothing_rounds = shortest(start, nothing).expect("nothing-left tag is reached");
    assert_eq!(clear_rounds, 3);
    assert_eq!(nothing_rounds, 1);
    assert_ne!(nothing, clear);
    assert_ne!(clear_rounds, 1);
}
