//! Eleventh remainder on one two-term table.
//!
//! Pin `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Diagonals are zero and are not stored. Size is the term count plus the four cells.
//! `canonical_writing` renames letters by first occurrence.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Writing {
    pub a: u8,
    pub b: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Table {
    pub r01: u32,
    pub r10: u32,
    pub s01: u32,
    pub s10: u32,
}

pub fn two_between() -> Table {
    Table {
        r01: 1,
        r10: 0,
        s01: 0,
        s10: 0,
    }
}

pub fn collide() -> Writing {
    Writing { a: 0, b: 0 }
}

pub fn writing_left() -> Writing {
    Writing { a: 1, b: 0 }
}

pub fn writing_right() -> Writing {
    Writing { a: 0, b: 1 }
}

pub fn size(t: &Table) -> u32 {
    2 + t.r01 + t.r10 + t.s01 + t.s10
}

pub fn swap_relations(t: &Table) -> Table {
    Table {
        r01: t.s01,
        r10: t.s10,
        s01: t.r01,
        s10: t.r10,
    }
}

pub fn swap_names(t: &Table) -> Table {
    Table {
        r01: t.r10,
        r10: t.r01,
        s01: t.s10,
        s10: t.s01,
    }
}

pub fn determines_r(t: &Table, w: Writing) -> bool {
    w.a != w.b || (t.r01 == 0 && t.r10 == 0)
}

pub fn determines_s(t: &Table, w: Writing) -> bool {
    w.a != w.b || (t.s01 == 0 && t.s10 == 0)
}

pub fn coarser(w: Writing, c: Writing) -> bool {
    w.a != w.b || c.a == c.b
}

pub fn canonical_writing(w: Writing) -> Writing {
    if w.a == w.b {
        Writing { a: 0, b: 0 }
    } else {
        Writing { a: 0, b: 1 }
    }
}

pub fn collision_separates() -> bool {
    let t = two_between();
    let w = collide();
    !determines_r(&t, w) && determines_s(&t, w)
}

pub fn quotient_canonical() -> Writing {
    canonical_writing(writing_left())
}

pub fn eleventh_witness_ok() -> bool {
    let t = two_between();
    let rel = swap_relations(&t);
    let names = swap_names(&t);
    let left = writing_left();
    let right = writing_right();
    let canon = canonical_writing(left);
    collision_separates()
        && size(&rel) == size(&t)
        && size(&names) == size(&t)
        && size(&t) == 3
        && rel.s01 == 1
        && rel.r01 == 0
        && rel != t
        && names.r10 == 1
        && names.r01 == 0
        && names != t
        && left != right
        && canon == canonical_writing(right)
        && canon == Writing { a: 0, b: 1 }
        && coarser(left, collide())
        && coarser(right, collide())
        && !coarser(collide(), right)
        && canon != collide()
        && determines_r(&rel, collide())
        && !determines_s(&rel, collide())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn discharge_eleventh_collision_swap_and_quotient() {
        assert!(eleventh_witness_ok());
        assert_eq!(quotient_canonical(), Writing { a: 0, b: 1 });
    }
}
