//! Twelfth remainder: two tagged fixtures and a mark swap.
//!
//! Pin `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! C-M2 keeps the identification record on the result. Here the record's presence
//! is `tagged`, and the two marks say which relation listed a pair.
//! Identification sets the tag. The other three changes keep it.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Recorded {
    pub n: u32,
    pub tagged: bool,
    pub r_mark: u32,
    pub s_mark: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    AddTerm,
    AddAssertion,
    Remove,
    Identify,
}

pub fn kinds() -> [Kind; 4] {
    [Kind::AddTerm, Kind::AddAssertion, Kind::Remove, Kind::Identify]
}

pub fn one_ident() -> Recorded {
    Recorded {
        n: 1,
        tagged: true,
        r_mark: 0,
        s_mark: 0,
    }
}

pub fn one_plain() -> Recorded {
    Recorded {
        n: 1,
        tagged: false,
        r_mark: 0,
        s_mark: 0,
    }
}

pub fn between_tagged() -> Recorded {
    Recorded {
        n: 1,
        tagged: true,
        r_mark: 1,
        s_mark: 0,
    }
}

pub fn between_plain() -> Recorded {
    Recorded {
        n: 1,
        tagged: false,
        r_mark: 1,
        s_mark: 0,
    }
}

pub fn perform(s: Recorded, k: Kind) -> Recorded {
    match k {
        Kind::AddTerm => Recorded { n: s.n + 1, ..s },
        Kind::AddAssertion | Kind::Remove => s,
        Kind::Identify => Recorded {
            n: s.n.saturating_sub(1),
            tagged: true,
            ..s
        },
    }
}

pub fn run(s: Recorded, ks: &[Kind]) -> Recorded {
    let mut cur = s;
    for k in ks {
        cur = perform(cur, *k);
    }
    cur
}

pub fn swap(s: Recorded) -> Recorded {
    Recorded {
        n: s.n,
        tagged: s.tagged,
        r_mark: s.s_mark,
        s_mark: s.r_mark,
    }
}

pub fn sequences_up_to(bound: usize) -> Vec<Vec<Kind>> {
    let mut layers = vec![Vec::new()];
    let mut frontier = vec![Vec::new()];
    for _ in 0..bound {
        let mut next = Vec::new();
        for seq in &frontier {
            for k in kinds() {
                let mut grown = seq.clone();
                grown.push(k);
                next.push(grown);
            }
        }
        layers.extend(next.iter().cloned());
        frontier = next;
    }
    layers
}

pub fn no_restore_up_to(bound: usize) -> bool {
    let fixtures = [
        (one_ident(), one_plain()),
        (between_tagged(), between_plain()),
    ];
    if one_ident() == between_tagged() {
        return false;
    }
    let seqs = sequences_up_to(bound);
    for (tagged, plain) in fixtures {
        if tagged.tagged == plain.tagged || swap(tagged).tagged == swap(plain).tagged {
            return false;
        }
        if swap(tagged).n != tagged.n {
            return false;
        }
        for seq in &seqs {
            let out = run(tagged, seq);
            if out == plain || out.tagged != true {
                return false;
            }
        }
    }
    let moved = swap(between_tagged());
    moved.r_mark == 0 && moved.s_mark == 1 && moved.tagged && moved.n == 1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn discharge_twelfth_two_fixtures_and_swap() {
        assert!(no_restore_up_to(4));
        assert_ne!(perform(one_ident(), Kind::AddTerm), one_plain());
        assert_ne!(perform(one_ident(), Kind::Identify), one_plain());
        assert_ne!(perform(between_tagged(), Kind::AddTerm), between_plain());
        assert_ne!(perform(between_tagged(), Kind::Identify), between_plain());
        assert_eq!(perform(between_tagged(), Kind::AddAssertion).tagged, true);
        assert_eq!(perform(between_tagged(), Kind::Remove).tagged, true);
    }
}
