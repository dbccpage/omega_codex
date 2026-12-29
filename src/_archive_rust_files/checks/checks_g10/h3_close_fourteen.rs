//! Fourteenth, fifteenth, and nineteenth walks.
//!
//! The anchored count 68 and the free count 19 are lengths of these walks.
//! They are not a closed form, and they are not literals returned in place of a walk.
//!
//! Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `code/eighth/state.py`, `code/eighth/changes.py`, `code/ninth/explore.py`,
//! `code/fourteenth/leftover.py`, `code/fourteenth/state.py` (`canonical_tagged`),
//! `code/fourteenth/changes.py`, `code/fourteenth/explore.py`,
//! `code/fifteenth/admission.py`, `code/fifteenth/changes.py`, `code/fifteenth/explore.py`,
//! `code/xry/state.py`, `code/xry/changes.py`, `code/xry/explore.py`,
//! `code/nineteenth/changes.py`, `code/nineteenth/explore.py`, `code/nineteenth/evidence.py`.
//!
//! Bounds: fourteenth and fifteenth, 2 terms and 5 rounds; nineteenth, 3 terms and 12 rounds.
//! The walks are the ledgers' computed checks. A pass is not a proof of the Lean theorems,
//! and it is not a closed form for the 68 and the 19.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rel {
    R,
    S,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Identify,
    Remove,
    AddTerm,
    AddAssertion,
}

#[derive(Clone, Copy, Debug)]
struct Change {
    kind: Kind,
    rel: Rel,
    x: u8,
    y: u8,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Multi {
    n: u8,
    r: Vec<u32>,
    s: Vec<u32>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Tag {
    Nothing,
    Pair(u8, u8),
    Merge(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RawLeft {
    Nothing,
    Pair(u8, u8),
    Merge(u8, u8),
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Tagged14 {
    state: Multi,
    tag: Tag,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Adm {
    Not,
    Yes,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Tagged15 {
    state: Multi,
    adm: Adm,
}

fn permutations(n: u8) -> Vec<Vec<u8>> {
    fn rec(n: u8, used: &mut [bool], cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
        if cur.len() == n as usize {
            out.push(cur.clone());
            return;
        }
        for i in 0..n {
            if used[i as usize] {
                continue;
            }
            used[i as usize] = true;
            cur.push(i);
            rec(n, used, cur, out);
            cur.pop();
            used[i as usize] = false;
        }
    }
    let mut out = Vec::new();
    if n == 0 {
        out.push(Vec::new());
        return out;
    }
    rec(n, &mut vec![false; n as usize], &mut Vec::new(), &mut out);
    out
}

struct Perms {
    by_n: Vec<Vec<Vec<u8>>>,
}

fn perms_upto(max_n: u8) -> Perms {
    let mut by_n = Vec::new();
    for n in 0..=max_n {
        by_n.push(permutations(n));
    }
    Perms { by_n }
}

fn permute_table(table: &[u32], n: u8, p: &[u8]) -> Vec<u32> {
    let n = n as usize;
    let mut out = vec![0; n * n];
    for x in 0..n {
        for y in 0..n {
            let k = table[x * n + y];
            if k != 0 {
                out[p[x] as usize * n + p[y] as usize] = k;
            }
        }
    }
    out
}

fn canonical_multi(st: &Multi, perms: &Perms) -> Multi {
    let mut best_r: Option<Vec<u32>> = None;
    let mut best_s: Option<Vec<u32>> = None;
    for p in &perms.by_n[st.n as usize] {
        let r = permute_table(&st.r, st.n, p);
        let s = permute_table(&st.s, st.n, p);
        let better = match (&best_r, &best_s) {
            (Some(br), Some(bs)) => (&r, &s) < (br, bs),
            _ => true,
        };
        if better {
            best_r = Some(r);
            best_s = Some(s);
        }
    }
    Multi {
        n: st.n,
        r: best_r.expect("a rewriting"),
        s: best_s.expect("a rewriting"),
    }
}

fn size_of(st: &Multi) -> u32 {
    st.n as u32 + st.r.iter().sum::<u32>() + st.s.iter().sum::<u32>()
}

fn cell(table: &[u32], n: u8, x: u8, y: u8) -> u32 {
    table[x as usize * n as usize + y as usize]
}

fn changes_of(st: &Multi) -> Vec<Change> {
    let n = st.n;
    let mut out = Vec::new();
    for x in 0..n {
        for y in (x + 1)..n {
            out.push(Change {
                kind: Kind::Identify,
                rel: Rel::R,
                x,
                y,
            });
        }
    }
    for rel in [Rel::R, Rel::S] {
        let table = if rel == Rel::R { &st.r } else { &st.s };
        for x in 0..n {
            for y in 0..n {
                if cell(table, n, x, y) > 0 {
                    out.push(Change {
                        kind: Kind::Remove,
                        rel,
                        x,
                        y,
                    });
                }
            }
        }
    }
    out.push(Change {
        kind: Kind::AddTerm,
        rel: Rel::R,
        x: 0,
        y: 0,
    });
    for rel in [Rel::R, Rel::S] {
        for x in 0..n {
            for y in 0..n {
                out.push(Change {
                    kind: Kind::AddAssertion,
                    rel,
                    x,
                    y,
                });
            }
        }
    }
    out
}

fn identification_map(n: u8, x: u8, y: u8) -> Vec<u8> {
    (0..n)
        .map(|t| if t == y { x } else if t > y { t - 1 } else { t })
        .collect()
}

fn image(table: &[u32], n: u8, q: &[u8]) -> Vec<u32> {
    let nn = (n - 1) as usize;
    let mut mult = vec![0u32; nn * nn];
    let n_us = n as usize;
    for x in 0..n_us {
        for y in 0..n_us {
            let k = table[x * n_us + y];
            if k != 0 {
                let qx = q[x] as usize;
                let qy = q[y] as usize;
                mult[qx * nn + qy] += k;
            }
        }
    }
    mult
}

fn add_term_table(table: &[u32], n: u8) -> Vec<u32> {
    let n_us = n as usize;
    let m = n_us + 1;
    let mut grown = vec![0u32; m * m];
    for u in 0..n_us {
        for v in 0..n_us {
            grown[u * m + v] = table[u * n_us + v];
        }
    }
    grown
}

fn perform(st: &Multi, c: &Change) -> Multi {
    match c.kind {
        Kind::Identify => {
            let q = identification_map(st.n, c.x, c.y);
            Multi {
                n: st.n - 1,
                r: image(&st.r, st.n, &q),
                s: image(&st.s, st.n, &q),
            }
        }
        Kind::Remove => {
            let mut r = st.r.clone();
            let mut s = st.s.clone();
            let i = c.x as usize * st.n as usize + c.y as usize;
            match c.rel {
                Rel::R => r[i] -= 1,
                Rel::S => s[i] -= 1,
            }
            Multi { n: st.n, r, s }
        }
        Kind::AddTerm => Multi {
            n: st.n + 1,
            r: add_term_table(&st.r, st.n),
            s: add_term_table(&st.s, st.n),
        },
        Kind::AddAssertion => {
            let mut r = st.r.clone();
            let mut s = st.s.clone();
            let i = c.x as usize * st.n as usize + c.y as usize;
            match c.rel {
                Rel::R => r[i] += 1,
                Rel::S => s[i] += 1,
            }
            Multi { n: st.n, r, s }
        }
    }
}

fn leftover_of(c: &Change) -> RawLeft {
    match c.kind {
        Kind::AddTerm | Kind::AddAssertion => RawLeft::Nothing,
        Kind::Remove => RawLeft::Pair(c.x, c.y),
        Kind::Identify => RawLeft::Merge(c.x, c.y),
    }
}

fn joint_min(state: &Multi, terms: &[u8], perms: &Perms) -> (Multi, Vec<u8>) {
    let mut best: Option<(Vec<u32>, Vec<u32>, Vec<u8>)> = None;
    for p in &perms.by_n[state.n as usize] {
        let r = permute_table(&state.r, state.n, p);
        let s = permute_table(&state.s, state.n, p);
        let moved: Vec<u8> = terms.iter().map(|t| p[*t as usize]).collect();
        let better = match &best {
            Some((br, bs, bt)) => (&r, &s, &moved) < (br, bs, bt),
            None => true,
        };
        if better {
            best = Some((r, s, moved));
        }
    }
    let (r, s, moved) = best.expect("a rewriting");
    (Multi { n: state.n, r, s }, moved)
}

fn canonical_tagged(state: &Multi, raw: RawLeft, perms: &Perms) -> Tagged14 {
    match raw {
        RawLeft::Nothing => Tagged14 {
            state: canonical_multi(state, perms),
            tag: Tag::Nothing,
        },
        RawLeft::Pair(x, y) => {
            let (state, moved) = joint_min(state, &[x, y], perms);
            Tagged14 {
                state,
                tag: Tag::Pair(moved[0], moved[1]),
            }
        }
        RawLeft::Merge(u, v) => {
            let (state, moved) = joint_min(state, &[u.min(v)], perms);
            Tagged14 {
                state,
                tag: Tag::Merge(moved[0]),
            }
        }
    }
}

fn empty_multi() -> Multi {
    Multi {
        n: 0,
        r: Vec::new(),
        s: Vec::new(),
    }
}

fn explore_ninth(bound: u8, rounds: u32, perms: &Perms) -> BTreeMap<Multi, u32> {
    let root = canonical_multi(&empty_multi(), perms);
    let mut depth = BTreeMap::new();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    for r in 1..=rounds {
        let mut found = Vec::new();
        for st in &wave {
            for ch in changes_of(st) {
                let out = perform(st, &ch);
                if out.n > bound {
                    continue;
                }
                let out = canonical_multi(&out, perms);
                if !depth.contains_key(&out) {
                    depth.insert(out.clone(), r);
                    found.push(out);
                }
            }
        }
        wave = found;
    }
    depth
}

fn explore_tagged14(bound: u8, rounds: u32, perms: &Perms) -> BTreeMap<Tagged14, u32> {
    let root = Tagged14 {
        state: canonical_multi(&empty_multi(), perms),
        tag: Tag::Nothing,
    };
    let mut depth = BTreeMap::new();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    for r in 1..=rounds {
        let mut found = Vec::new();
        for tg in &wave {
            for ch in changes_of(&tg.state) {
                let out = perform(&tg.state, &ch);
                if out.n > bound {
                    continue;
                }
                let nxt = canonical_tagged(&out, leftover_of(&ch), perms);
                if !depth.contains_key(&nxt) {
                    depth.insert(nxt.clone(), r);
                    found.push(nxt);
                }
            }
        }
        wave = found;
    }
    depth
}

fn explore_tagged15(bound: u8, rounds: u32, perms: &Perms) -> BTreeMap<Tagged15, u32> {
    let root = Tagged15 {
        state: canonical_multi(&empty_multi(), perms),
        adm: Adm::Not,
    };
    let mut depth = BTreeMap::new();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    for r in 1..=rounds {
        let mut found = Vec::new();
        for tg in &wave {
            if tg.adm == Adm::Not {
                let nxt = Tagged15 {
                    state: tg.state.clone(),
                    adm: Adm::Yes,
                };
                if !depth.contains_key(&nxt) {
                    depth.insert(nxt.clone(), r);
                    found.push(nxt);
                }
            }
            for ch in changes_of(&tg.state) {
                let out = perform(&tg.state, &ch);
                if out.n > bound {
                    continue;
                }
                let nxt = Tagged15 {
                    state: canonical_multi(&out, perms),
                    adm: Adm::Not,
                };
                if !depth.contains_key(&nxt) {
                    depth.insert(nxt.clone(), r);
                    found.push(nxt);
                }
            }
        }
        wave = found;
    }
    depth
}

fn one_bare() -> Multi {
    Multi {
        n: 1,
        r: vec![0],
        s: vec![0],
    }
}

pub fn fourteenth_tagged_census_bound2_rounds5() {
    let perms = perms_upto(2);
    let empty = empty_multi();
    let first = changes_of(&empty);
    assert_eq!(first.len(), 1);
    assert!(matches!(first[0].kind, Kind::AddTerm));
    assert!(matches!(leftover_of(&first[0]), RawLeft::Nothing));

    let remove_r = Change {
        kind: Kind::Remove,
        rel: Rel::R,
        x: 0,
        y: 1,
    };
    let remove_s = Change {
        kind: Kind::Remove,
        rel: Rel::S,
        x: 0,
        y: 1,
    };
    assert_eq!(leftover_of(&remove_r), leftover_of(&remove_s));
    assert!(matches!(leftover_of(&remove_r), RawLeft::Pair(0, 1)));
    let identify = Change {
        kind: Kind::Identify,
        rel: Rel::R,
        x: 0,
        y: 1,
    };
    assert!(matches!(leftover_of(&identify), RawLeft::Merge(0, 1)));

    let ninth = explore_ninth(2, 5, &perms);
    let tagged = explore_tagged14(2, 5, &perms);
    assert_eq!(ninth.len(), 101);
    assert_eq!(tagged.len(), 131);

    let mut nothing_tags = 0u32;
    let mut failures = 0u32;
    for (tg, depth) in &tagged {
        let sz = size_of(&tg.state);
        if *depth != sz {
            failures += 1;
        }
        if tg.tag == Tag::Nothing {
            nothing_tags += 1;
            assert_eq!(*depth, sz, "a nothing tag is an arrival by addition");
        }
    }
    assert_eq!(nothing_tags, 101);
    assert_eq!(failures, 30);
    assert_eq!(tagged.len() as u32 - ninth.len() as u32, 30);

    let bare = one_bare();
    let nothing = Tagged14 {
        state: bare.clone(),
        tag: Tag::Nothing,
    };
    let pair = Tagged14 {
        state: bare.clone(),
        tag: Tag::Pair(0, 0),
    };
    let merge = Tagged14 {
        state: bare,
        tag: Tag::Merge(0),
    };
    assert_eq!(size_of(&nothing.state), 1);
    assert_eq!(tagged.get(&nothing).copied(), Some(1));
    // Task: reach the one-term state tagged `0ℓ0` from the empty start.
    // Comparison class: tagged steps of the four kinds.
    // Cost measure: number of tagged steps. The breadth-first cost is the minimum.
    assert_eq!(tagged.get(&pair).copied(), Some(3));
    assert_eq!(tagged.get(&merge).copied(), Some(3));
    assert!(pair.tag != nothing.tag && merge.tag != nothing.tag && pair.tag != merge.tag);
}

pub fn fifteenth_tagged_census_bound2_rounds5() {
    let perms = perms_upto(2);
    let ninth = explore_ninth(2, 5, &perms);
    let tagged = explore_tagged15(2, 5, &perms);
    assert_eq!(ninth.len(), 101);
    assert_eq!(tagged.len(), 137);

    let mut failures = 0u32;
    for (tg, depth) in &tagged {
        let sz = size_of(&tg.state);
        match tg.adm {
            Adm::Not => assert_eq!(*depth, sz),
            Adm::Yes => {
                assert_eq!(*depth, sz + 1);
                failures += 1;
            }
        }
    }
    assert_eq!(failures, 36);
    assert_eq!(tagged.len() as u32 - ninth.len() as u32, 36);

    let bare = one_bare();
    let not_admitted = Tagged15 {
        state: bare.clone(),
        adm: Adm::Not,
    };
    let admitted = Tagged15 {
        state: bare,
        adm: Adm::Yes,
    };
    assert_eq!(size_of(&not_admitted.state), 1);
    assert_eq!(tagged.get(&not_admitted).copied(), Some(1));
    // Task: reach the one-term state recorded admitted, from the empty not-admitted start.
    // Comparison class: the four kinds, plus the admission record.
    // Cost measure: number of tagged steps. The breadth-first cost is the minimum.
    assert_eq!(tagged.get(&admitted).copied(), Some(2));
    assert_ne!(not_admitted.adm, admitted.adm);
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Xry {
    n: u8,
    mask: u32,
    names: Option<(u8, u8)>,
}

impl Xry {
    fn of(n: u8, pairs: &[(u8, u8)], names: Option<(u8, u8)>) -> Xry {
        let mut mask = 0u32;
        for &(x, y) in pairs {
            mask |= 1u32 << (x as u32 * n as u32 + y as u32);
        }
        Xry { n, mask, names }
    }

    fn has(&self, x: u8, y: u8) -> bool {
        let bit = x as u32 * self.n as u32 + y as u32;
        (self.mask >> bit) & 1 == 1
    }

    fn pairs(&self) -> Vec<(u8, u8)> {
        let mut out = Vec::new();
        for x in 0..self.n {
            for y in 0..self.n {
                if self.has(x, y) {
                    out.push((x, y));
                }
            }
        }
        out
    }

    fn legal(&self) -> bool {
        (0..self.n).all(|i| !self.has(i, i))
    }
}

fn rewrite_mask(mask: u32, n: u8, p: &[u8]) -> u32 {
    let n_us = n as usize;
    let mut out = 0u32;
    for x in 0..n_us {
        for y in 0..n_us {
            let bit = x * n_us + y;
            if (mask >> bit) & 1 == 1 {
                let nb = p[x] as usize * n_us + p[y] as usize;
                out |= 1u32 << nb;
            }
        }
    }
    out
}

fn canonical_xry(st: &Xry, perms: &Perms) -> Xry {
    let mut best: Option<(u32, u8, u8)> = None;
    for p in &perms.by_n[st.n as usize] {
        let mask = rewrite_mask(st.mask, st.n, p);
        let (a, b) = match st.names {
            None => (0, 0),
            Some((na, nb)) => (p[na as usize], p[nb as usize]),
        };
        let cand = (mask, a, b);
        if best.map(|b| cand < b).unwrap_or(true) {
            best = Some(cand);
        }
    }
    let (mask, a, b) = best.expect("a rewriting");
    Xry {
        n: st.n,
        mask,
        names: st.names.map(|_| (a, b)),
    }
}

#[derive(Clone, Copy, Debug)]
enum XKind {
    Identify,
    Remove,
    AddTerm,
    AddAssertion,
}

#[derive(Clone, Copy, Debug)]
struct XChange {
    kind: XKind,
    x: u8,
    y: u8,
}

fn base_changes(st: &Xry) -> Vec<XChange> {
    let mut out = Vec::new();
    for x in 0..st.n {
        for y in (x + 1)..st.n {
            out.push(XChange {
                kind: XKind::Identify,
                x,
                y,
            });
        }
    }
    for (x, y) in st.pairs() {
        out.push(XChange {
            kind: XKind::Remove,
            x,
            y,
        });
    }
    out.push(XChange {
        kind: XKind::AddTerm,
        x: 0,
        y: 0,
    });
    for x in 0..st.n {
        for y in 0..st.n {
            if !st.has(x, y) {
                out.push(XChange {
                    kind: XKind::AddAssertion,
                    x,
                    y,
                });
            }
        }
    }
    out
}

fn base_obstructed(st: &Xry, c: &XChange) -> bool {
    match c.kind {
        XKind::Identify => st.has(c.x, c.y) || st.has(c.y, c.x),
        XKind::AddAssertion if c.x == c.y => true,
        _ => false,
    }
}

fn perform_base(st: &Xry, c: &XChange) -> Xry {
    match c.kind {
        XKind::AddTerm => Xry::of(st.n + 1, &st.pairs(), st.names),
        XKind::Identify => {
            let q = identification_map(st.n, c.x, c.y);
            let pairs: Vec<(u8, u8)> = st
                .pairs()
                .into_iter()
                .map(|(a, b)| (q[a as usize], q[b as usize]))
                .collect();
            let names = st.names.map(|(a, b)| (q[a as usize], q[b as usize]));
            Xry::of(st.n - 1, &pairs, names)
        }
        XKind::Remove => {
            let pairs: Vec<(u8, u8)> = st.pairs().into_iter().filter(|p| *p != (c.x, c.y)).collect();
            Xry::of(st.n, &pairs, st.names)
        }
        XKind::AddAssertion => {
            let mut pairs = st.pairs();
            pairs.push((c.x, c.y));
            Xry::of(st.n, &pairs, st.names)
        }
    }
}

fn answer_exits(st: &Xry, c: &XChange, bound: u8) -> u32 {
    if !base_obstructed(st, c) {
        return 0;
    }
    match c.kind {
        XKind::AddAssertion if st.n + 1 > bound => 2,
        _ => 0,
    }
}

struct BaseRun {
    depth: BTreeMap<Xry, u32>,
    frontier: u32,
}

fn explore_base(start: &Xry, bound: u8, rounds: u32, perms: &Perms) -> BaseRun {
    let root = canonical_xry(start, perms);
    let mut depth = BTreeMap::new();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    let mut frontier = 0u32;
    for rnd in 1..=rounds {
        let mut found = Vec::new();
        for st in &wave {
            for ch in base_changes(st) {
                if base_obstructed(st, &ch) {
                    frontier += answer_exits(st, &ch, bound);
                    continue;
                }
                let out = perform_base(st, &ch);
                if out.n > bound {
                    frontier += 1;
                    continue;
                }
                let out = canonical_xry(&out, perms);
                if !depth.contains_key(&out) {
                    depth.insert(out.clone(), rnd);
                    found.push(out);
                }
            }
        }
        if found.is_empty() {
            break;
        }
        wave = found;
    }
    BaseRun { depth, frontier }
}

#[derive(Clone, Copy, Debug)]
struct PartialStep {
    u: u8,
    v: u8,
    pair: (u8, u8),
    survivor: u8,
}

fn mentions(pair: (u8, u8), u: u8, v: u8) -> bool {
    pair.0 == u || pair.0 == v || pair.1 == u || pair.1 == v
}

fn both_ends(pair: (u8, u8), u: u8, v: u8) -> bool {
    (pair.0 == u && pair.1 == v) || (pair.0 == v && pair.1 == u)
}

fn rewrite_one(pair: (u8, u8), u: u8, v: u8, survivor: u8) -> (u8, u8) {
    let sub = |t: u8| {
        if t == u || t == v {
            survivor
        } else {
            t
        }
    };
    (sub(pair.0), sub(pair.1))
}

fn partials(st: &Xry, cooccur_only: bool) -> Vec<PartialStep> {
    let mut out = Vec::new();
    let pairs = st.pairs();
    for u in 0..st.n {
        for v in (u + 1)..st.n {
            for pair in &pairs {
                if cooccur_only {
                    if !both_ends(*pair, u, v) {
                        continue;
                    }
                } else if !mentions(*pair, u, v) {
                    continue;
                }
                for survivor in [u, v] {
                    if rewrite_one(*pair, u, v, survivor) == *pair {
                        continue;
                    }
                    out.push(PartialStep {
                        u,
                        v,
                        pair: *pair,
                        survivor,
                    });
                }
            }
        }
    }
    out
}

fn perform_partial(st: &Xry, step: &PartialStep) -> Xry {
    let rewritten = rewrite_one(step.pair, step.u, step.v, step.survivor);
    let mut pairs: Vec<(u8, u8)> = st.pairs().into_iter().filter(|p| *p != step.pair).collect();
    pairs.push(rewritten);
    Xry::of(st.n, &pairs, st.names)
}

fn partial_obstructed(st: &Xry, step: &PartialStep) -> bool {
    !perform_partial(st, step).legal()
}

struct PartialRun {
    depth: BTreeMap<Xry, u32>,
    new_per_round: Vec<u32>,
    performed: u32,
    obstructed: u32,
    frontier: u32,
}

fn explore_partial(start: &Xry, bound: u8, rounds: u32, cooccur_only: bool, perms: &Perms) -> PartialRun {
    let root = canonical_xry(start, perms);
    let mut depth = BTreeMap::new();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    let mut new_per_round = vec![1u32];
    let mut performed = 0u32;
    let mut obstructed = 0u32;
    let mut frontier = 0u32;
    for rnd in 1..=rounds {
        let mut found = Vec::new();
        for st in &wave {
            for ch in base_changes(st) {
                if matches!(ch.kind, XKind::Identify) {
                    continue;
                }
                if matches!(ch.kind, XKind::AddTerm) && st.n >= bound {
                    frontier += 1;
                    continue;
                }
                if base_obstructed(st, &ch) {
                    continue;
                }
                let out = canonical_xry(&perform_base(st, &ch), perms);
                if !depth.contains_key(&out) {
                    depth.insert(out.clone(), rnd);
                    found.push(out);
                }
            }
            for step in partials(st, cooccur_only) {
                if partial_obstructed(st, &step) {
                    obstructed += 1;
                    continue;
                }
                performed += 1;
                let out = canonical_xry(&perform_partial(st, &step), perms);
                if !depth.contains_key(&out) {
                    depth.insert(out.clone(), rnd);
                    found.push(out);
                }
            }
        }
        new_per_round.push(found.len() as u32);
        if found.is_empty() {
            break;
        }
        wave = found;
    }
    PartialRun {
        depth,
        new_per_round,
        performed,
        obstructed,
        frontier,
    }
}

fn given(bra: bool, anchored: bool) -> Xry {
    let mut pairs = vec![(0u8, 1u8)];
    if bra {
        pairs.push((1, 0));
    }
    let names = if anchored { Some((0, 1)) } else { None };
    Xry::of(2, &pairs, names)
}

struct Census {
    partial: usize,
    cooccur: usize,
    base: usize,
    missing: usize,
    missing_names_one_term: usize,
    missing_one_term: usize,
    extra: usize,
    performed: u32,
    obstructed: u32,
    cooccur_performed: u32,
    cooccur_obstructed: u32,
    min_terms: u8,
    frontier: u32,
    new_per_round: Vec<u32>,
    base_frontier: u32,
    sets_differ: usize,
    term_dropped: usize,
    bad_obstruction: usize,
    bad_removal: usize,
    broad_keys: BTreeSet<Xry>,
}

fn census(bra: bool, anchored: bool, perms: &Perms) -> Census {
    let start = given(bra, anchored);
    let broad = explore_partial(&start, 3, 12, false, perms);
    let narrow = explore_partial(&start, 3, 12, true, perms);
    let base = explore_base(&start, 3, 12, perms);
    let broad_keys: BTreeSet<Xry> = broad.depth.keys().cloned().collect();
    let narrow_keys: BTreeSet<Xry> = narrow.depth.keys().cloned().collect();
    let sets_differ = broad_keys.symmetric_difference(&narrow_keys).count();
    let mut missing = 0usize;
    let mut missing_names_one_term = 0usize;
    let mut missing_one_term = 0usize;
    let mut extra = 0usize;
    for st in base.depth.keys() {
        if !broad.depth.contains_key(st) {
            missing += 1;
            if st.names.map(|(a, b)| a == b).unwrap_or(false) {
                missing_names_one_term += 1;
            }
            if st.n == 1 {
                missing_one_term += 1;
            }
        }
    }
    for st in broad.depth.keys() {
        if !base.depth.contains_key(st) {
            extra += 1;
        }
    }
    let term_dropped = broad.depth.keys().filter(|st| st.n < start.n).count();
    let mut bad_obstruction = 0usize;
    let mut bad_removal = 0usize;
    for st in broad.depth.keys() {
        for step in partials(st, false) {
            let between = both_ends(step.pair, step.u, step.v);
            if between != partial_obstructed(st, &step) {
                bad_obstruction += 1;
            }
            if !between {
                continue;
            }
            let cleared = canonical_xry(
                &perform_base(
                    st,
                    &XChange {
                        kind: XKind::Remove,
                        x: step.pair.0,
                        y: step.pair.1,
                    },
                ),
                perms,
            );
            if !broad.depth.contains_key(&cleared) {
                bad_removal += 1;
            }
        }
    }
    let min_terms = broad.depth.keys().map(|st| st.n).min().unwrap();
    Census {
        partial: broad.depth.len(),
        cooccur: narrow.depth.len(),
        base: base.depth.len(),
        missing,
        missing_names_one_term,
        missing_one_term,
        extra,
        performed: broad.performed,
        obstructed: broad.obstructed,
        cooccur_performed: narrow.performed,
        cooccur_obstructed: narrow.obstructed,
        min_terms,
        frontier: broad.frontier,
        new_per_round: broad.new_per_round,
        base_frontier: base.frontier,
        sets_differ,
        term_dropped,
        bad_obstruction,
        bad_removal,
        broad_keys,
    }
}

pub fn nineteenth_one_pair_census_bound3_rounds12() {
    let side = Xry::of(3, &[(0, 2)], Some((0, 1)));
    let step = PartialStep {
        u: 0,
        v: 1,
        pair: (0, 2),
        survivor: 1,
    };
    let out = perform_partial(&side, &step);
    assert_eq!(out.n, 3);
    assert_eq!(out.names, Some((0, 1)));
    assert!(out.has(1, 2));
    assert!(!out.has(0, 2));
    assert!(out.legal());
    let identified = perform_base(
        &side,
        &XChange {
            kind: XKind::Identify,
            x: 0,
            y: 1,
        },
    );
    assert_eq!(identified.n, 2);
    assert_ne!(out, identified);

    let perms = perms_upto(3);
    let anchored_arb = census(false, true, &perms);
    let free_arb = census(false, false, &perms);
    let anchored_bra = census(true, true, &perms);
    let free_bra = census(true, false, &perms);

    // Task: reach a one-term state from what is given by one-pair rewrites and the other three kinds.
    // Comparison class: those changes, names kept and names forgotten, `bra` asserted or not.
    // Cost measure: term-set cardinality. The walk's least count is 2.
    for run in [&anchored_arb, &free_arb, &anchored_bra, &free_bra] {
        assert_eq!(run.min_terms, 2);
        assert_eq!(run.extra, 0);
        assert_eq!(run.sets_differ, 0);
        assert_eq!(run.term_dropped, 0);
        assert_eq!(run.cooccur_performed, 0);
        assert_eq!(run.bad_obstruction, 0);
        assert_eq!(run.bad_removal, 0);
        assert_eq!(run.partial, run.cooccur);
    }
    assert_eq!(anchored_arb.broad_keys, anchored_bra.broad_keys);
    assert_eq!(free_arb.broad_keys, free_bra.broad_keys);

    assert_eq!(anchored_arb.partial, 68);
    assert_eq!(anchored_arb.base, 109);
    assert_eq!(anchored_arb.missing, 41);
    assert_eq!(anchored_arb.missing_names_one_term, 41);
    assert_eq!(anchored_arb.missing_one_term, 1);
    assert_eq!(anchored_arb.performed, 384);
    assert_eq!(anchored_arb.obstructed, 392);
    assert_eq!(anchored_arb.cooccur_obstructed, 392);
    assert_eq!(anchored_arb.frontier, 64);
    assert_eq!(anchored_arb.new_per_round, vec![1, 3, 9, 20, 22, 11, 2, 0]);
    assert_eq!(anchored_arb.base_frontier, 700);

    assert_eq!(anchored_bra.partial, 68);
    assert_eq!(anchored_bra.base, 109);
    assert_eq!(anchored_bra.missing, 41);
    assert_eq!(anchored_bra.missing_one_term, 1);
    assert_eq!(anchored_bra.performed, 384);
    assert_eq!(anchored_bra.obstructed, 392);
    assert_eq!(anchored_bra.frontier, 64);
    assert_eq!(anchored_bra.new_per_round, vec![1, 3, 11, 29, 20, 4, 0]);
    assert_eq!(anchored_bra.base_frontier, 700);

    assert_eq!(free_arb.partial, 19);
    assert_eq!(free_arb.base, 20);
    assert_eq!(free_arb.missing, 1);
    assert_eq!(free_arb.missing_names_one_term, 0);
    assert_eq!(free_arb.missing_one_term, 1);
    assert_eq!(free_arb.performed, 96);
    assert_eq!(free_arb.obstructed, 102);
    assert_eq!(free_arb.cooccur_obstructed, 102);
    assert_eq!(free_arb.frontier, 16);
    assert_eq!(free_arb.new_per_round, vec![1, 3, 5, 4, 4, 1, 1, 0]);
    assert_eq!(free_arb.base_frontier, 112);

    assert_eq!(free_bra.partial, 19);
    assert_eq!(free_bra.base, 20);
    assert_eq!(free_bra.missing, 1);
    assert_eq!(free_bra.missing_names_one_term, 0);
    assert_eq!(free_bra.missing_one_term, 1);
    assert_eq!(free_bra.performed, 96);
    assert_eq!(free_bra.obstructed, 102);
    assert_eq!(free_bra.frontier, 16);
    assert_eq!(free_bra.new_per_round, vec![1, 2, 5, 9, 1, 1, 0]);
    assert_eq!(free_bra.base_frontier, 112);
}
