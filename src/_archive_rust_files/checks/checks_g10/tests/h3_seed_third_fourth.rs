//! Third and fourth seeds: the up-to-writing clause, and the two-term closed form.
//!
//! Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Performed witnessing for `fm/lean/WitnessedDifference/H3SeedThirdFourth.lean`.
//! `N = 3` breadth-first search is the up-to-writing clause on indicator states.
//! Rounds `0..=100` are the counted two-term census. No round-100 state enumeration.

use std::collections::{BTreeSet, VecDeque};
use num_traits::ToPrimitive;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct St {
    terms: u8,
    edges: u16,
    a: u8,
    b: u8,
}

fn edge_bit(x: u8, y: u8) -> u16 {
    1u16 << (x * 3 + y)
}

fn pack(s: St) -> usize {
    (s.terms as usize)
        | ((s.edges as usize) << 3)
        | ((s.a as usize) << 12)
        | ((s.b as usize) << 14)
}

fn size_of(s: St) -> u32 {
    s.terms.count_ones() + s.edges.count_ones()
}

fn has_edge(s: St, x: u8, y: u8) -> bool {
    s.edges & edge_bit(x, y) != 0
}

fn legal(s: St) -> bool {
    (0..3u8).all(|x| !has_edge(s, x, x))
}

fn closed(s: St) -> bool {
    (0..3u8).all(|x| {
        (0..3u8).all(|y| {
            !has_edge(s, x, y) || (s.terms & (1 << x) != 0 && s.terms & (1 << y) != 0)
        })
    })
}

fn contains(sub: St, sup: St) -> bool {
    sub.terms & sup.terms == sub.terms
        && sub.edges & sup.edges == sub.edges
        && sub.a == sup.a
        && sub.b == sup.b
}

fn perms() -> Vec<[u8; 3]> {
    let mut out = Vec::new();
    for a in 0..3u8 {
        for b in 0..3u8 {
            if a == b {
                continue;
            }
            let c = (0..3u8).find(|x| *x != a && *x != b).unwrap();
            out.push([a, b, c]);
        }
    }
    out
}

fn rename_given(perm: [u8; 3], bra: bool) -> St {
    let mut s = St {
        terms: 0,
        edges: 0,
        a: perm[0],
        b: perm[1],
    };
    s.terms |= 1 << perm[0];
    s.terms |= 1 << perm[1];
    s.edges |= edge_bit(perm[0], perm[1]);
    if bra {
        s.edges |= edge_bit(perm[1], perm[0]);
    }
    s
}

fn steps(s: St) -> Vec<St> {
    let mut out = Vec::new();
    for t in 0..3u8 {
        if s.terms & (1 << t) == 0 {
            let mut n = s;
            n.terms |= 1 << t;
            out.push(n);
        }
    }
    for x in 0..3u8 {
        for y in 0..3u8 {
            if x != y
                && s.terms & (1 << x) != 0
                && s.terms & (1 << y) != 0
                && !has_edge(s, x, y)
            {
                let mut n = s;
                n.edges |= edge_bit(x, y);
                out.push(n);
            }
        }
    }
    out
}

fn bfs_check(start: St, reached: &mut [bool]) {
    let mut dist = vec![u32::MAX; 1 << 16];
    let mut q = VecDeque::new();
    let start_size = size_of(start);
    dist[pack(start)] = 0;
    q.push_back(start);
    while let Some(s) = q.pop_front() {
        let d = dist[pack(s)];
        assert_eq!(d + start_size, size_of(s));
        if d == 0 {
            assert_ne!(d + start_size, size_of(s) + 1);
        }
        assert!(legal(s));
        assert_ne!(s.a, s.b);
        assert!(has_edge(s, s.a, s.b));
        assert!((0..3u8).all(|x| !has_edge(s, x, x)));
        reached[pack(s)] = true;
        for n in steps(s) {
            let slot = pack(n);
            if dist[slot] == u32::MAX {
                dist[slot] = d + 1;
                q.push_back(n);
            }
        }
    }
}

fn canon(a: u128, b: u128) -> (u128, u128) {
    if a <= b { (a, b) } else { (b, a) }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Mul {
    arb: u32,
    bra: u32,
}

fn add_bra(s: Mul) -> Mul {
    Mul { arb: s.arb, bra: s.bra + 1 }
}

fn raise_arb(s: Mul) -> Mul {
    Mul { arb: s.arb + 1, bra: s.bra }
}

fn raise_bra(s: Mul) -> Mul {
    Mul { arb: s.arb, bra: s.bra + 1 }
}

#[test]
fn h3_seed_third_up_to_writing() {
    let ps = perms();
    assert_eq!(ps.len(), 6);
    let merged = [0u8, 0, 1];
    assert!(ps.iter().all(|p| *p != merged));

    let mut from_a = vec![false; 1 << 16];
    let mut from_b = vec![false; 1 << 16];
    for p in &ps {
        let a = rename_given(*p, false);
        let b = rename_given(*p, true);
        assert_eq!(size_of(a), 3);
        assert_eq!(size_of(b), 4);
        bfs_check(a, &mut from_a);
        bfs_check(b, &mut from_b);
    }

    let writings_a: Vec<St> = ps.iter().copied().map(|p| rename_given(p, false)).collect();
    let writings_b: Vec<St> = ps.iter().copied().map(|p| rename_given(p, true)).collect();
    let mut enumerated = 0u32;
    let mut legal_closed = 0u32;
    for terms in 0..8u8 {
        for edges in 0..512u16 {
            for a in 0..3u8 {
                for b in 0..3u8 {
                    enumerated += 1;
                    let s = St { terms, edges, a, b };
                    if !(legal(s) && closed(s)) {
                        continue;
                    }
                    legal_closed += 1;
                    let holds_a = writings_a.iter().any(|w| contains(*w, s));
                    let holds_b = writings_b.iter().any(|w| contains(*w, s));
                    assert_eq!(from_a[pack(s)], holds_a);
                    assert_eq!(from_b[pack(s)], holds_b);
                }
            }
        }
    }
    assert_eq!(enumerated, 36864);
    assert!(legal_closed > 0);
    assert!(legal_closed < enumerated);
    let anchor = rename_given([0, 1, 2], false);
    for n in steps(anchor) {
        assert!((0..3u8).all(|x| !has_edge(n, x, x)));
    }
}

#[test]
fn h3_seed_fourth_closed_form_and_bra_once() {
    let mut results = 0u128;
    let mut sequences = 0u128;
    for r in 0u128..=100 {
        let mut ordered = BTreeSet::new();
        let mut ordered_bra = BTreeSet::new();
        let mut free = BTreeSet::new();
        let mut free_bra = BTreeSet::new();
        let mut image = BTreeSet::new();
        for i in 0..=r {
            let arb = 1 + i;
            let bra = r - i;
            ordered.insert((arb, bra));
            ordered_bra.insert((arb, 1 + bra));
            free.insert(canon(arb, bra));
            free_bra.insert(canon(arb, 1 + bra));
            image.insert(canon(arb, bra + 1));
        }
        assert_eq!(ordered.len() as u128, r + 1);
        assert_eq!(ordered_bra.len() as u128, r + 1);
        assert_eq!(free.len() as u128, (r + 1) / 2 + 1);
        assert_eq!(free_bra.len() as u128, r / 2 + 1);
        assert_eq!(image, free_bra);
        assert!(free.iter().any(|(a, b)| *a == 0 || *b == 0));
        assert!(free_bra.iter().all(|(a, b)| *a >= 1 && *b >= 1));
        results += r + 1;
        sequences += 1u128 << r;
    }
    assert_eq!(results, 5151);
    assert_eq!(sequences, (1u128 << 101) - 1);

    for n in 0..=16u32 {
        let mut counts = vec![0u128; n as usize + 1];
        for mask in 0..(1u32 << n) {
            counts[mask.count_ones() as usize] += 1;
        }
        let mut total = 0u128;
        for k in 0..=u64::from(n) {
            let coefficient = engine_combinatorics::enumeration::binomial(u64::from(n), k)
                .expect("n <= 16 stays within the canonical choice bound")
                .to_u128().expect("C(n,k) fits u128 for n <= 16");
            assert_eq!(counts[k as usize], coefficient);
            total += counts[k as usize];
        }
        assert_eq!(total, 1u128 << n);
    }

    let mut row = 0u128;
    for k in 0..=100u64 {
        row += engine_combinatorics::enumeration::binomial(100, k)
            .expect("n=100 stays within the canonical choice bound")
            .to_u128().expect("C(100,k) fits u128");
    }
    assert_eq!(row, 1u128 << 100);

    for arb in 0..6u32 {
        for bra in 0..6u32 {
            let s = Mul { arb, bra };
            assert_eq!(add_bra(raise_arb(s)), raise_arb(add_bra(s)));
            assert_eq!(add_bra(raise_bra(s)), raise_bra(add_bra(s)));
            assert_eq!(add_bra(s).bra, s.bra + 1);
            let down = Mul { arb: add_bra(s).arb, bra: add_bra(s).bra - 1 };
            assert_eq!(down, s);
            if s.bra >= 1 {
                let lowered = Mul { arb: s.arb, bra: s.bra - 1 };
                assert_eq!(add_bra(lowered), s);
            } else {
                assert!(add_bra(s).bra >= 1);
                assert_ne!(s, add_bra(Mul { arb: s.arb, bra: 0 }));
            }
        }
    }
}
