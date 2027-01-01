//! Generator and disguise falsifiers. AuthorityEffect: None.
use omega_homology::graph_f2::GraphCohomologyF2;
use omega_number_theory::gf2::F2Vector;
use omega_woland_bench::disguise::{render, roster, Disguise, Instance};
use omega_woland_bench::instance::{
    generate_sign, generate_tournament, inject_defect, BenchRefusal, RenderPlan, SignGraph,
    SignPlan, Truth,
};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

fn clean(seed: u64, obstructed: bool) -> SignPlan {
    generate_sign(seed, 10, 5, obstructed).expect("plan")
}

fn rendered(seed: u64, disguise: Disguise, obstructed: bool) -> Instance {
    let plan = RenderPlan::Sign {
        plan: clean(seed, obstructed),
        defect: None,
    };
    render(&plan, disguise, seed).expect("render")
}

fn cohomology(graph: &SignGraph) -> (GraphCohomologyF2, F2Vector, BTreeMap<String, usize>) {
    let index: BTreeMap<String, usize> = graph
        .vertices
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), i))
        .collect();
    let edges = graph
        .edges
        .iter()
        .map(|e| (index[&e.a], index[&e.b]))
        .collect();
    let bits: Vec<u8> = graph.edges.iter().map(|e| u8::from(e.flipped)).collect();
    (
        GraphCohomologyF2::new(graph.vertices.len(), edges).expect("graph"),
        F2Vector::from_bits(&bits).expect("bits"),
        index,
    )
}

#[test]
fn same_seed_same_bytes() {
    // Frozen physics texts for 10 spins, 9 tree edges and 5 extra edges.
    // Independent replay of the sign and render seed streams fixes all bytes.
    let first = rendered(7, Disguise::Physics, false).text;
    let second = rendered(8, Disguise::Physics, false).text;
    for (text, first_coupling, digest) in [
        (
            &first,
            "S07 and S01 are ferromagnetically coupled.",
            "02ca21c273155bd0801de0e7d44e51d8f102e7c7184389642ba11294b9e9cf4b",
        ),
        (
            &second,
            "S09 and S05 are ferromagnetically coupled.",
            "8ebb83a1f10ceea8e9915a1534500405de82bc54d41454255fd2ea7d60574d4a",
        ),
    ] {
        assert_eq!(text.lines().count(), 17);
        assert_eq!(text.lines().nth(2), Some(first_coupling));
        assert_eq!(hex::encode(Sha256::digest(text.as_bytes())), digest);
    }
    assert_eq!(rendered(7, Disguise::Physics, false).text, first);
    assert_ne!(first, second);
}

#[test]
fn gauge_truth_satisfies_coboundary() {
    for seed in 0..200 {
        let plan = clean(seed, false);
        let (h, sigma, _) = cohomology(&plan.graph);
        assert!(
            h.solve_coboundary(&sigma).expect("solve").is_some(),
            "seed {seed}"
        );
        let Truth::Gauge { gauge } = &plan.truth else {
            panic!("gauge truth")
        };
        for e in &plan.graph.edges {
            assert_eq!(gauge[&e.a] ^ gauge[&e.b], e.flipped, "seed {seed}");
        }
    }
}

#[test]
fn obstructed_truth_is_even_and_pairs_to_one() {
    for seed in 0..200 {
        let plan = clean(seed, true);
        let (h, sigma, _) = cohomology(&plan.graph);
        assert!(
            h.solve_coboundary(&sigma).expect("solve").is_none(),
            "seed {seed}"
        );
        let Truth::Obstructed { cycle } = &plan.truth else {
            panic!("cycle truth")
        };
        assert!(!cycle.is_empty());
        let mut degree: BTreeMap<&str, u32> = BTreeMap::new();
        let mut odd = false;
        for (a, b) in cycle {
            *degree.entry(a).or_default() += 1;
            *degree.entry(b).or_default() += 1;
            let edge = plan
                .graph
                .edges
                .iter()
                .find(|e| (&e.a, &e.b) == (a, b) || (&e.a, &e.b) == (b, a))
                .expect("cycle edge is a graph edge");
            odd ^= edge.flipped;
        }
        assert!(degree.values().all(|d| d % 2 == 0), "seed {seed}");
        assert!(odd, "seed {seed}");
    }
}

#[test]
fn cycle_rank_is_as_requested() {
    let plan = clean(3, true);
    let (h, _, _) = cohomology(&plan.graph);
    assert_eq!(h.cycle_rank(), 5);
    assert_eq!(rendered(3, Disguise::Math, true).cycle_rank, 5);
}

#[test]
fn four_disguises_share_one_carrier() {
    let plan = RenderPlan::Sign {
        plan: clean(11, true),
        defect: None,
    };
    let math = render(&plan, Disguise::Math, 11).expect("math");
    let math_carrier = math.carrier.clone().expect("carrier");
    for disguise in Disguise::SIGN {
        let other = render(&plan, disguise, 11).expect("render");
        let carrier = other.carrier.expect("carrier");
        let rename: BTreeMap<&String, &String> = math_carrier
            .vertices
            .iter()
            .zip(&carrier.vertices)
            .collect();
        assert_eq!(carrier.edges.len(), math_carrier.edges.len());
        for (m, o) in math_carrier.edges.iter().zip(&carrier.edges) {
            assert_eq!(
                (rename[&m.a], rename[&m.b], m.flipped),
                (&o.a, &o.b, o.flipped)
            );
        }
        assert!(matches!(other.truth, Truth::Obstructed { .. }));
    }
}

#[test]
fn names_are_prefix_free_ascii() {
    for disguise in [
        Disguise::Math,
        Disguise::Physics,
        Disguise::Alliances,
        Disguise::Ledger,
        Disguise::Condorcet,
    ] {
        let names = roster(disguise);
        assert!(names.len() >= 17, "{disguise:?}");
        for a in &names {
            assert!(a.is_ascii(), "{a}");
            for b in &names {
                assert!(a == b || !b.starts_with(a.as_str()), "{a} prefixes {b}");
            }
        }
    }
}

#[test]
fn defects_render_their_code() {
    for code in [
        BenchRefusal::MissingSign,
        BenchRefusal::ContradictorySign,
        BenchRefusal::DanglingReference,
    ] {
        for disguise in Disguise::SIGN {
            let base = clean(5, false);
            let clean_text = render(
                &RenderPlan::Sign {
                    plan: base.clone(),
                    defect: None,
                },
                disguise,
                5,
            )
            .expect("clean")
            .text;
            let defect = inject_defect(&base, code, 9).expect("defect");
            let instance = render(&defect, disguise, 5).expect("render");
            assert_eq!(instance.truth, Truth::Defect { code });
            assert!(instance.carrier.is_none());
            assert_ne!(instance.text, clean_text, "{code:?} {disguise:?}");
        }
    }
    assert_eq!(
        inject_defect(&clean(5, false), BenchRefusal::NotZ2Family, 1)
            .unwrap_err()
            .code(),
        "DEFECT_INVALID"
    );
}

#[test]
fn tournament_truth_checks() {
    for seed in 0..100 {
        for has_winner in [true, false] {
            let t = generate_tournament(seed, 6, has_winner).expect("tournament");
            let beats: BTreeSet<(String, String)> = t.beats.iter().cloned().collect();
            match &t.truth {
                Truth::Winner { winner } => {
                    assert!(has_winner);
                    for c in t.candidates.iter().filter(|c| *c != winner) {
                        assert!(beats.contains(&(winner.clone(), c.clone())));
                    }
                }
                Truth::NoWinner { beaten_by } => {
                    assert!(!has_winner);
                    for c in &t.candidates {
                        assert!(beats.contains(&(beaten_by[c].clone(), c.clone())));
                    }
                }
                other => panic!("unexpected {other:?}"),
            }
            let instance =
                render(&RenderPlan::Tournament(t), Disguise::Condorcet, seed).expect("render");
            assert!(instance.text.contains("C01"));
        }
    }
}

#[test]
fn disguise_mismatch_is_refused() {
    let t = generate_tournament(1, 4, true).expect("tournament");
    assert_eq!(
        render(&RenderPlan::Tournament(t), Disguise::Physics, 1)
            .unwrap_err()
            .code(),
        "DISGUISE_MISMATCH"
    );
    let sign = RenderPlan::Sign {
        plan: clean(1, false),
        defect: None,
    };
    assert_eq!(
        render(&sign, Disguise::Condorcet, 1).unwrap_err().code(),
        "DISGUISE_MISMATCH"
    );
}

#[test]
fn text_never_contains_truth_witness() {
    for seed in 0..50 {
        for disguise in Disguise::SIGN {
            for obstructed in [false, true] {
                let text = rendered(seed, disguise, obstructed).text.to_lowercase();
                for word in ["gauge", "cycle", "obstruct", "frustrated:"] {
                    assert!(!text.contains(word), "{word} in {disguise:?}");
                }
            }
        }
    }
}

#[test]
fn bad_sizes_are_refused() {
    assert_eq!(
        generate_sign(1, 1, 0, false).unwrap_err().code(),
        "SIZE_OUT_OF_RANGE"
    );
    assert_eq!(
        generate_sign(1, 4, 0, true).unwrap_err().code(),
        "SIZE_OUT_OF_RANGE"
    );
    assert_eq!(
        generate_sign(1, 4, 4, false).unwrap_err().code(),
        "SIZE_OUT_OF_RANGE"
    );
}
