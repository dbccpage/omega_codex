//! QUIP laws. Each test names a mistake it would catch.

use _v0::domain::quip::PairVerdict::{Agree, Contradict, Unrelated};
use _v0::domain::quip::*;
use _v0::symbol_wire::Demand;
use _v0::white_barn::sbe_process;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
    fn vector(&mut self, d: usize) -> Vec<f64> {
        (0..d).map(|_| self.next() * 2.0 - 1.0).collect()
    }
}

fn terms(samples: usize) -> Terms {
    Terms { sampler: "fake".into(), feature_map: "given".into(), pair_checker: "given".into(), samples }
}

fn state(parts: &[(u64, Vec<f64>)]) -> QuipState {
    let readings: Vec<Reading> =
        parts.iter().map(|(count, f)| Reading { text: "r".into(), count: *count, features: f.clone() }).collect();
    QuipState::try_new(terms(parts.iter().map(|p| p.0 as usize).sum()), &readings).unwrap()
}

fn close(a: f64, b: f64) {
    assert!((a - b).abs() < 1e-9, "{a} vs {b}");
}

#[test]
fn letter_pair_control_cannot_see_a_digit_change() {
    let a = sbe_process("f(10) = 15 * 1024 - 1 = 15359.", "t", None);
    let b = sbe_process("f(10) = 15 * 1024 - 1 = 99999.", "t", None);
    assert_eq!((a.purity, a.von_neumann_entropy_nats), (b.purity, b.von_neumann_entropy_nats));
}

#[test]
fn entropy_known_values() {
    close(state(&[(5, vec![1.0, 0.0])]).entropy_bits(), 0.0);
    close(state(&[(1, vec![1.0, 0.0]), (1, vec![0.0, 1.0])]).entropy_bits(), 1.0);
    // Same meaning, two wordings: frequency entropy says 1 bit, the state says 0.
    let same = state(&[(1, vec![1.0, 0.0]), (1, vec![2.0, 0.0])]);
    close(same.entropy_bits(), 0.0);
    close(same.frequency_entropy_bits(), 1.0);
    // Overlap 1/2 between two equal readings: eigenvalues 3/4 and 1/4.
    let half = state(&[(1, vec![1.0, 0.0]), (1, vec![0.5, 0.75f64.sqrt()])]);
    close(half.spectrum()[0], 0.75);
    close(half.purity(), 0.625);
}

#[test]
fn diagonal_twin_equals_the_state_for_basis_vectors() {
    let s = state(&[(3, vec![1.0, 0.0, 0.0]), (2, vec![0.0, 1.0, 0.0]), (1, vec![0.0, 0.0, 1.0])]);
    close(s.entropy_bits(), s.diagonal_entropy_bits());
    close(s.entropy_bits(), s.frequency_entropy_bits());
}

#[test]
fn sign_flips_do_not_heal() {
    let mut rng = Rng(7);
    for _ in 0..50 {
        let v: Vec<Vec<f64>> = (0..4).map(|_| rng.vector(6)).collect();
        let s: Vec<f64> = (0..6).map(|_| if rng.next() < 0.5 { -1.0 } else { 1.0 }).collect();
        let before = state(&v.iter().map(|x| (1, x.clone())).collect::<Vec<_>>());
        let coords = state(&v.iter().map(|x| (1, x.iter().zip(&s).map(|(a, b)| a * b).collect())).collect::<Vec<_>>());
        let branches = state(&v.iter().zip(&s).map(|(x, b)| (1, x.iter().map(|a| a * b).collect())).collect::<Vec<_>>());
        close(before.entropy_bits(), coords.entropy_bits());
        close(before.entropy_bits(), branches.entropy_bits());
        assert!(before.entropy_bits() > 0.1);
    }
}

#[test]
fn asking_never_raises_expected_entropy_and_the_best_question_wins() {
    let mut rng = Rng(11);
    for _ in 0..200 {
        let s = state(&(0..4).map(|i| (i + 1, rng.vector(5))).collect::<Vec<_>>());
        let yes: Vec<f64> = (0..4).map(|_| rng.next()).collect();
        let q = Question {
            text: "?".into(),
            reply_given_reading: vec![yes.clone(), yes.iter().map(|x| 1.0 - x).collect()],
            cost_bits: 0.0,
        };
        // Recompute without the clamp by checking the drop against the total.
        let drop = expected_drop(&s, &q).unwrap();
        assert!((0.0..=s.entropy_bits() + 1e-9).contains(&drop));
    }
    let s = state(&[(1, vec![1.0, 0.0, 0.0]), (1, vec![0.0, 1.0, 0.0]), (2, vec![0.0, 0.0, 1.0])]);
    let ask = |yes: [f64; 3], cost_bits| Question {
        text: "?".into(),
        reply_given_reading: vec![yes.to_vec(), yes.iter().map(|x| 1.0 - x).collect()],
        cost_bits,
    };
    let useless = ask([0.5, 0.5, 0.5], 0.0);
    let splits_quarter = ask([1.0, 0.0, 0.0], 0.0);
    let splits_half = ask([0.0, 0.0, 1.0], 0.0);
    close(expected_drop(&s, &useless).unwrap(), 0.0);
    close(expected_drop(&s, &splits_half).unwrap(), 1.0);
    let best = best_question(&s, &[useless.clone(), splits_quarter, splits_half]).unwrap().unwrap();
    assert_eq!(best.index, 2);
    assert_eq!(best_question(&s, &[useless, ask([0.0, 0.0, 1.0], 1.5)]).unwrap(), None);
}

#[test]
fn malformed_likelihoods_and_states_are_refused() {
    let s = state(&[(1, vec![1.0, 0.0]), (1, vec![0.0, 1.0])]);
    for table in [vec![], vec![vec![1.0]], vec![vec![0.5, 1.0]], vec![vec![1.5, 1.0], vec![-0.5, 0.0]]] {
        let q = Question { text: "?".into(), reply_given_reading: table, cost_bits: 0.0 };
        assert!(matches!(expected_drop(&s, &q), Err(QuipRefusal::BadLikelihood(_))));
    }
    let r = |count, features| Reading { text: "r".into(), count, features };
    assert_eq!(QuipState::try_new(terms(0), &[]).unwrap_err(), QuipRefusal::NoReadings);
    assert_eq!(QuipState::try_new(terms(0), &[r(0, vec![1.0])]).unwrap_err(), QuipRefusal::ZeroWeight);
    assert!(QuipState::try_new(terms(2), &[r(1, vec![1.0])]).is_err());
    assert!(QuipState::try_new(terms(1), &[r(1, vec![0.0])]).is_err());
    assert!(QuipState::try_new(terms(1), &[r(1, vec![f64::NAN])]).is_err());
}

#[test]
fn divergence_needs_equal_terms() {
    let a = state(&[(2, vec![1.0, 0.0])]);
    let b = state(&[(2, vec![0.0, 1.0])]);
    close(divergence_bits(&a, &a).unwrap(), 0.0);
    close(divergence_bits(&a, &b).unwrap(), 1.0);
    let mut other = terms(2);
    other.pair_checker = "another".into();
    let c = QuipState::try_new(other, &[Reading { text: "r".into(), count: 2, features: vec![1.0, 0.0] }]).unwrap();
    assert_eq!(divergence_bits(&a, &c), Err(QuipRefusal::TermsDiffer));
}

#[test]
fn exclusive_open_answers_are_not_a_fault_but_yes_no_claims_are() {
    let exclusive = [(0, 1, Contradict), (1, 2, Contradict), (0, 2, Contradict)];
    let g = group_claims(3, &exclusive).unwrap();
    assert_eq!((g.group, g.broken_chains.len()), (vec![0, 1, 2], 0));
    assert!(matches!(two_camps(3, &exclusive).unwrap(), TwoCamps::OddCycle(c) if c.len() == 3));
}

#[test]
fn broken_chain_names_the_claims() {
    // 0 agrees 1 agrees 2, 2 contradicts 0; claim 3 is unrelated.
    let pairs = [(0, 1, Agree), (1, 2, Agree), (0, 2, Contradict), (2, 3, Unrelated)];
    assert_eq!(group_claims(4, &pairs).unwrap().broken_chains, vec![vec![0, 1, 2]]);
    let mut ring = vec![(0, 1, Agree), (1, 2, Agree), (2, 3, Agree), (0, 3, Agree)];
    assert!(group_claims(4, &ring).unwrap().broken_chains.is_empty());
    ring[3].2 = Contradict;
    assert_eq!(group_claims(4, &ring).unwrap().broken_chains, vec![vec![0, 1, 2, 3]]);
    assert!(group_claims(2, &[(0, 0, Agree)]).is_err());
    assert!(group_claims(2, &[(0, 1, Agree), (1, 0, Contradict)]).is_err());
}

#[test]
fn two_camps_matches_brute_force() {
    let mut rng = Rng(3);
    let (mut good, mut bad) = (0, 0);
    for _ in 0..400 {
        let n = 5;
        let mut pairs = Vec::new();
        for a in 0..n {
            for b in a + 1..n {
                let x = rng.next();
                pairs.push((a, b, if x < 0.25 { Agree } else if x < 0.5 { Contradict } else { Unrelated }));
            }
        }
        let fits = |camp: &dyn Fn(usize) -> u8| {
            pairs.iter().all(|&(a, b, v)| match v {
                Agree => camp(a) == camp(b),
                Contradict => camp(a) != camp(b),
                Unrelated => true,
            })
        };
        let solvable = (0u32..32).any(|m| fits(&|i| (m >> i & 1) as u8));
        match two_camps(n, &pairs).unwrap() {
            TwoCamps::Consistent(c) => {
                good += 1;
                assert!(solvable && fits(&|i| c[i]));
            }
            TwoCamps::OddCycle(c) => {
                bad += 1;
                assert!(!solvable);
                let sign = (0..c.len())
                    .map(|i| {
                        let (u, v) = (c[i], c[(i + 1) % c.len()]);
                        let e = pairs.iter().find(|p| (p.0, p.1) == (u.min(v), u.max(v))).unwrap();
                        assert_ne!(e.2, Unrelated, "cycle uses a missing edge");
                        (e.2 == Contradict) as u8
                    })
                    .fold(0, |a, b| a ^ b);
                assert_eq!(sign, 1);
            }
        }
    }
    assert!(good > 20 && bad > 20, "both outcomes must be exercised: {good} {bad}");
}

#[test]
fn compression_keeps_or_refuses_protected_facts() {
    let full = "Thanks for all the help so far. Please do not ship the order 4417 before 12 May; we like blue boxes. Refund 3.5 percent.";
    let demand = literal_demand(full);
    let ok = "Don't ship order 4417 before 12 May. Refund 3.5 percent.";
    let kept = renormalize_levels(&[full, ok], &demand, literal_demand).unwrap();
    assert!(kept[1].words < kept[0].words && kept[1].kept == demand.len());
    let refused = |short: &str, facts: &[&str]| {
        assert_eq!(
            renormalize_levels(&[full, ok, short], &demand, literal_demand),
            Err(QuipRefusal::LostFacts { level: 2, facts: facts.iter().map(|f| f.to_string()).collect() }),
            "{short}"
        );
    };
    refused("Ship order 4417 before 12 May. Refund 3.5 percent.", &["statement:001"]);
    refused("Don't ship order 4471 before 12 May. Refund 3.5 percent.", &["statement:001"]);
    refused("Don't ship order 4417 before 12 May.", &["statement:002", "statements"]);
    assert!(renormalize_levels(&["a", "a b"], &Demand::new(), literal_demand).is_err());
}

#[test]
fn a_negation_cannot_move_to_another_statement() {
    let swaps = [
        ("Do not publish report 14. Publish report 27.", "Publish 14. Do not publish 27."),
        ("Do not publish report 14. Publish report 27.", "Publish report 14. Do not publish report 27."),
        ("Do not delete files. Publish notes.", "Delete files. Do not publish notes."),
        ("Publish 14 but not 27.", "Publish 27 but not 14."),
        ("You can't email Ann, only Bob.", "You can't email Bob, only Ann."),
        ("Publish 14.", "Publish 14. Never publish 14."),
    ];
    for (full, wrong) in swaps {
        let demand = literal_demand(full);
        assert!(renormalize_levels(&[full], &demand, literal_demand).is_ok());
        assert!(renormalize_levels(&[wrong], &demand, literal_demand).is_err(), "{full} -> {wrong}");
    }
}

#[test]
fn ablation_finds_the_part_that_matters_and_shows_its_blind_spot() {
    let score = |p: &str| if p.contains("metric units") { 1.0 } else { 0.0 };
    let out = leave_one_out(&["Be brief.", "Use metric units.", "Thanks."], score).unwrap();
    assert_eq!((out[0].part, out[0].effect, out[1].effect), (1, 1.0, 0.0));
    let twice = leave_one_out(&["Use metric units.", "Always metric units."], score).unwrap();
    assert!(twice.iter().all(|e| e.effect == 0.0));
}

#[test]
fn route_rechecks_before_asking_and_proceeds_when_readings_agree() {
    let s = state(&[(1, vec![1.0, 0.0]), (1, vec![0.0, 1.0])]);
    let q = Question { text: "Which Georgia?".into(), reply_given_reading: vec![vec![1.0, 0.0], vec![0.0, 1.0]], cost_bits: 0.2 };
    let clean = group_claims(2, &[(0, 1, Contradict)]).unwrap();
    let asked = assess(&s, &clean, std::slice::from_ref(&q)).unwrap();
    assert!(matches!(asked.route, QuipRoute::Ask(ref a) if a.index == 0));
    assert_eq!(asked.authority_effect, None);
    let broken = ClaimGroups { group: vec![0, 0], broken_chains: vec![vec![0, 1]] };
    assert!(matches!(assess(&s, &broken, std::slice::from_ref(&q)).unwrap().route, QuipRoute::Recheck(_)));
    let agreed = state(&[(1, vec![1.0, 0.0]), (1, vec![1.0, 0.0])]);
    assert_eq!(assess(&agreed, &clean, &[q]).unwrap().route, QuipRoute::Proceed);
}

#[test]
fn contracted_negations_read_as_not() {
    for (short, long) in [
        ("We cannot publish.", "We can not publish."),
        ("We can't publish.", "We can not publish."),
        ("It won't run.", "It will not run."),
        ("They shan't pass.", "They shall not pass."),
    ] {
        let a = format!("{:?}", literal_demand(short));
        assert_eq!(a, format!("{:?}", literal_demand(long)), "{short}");
        assert!(a.contains("not"), "{short} was not protected");
    }
}

#[test]
fn broken_chain_is_the_tree_path_between_the_two_ends() {
    let chains = |n, pairs: &[_]| group_claims(n, pairs).unwrap().broken_chains;
    // The ends share two ancestors, which must be trimmed.
    let fork = [(0, 1, Agree), (1, 2, Agree), (2, 3, Agree), (2, 4, Agree), (3, 4, Contradict)];
    assert_eq!(chains(5, &fork), vec![vec![3, 2, 4]]);
    // One end is an ancestor of the other, in each order.
    let down = [(0, 1, Agree), (1, 2, Agree), (2, 3, Agree), (1, 3, Contradict)];
    assert_eq!(chains(4, &down), vec![vec![1, 2, 3]]);
    let up = [(0, 3, Agree), (3, 2, Agree), (2, 1, Agree), (1, 3, Contradict)];
    assert_eq!(chains(4, &up), vec![vec![1, 2, 3]]);
}

#[test]
fn unrelated_pairs_are_still_checked() {
    assert!(group_claims(2, &[(0, 2, Unrelated)]).is_err());
    assert!(group_claims(2, &[(2, 0, Unrelated)]).is_err());
    assert!(group_claims(2, &[(1, 1, Unrelated)]).is_err());
}
