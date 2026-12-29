//! Tests for the source-coding check (DER-501, DER-502; Lean lean4/Computation/SourceCoding.lean).
//! Ported from tests/test_check_source_coding.py, which tested scripts/check_source_coding.py at
//! c4247148381623c7006717dd558b4b81ae74f9e1, plus tests of the added empty-word boundary
//! (review item 77-A). A finite check, not a proof: FINITE_COMPUTATION at the stated bounds
//! (code levels 0..3, a sample at level 4, sequences of at most 3 codewords). Every mutation of
//! the Python tests is kept: a wrong predicate must turn the verdict.

use checks_g07::check_source_coding as m;
use checks_g07::pyjson::J;
use m::{Hooks, Word};
use num_bigint::BigUint;
use num_rational::Ratio;
use std::collections::BTreeSet;
use std::sync::OnceLock;

fn res() -> &'static J {
    static R: OnceLock<J> = OnceLock::new();
    R.get_or_init(m::run)
}

fn int_of(r: &J, name: &str) -> i64 {
    match r.get(name) {
        Some(J::Int(n)) => i64::try_from(n.clone()).unwrap(),
        other => panic!("{name}: {other:?}"),
    }
}

fn int(name: &str) -> i64 {
    int_of(res(), name)
}

fn verdict(r: &J) -> &J {
    r.get("verdict").expect("verdict")
}

fn has_failure(r: &J, name: &str) -> bool {
    r.get("failures").and_then(|f| f.get(name)).is_some()
}

fn by_level(r: &J, name: &str) -> Vec<(String, i64)> {
    let Some(J::Obj(o)) = r.get(name) else { panic!("{name}") };
    o.iter().map(|(k, v)| (k.clone(), if let J::Int(n) = v { i64::try_from(n.clone()).unwrap() } else { panic!() })).collect()
}

fn ints(v: &[u64]) -> J {
    J::Arr(v.iter().map(|x| J::from(*x)).collect())
}

fn fixture(name: &str) -> J {
    res().get("fixtures").and_then(|f| f.get(name)).cloned().expect(name)
}

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn w(bits: &[u8]) -> Word {
    bits.to_vec()
}

/// Independent rule: the prefix-free sets of words of length at most `depth`, built by
/// splitting on the first bit.
fn antichains(depth: usize) -> Vec<Vec<Word>> {
    if depth == 0 {
        return vec![vec![], vec![Word::new()]];
    }
    let below = antichains(depth - 1);
    let mut out = vec![vec![Word::new()]];
    for left in &below {
        for right in &below {
            let mut code: Vec<Word> = left.iter().map(|x| [vec![0u8], x.clone()].concat()).collect();
            code.extend(right.iter().map(|x| [vec![1u8], x.clone()].concat()));
            out.push(code);
        }
    }
    out
}

/// Element `i` of `antichains(depth)`, given `antichains(depth - 1)`, without building the
/// whole list (the same order: the empty word alone first, then left-major pairs).
fn antichain_at(below: &[Vec<Word>], i: usize) -> Vec<Word> {
    if i == 0 {
        return vec![Word::new()];
    }
    let (left, right) = (&below[(i - 1) / below.len()], &below[(i - 1) % below.len()]);
    let mut code: Vec<Word> = left.iter().map(|x| [vec![0u8], x.clone()].concat()).collect();
    code.extend(right.iter().map(|x| [vec![1u8], x.clone()].concat()));
    code
}

#[test]
fn test_verdict() {
    assert_eq!(verdict(res()), &J::from("PASS"));
    assert_eq!(res().get("failures"), Some(&J::Obj(vec![])));
}

#[test]
fn test_counts() {
    assert_eq!(
        by_level(res(), "prefix_free_codes_by_level"),
        vec![("0".into(), 2), ("1".into(), 5), ("2".into(), 26), ("3".into(), 677)]
    );
    assert_eq!(int("prefix_free_codes_with_kraft_above_bound"), 0);
    let feasible_total: i64 = by_level(res(), "feasible_length_multisets_by_level").iter().map(|p| p.1).sum();
    assert_eq!(int("canonical_code_cases"), 3 * feasible_total);
    assert_eq!(int("shannon_sources"), (1..=5u32).map(|k| 5i64.pow(k)).sum::<i64>());
    assert_eq!(int("shannon_table_cases"), 64 * 65 / 2);
    assert_eq!(int("sources_compared_with_least_cost"), (1..=4u32).map(|k| 4i64.pow(k)).sum::<i64>());
    assert_eq!(
        int("floor_cases_feasible") + int("floor_fails_on_infeasible_lengths") + int("floor_holds_on_infeasible_lengths"),
        (1..=4u32).map(|k| 16i64.pow(k)).sum::<i64>()
    );
    assert_eq!(int("floor_failures_feasible"), 0);
    assert!(int("floor_fails_on_infeasible_lengths") > 0);
}

/// The numbers the Python script printed at c4247148 (run before the port).
#[test]
fn test_counts_match_the_python_output() {
    assert_eq!(int("work_units"), 133833);
    assert_eq!(int("floor_cases_feasible"), 9632);
    assert_eq!(int("floor_equalities"), 30);
    assert_eq!(int("floor_fails_on_infeasible_lengths"), 49117);
    assert_eq!(int("floor_holds_on_infeasible_lengths"), 11155);
    assert_eq!(int("floor_cases_on_codes"), 22317);
    assert_eq!(int("shannon_sources"), 3905);
    assert_eq!(int("sources_compared_with_least_cost"), 340);
    assert_eq!(int("sources_where_shannon_cost_exceeds_least_cost"), 310);
    assert_eq!(int("canonical_code_cases"), 762);
    assert_eq!(int("codes_decoded"), 702);
    assert_eq!(int("words_refused_when_listed_twice"), 15);
    assert_eq!(
        by_level(res(), "feasible_length_multisets_by_level"),
        vec![("0".into(), 2), ("1".into(), 4), ("2".into(), 10), ("3".into(), 36), ("4".into(), 202)]
    );
    assert_eq!(
        by_level(res(), "prefix_free_codes_with_kraft_equal_to_bound"),
        vec![("0".into(), 1), ("1".into(), 2), ("2".into(), 5), ("3".into(), 26)]
    );
}

#[test]
fn test_negative_cases_refused() {
    let Some(J::Obj(neg)) = res().get("negative_cases") else { panic!("no negative cases") };
    assert_eq!(neg.len(), 8);
    assert!(neg.iter().all(|(_, v)| *v == J::from("REFUSED")), "{neg:?}");
}

#[test]
fn test_fixture_numbers() {
    assert_eq!(fixture("dyadic_sides"), ints(&[4u64.pow(4), (1 << 6) * 4]));
    assert_eq!(fixture("three_one_sides"), ints(&[256, 864]));
    assert_eq!(fixture("three_one_upper"), J::from(4096));
    assert_eq!(fixture("three_one_cost"), J::from(5));
    assert_eq!(fixture("three_one_code_0_1_cost"), J::from(4));
    assert_eq!(fixture("lengths_1_1_2_sides"), ints(&[256, 128]));
    assert_eq!(fixture("uniform_eight_sides"), ints(&[8u64.pow(8), 1 << 24]));
    assert_eq!(8u64.pow(8), 1 << 24);
    assert_eq!(fixture("zero_count_search"), J::from(4));
}

#[test]
fn test_prefix_free_sets_against_first_bit_split() {
    for level in [0, 1, 2, 3] {
        let built: BTreeSet<BTreeSet<Word>> = antichains(level).into_iter().map(|c| c.into_iter().collect()).collect();
        let found: BTreeSet<BTreeSet<Word>> =
            m::prefix_free_codes(level, m::is_prefix_free).into_iter().map(|c| c.into_iter().collect()).collect();
        assert_eq!(built, found, "{level}");
    }
}

/// One level beyond the script's enumeration, on a sample of the 458330 codes (every 97th,
/// as in the Python test; the elements are computed by index instead of listing all).
#[test]
fn test_kraft_at_level_four_by_first_bit_split() {
    let below = antichains(3);
    let count = below.len() * below.len() + 1;
    assert_eq!(count, 677 * 677 + 1);
    for i in (0..count).step_by(97) {
        let code = antichain_at(&below, i);
        assert!(m::is_prefix_free(&code), "{i}");
        let lengths: Vec<usize> = code.iter().map(Vec::len).collect();
        assert!(m::kraft(4, &lengths) <= 16, "{i}");
    }
    let sample = antichains(2);
    let full = antichains(3);
    for (i, code) in full.iter().enumerate() {
        assert_eq!(&antichain_at(&sample, i), code);
    }
}

#[test]
fn test_canonical_code_is_big_endian_blocks() {
    let built = m::canonical_code(3, &[("x", 3), ("y", 1), ("z", 3), ("w", 2)]);
    assert_eq!(built, vec![("y", w(&[0])), ("w", w(&[1, 0])), ("x", w(&[1, 1, 0])), ("z", w(&[1, 1, 1]))]);
    assert_eq!(m::canonical_code(0, &[("only", 0)]), vec![("only", Word::new())]);
}

#[test]
fn test_canonical_code_on_infeasible_lengths_is_not_prefix_free() {
    for ls in m::multisets(&[0, 1, 2, 3], 9) {
        if !ls.is_empty() && !m::kraft_feasible(3, &ls) {
            let labelled: Vec<(usize, usize)> = ls.iter().copied().enumerate().collect();
            let words: Vec<Word> = m::canonical_code(3, &labelled).into_iter().map(|(_, w)| w).collect();
            let lens: Vec<usize> = words.iter().map(Vec::len).collect();
            assert!(!(m::is_prefix_free(&words) && lens == ls), "{ls:?}");
        }
    }
}

/// Independent rule: prod (n / (n_i 2^l_i))^n_i <= 1 as an exact fraction.
#[test]
fn test_floor_in_fraction_form() {
    let counts_set = [1u64, 2, 3];
    let lengths_set = [0usize, 1, 2, 3];
    for a in counts_set {
        for b in counts_set {
            for c in counts_set {
                let counts = [a, b, c];
                let n: u64 = counts.iter().sum();
                for x in lengths_set {
                    for y in lengths_set {
                        for z in lengths_set {
                            let lengths = [x, y, z];
                            let mut ratio = Ratio::<i128>::from_integer(1);
                            for (cnt, l) in counts.iter().zip(&lengths) {
                                let base = Ratio::new(n as i128, (*cnt as i128) << l);
                                for _ in 0..*cnt {
                                    ratio = ratio * base;
                                }
                            }
                            let one = Ratio::from_integer(1);
                            let (left, right) = m::floor_sides(&counts, &lengths);
                            assert_eq!(ratio <= one, left <= right, "{counts:?} {lengths:?}");
                            if m::kraft_feasible(3, &lengths) {
                                assert!(ratio <= one);
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn test_shannon_length_small_table() {
    assert_eq!((1..=8).map(|k| m::shannon_length(8, k)).collect::<Vec<_>>(), vec![3, 2, 2, 1, 1, 1, 1, 0]);
    assert_eq!(m::shannon_length(1, 1), 0);
    assert_eq!(m::shannon_length(5, 1), 3);
}

// Mutations: a wrong predicate must turn the verdict.

fn run_with(h: Hooks) -> J {
    m::run_with(&h)
}

fn allows_a_word_twice(code: &[Word]) -> bool {
    !(0..code.len()).any(|i| (0..code.len()).any(|j| i != j && code[i] != code[j] && m::is_prefix(&code[i], &code[j])))
}

#[test]
fn test_mutant_prefix_free_allows_a_word_twice() {
    let r = run_with(Hooks { prefix_free: allows_a_word_twice, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "word_listed_twice"));
    assert_eq!(r.get("negative_cases").and_then(|n| n.get("a_word_may_be_listed_twice")), Some(&J::from("NOT REFUSED")));
}

fn ignores_the_empty_word(code: &[Word]) -> bool {
    let kept: Vec<Word> = code.iter().filter(|w| !w.is_empty()).cloned().collect();
    m::is_prefix_free(&kept)
}

#[test]
fn test_mutant_prefix_free_ignores_the_empty_word() {
    let r = run_with(Hooks { prefix_free: ignores_the_empty_word, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "kraft"));
    assert!(has_failure(&r, "prefix_free_code_count"));
}

/// The word 0 is left out of the comparison, so 0 and 01 pass together.
fn never_compares_the_word_0(code: &[Word]) -> bool {
    let kept: Vec<Word> = code.iter().filter(|w| **w != vec![0u8]).cloned().collect();
    m::is_prefix_free(&kept)
}

#[test]
fn test_mutant_prefix_free_never_compares_the_word_0() {
    let r = run_with(Hooks { prefix_free: never_compares_the_word_0, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "kraft"));
    assert!(has_failure(&r, "decoding"));
    assert!(has_failure(&r, "floor"));
}

#[test]
fn test_mutant_kraft_strict() {
    let r = run_with(Hooks {
        feasible: |level, lengths| lengths.iter().all(|l| *l <= level) && m::kraft(level, lengths) < 1 << level,
        ..Hooks::default()
    });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "kraft_both_directions"));
    assert!(has_failure(&r, "feasible_differs_from_fraction_form"));
}

#[test]
fn test_mutant_kraft_one_too_many() {
    let r = run_with(Hooks {
        feasible: |level, lengths| lengths.iter().all(|l| *l <= level) && m::kraft(level, lengths) <= (1 << level) + 1,
        ..Hooks::default()
    });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "canonical_code"));
    assert!(has_failure(&r, "floor"));
}

fn rounded_down(total: u64, count: u64) -> u64 {
    let mut l = 0;
    while count << (l + 1) <= total {
        l += 1;
    }
    l
}

#[test]
fn test_mutant_shannon_length_rounded_down() {
    let r = run_with(Hooks { sh_len: rounded_down, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "shannon_lengths"));
    assert!(int_of(&r, "shannon_lengths_infeasible") > 0);
}

#[test]
fn test_mutant_shannon_length_one_more() {
    let r = run_with(Hooks { sh_len: |total, count| m::shannon_length(total, count) + 1, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(int_of(&r, "shannon_upper_bound_not_strict") > 0);
}

#[test]
fn test_wrong_fixture_numbers_are_noticed() {
    assert_ne!(m::floor_sides(&[2, 1, 1], &[1, 2, 2]).1, big((1 << 5) * 4));
    assert_ne!(m::cost(&[3, 1], &[1, 2]), 4);
    let (left, right) = m::floor_sides(&[2, 1, 1], &[1, 1, 2]);
    assert!(left > right);
    assert!(!m::kraft_feasible(2, &[1, 1, 2]));
}

// The empty word (review item 77-A).

/// PrefixFree admits [[]]; Kraft at L = 0 is 1 = 2^0; the single-shot bound with one symbol
/// (n = 1, l = 0) holds with equality 1 <= 2^0 * 1.
#[test]
fn test_empty_word_code_is_prefix_free_with_kraft_and_floor_equality() {
    let empty: Vec<Word> = vec![Word::new()];
    assert!(m::is_prefix_free(&empty));
    assert_eq!(m::kraft(0, &[0]), 1);
    assert!(m::kraft_feasible(0, &[0]));
    assert_eq!(m::floor_sides(&[1], &[0]), (big(1), big(1)));
    let b = res().get("empty_word_boundary").expect("boundary section");
    assert_eq!(b.get("empty_code_prefix_free"), Some(&J::from(true)));
    assert_eq!(b.get("empty_code_kraft_at_0"), Some(&J::from(1)));
    assert_eq!(b.get("single_symbol_sides"), Some(&ints(&[1, 1])));
    assert_eq!(b.get("single_symbol_equality"), Some(&J::from(true)));
    assert!(matches!(b.get("convention"), Some(J::Str(s)) if s.contains("[] not in C")));
}

/// Stream decoding over [[]] is ambiguous: one and two occurrences of the empty codeword both
/// concatenate to the empty bit string.
#[test]
fn test_empty_word_code_is_ambiguous_on_streams() {
    let empty: Vec<Word> = vec![Word::new()];
    let (a, b) = m::stream_collision(&empty, 3).expect("an ambiguity");
    assert_ne!(a, b);
    assert!(a.iter().chain(&b).all(Vec::is_empty));
    assert_eq!((a.len(), b.len()), (1, 2));
    let r = res().get("empty_word_boundary").unwrap();
    assert_eq!(r.get("one_and_two_empty_codewords_concatenate_alike"), Some(&J::from(true)));
    assert_eq!(r.get("enumerated_codes_with_the_empty_word"), Some(&J::from(4)));
    assert_eq!(r.get("enumerated_codes_with_the_empty_word_ambiguous"), Some(&J::from(4)));
    assert_eq!(
        res().get("negative_cases").and_then(|n| n.get("the_empty_word_code_decodes_streams_uniquely")),
        Some(&J::from("REFUSED"))
    );
}

/// No ambiguity for prefix-free codes without the empty word, levels 0..3, sequences of at
/// most 3 codewords (the bound of `prefix_decode_unique`'s finite shadow here).
#[test]
fn test_no_ambiguity_without_the_empty_word() {
    let mut checked = 0;
    for level in [0, 1, 2, 3] {
        for code in m::prefix_free_codes(level, m::is_prefix_free) {
            if code.is_empty() || code.contains(&Word::new()) {
                continue;
            }
            checked += 1;
            assert_eq!(m::stream_collision(&code, 3), None, "{code:?}");
        }
    }
    assert_eq!(checked, 702);
    assert_eq!(res().get("empty_word_boundary").and_then(|b| b.get("codes_without_the_empty_word_ambiguous")), Some(&J::from(0)));
}

/// A detector that never reports an ambiguity is caught by the boundary section, and the code
/// 0, 01, 10 (not prefix-free) shows the detector finds collisions where they exist.
#[test]
fn test_collision_detector_is_not_vacuous() {
    let bad: Vec<Word> = vec![w(&[0]), w(&[0, 1]), w(&[1, 0])];
    assert!(m::stream_collision(&bad, 3).is_some());
    // A prefix_free predicate that refuses [[]] alone hides the boundary; the section notices.
    let r = run_with(Hooks {
        prefix_free: |code| !code.iter().any(Vec::is_empty) && m::is_prefix_free(code),
        ..Hooks::default()
    });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "empty_word_boundary"));
}
