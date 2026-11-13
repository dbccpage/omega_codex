#!/usr/bin/env python3
"""Finite computation: Kraft sums of prefix-free binary codes, the canonical code, and the
integer source coding bound of DER-501 and DER-502.

Independent of Lean: nothing here reads lean4/Computation/SourceCoding.lean or its receipt.
The definitions are restated on finite data and enumerated.

What is computed (integers, tuples and exact fractions; no floating point, no logarithm).
A word is a tuple of 0 and 1. A code is a list of words; it is prefix-free when no word is a
prefix of a word at another position (so a word may not occur twice).
    kraft(L, ls) = sum of 2^(L - l) over the lengths l in ls, each l at most L;
    feasible     = kraft(L, ls) <= 2^L;
    cost         = sum n_i * l_i for counts n_i and lengths l_i, in bits;
    floor        = n^n <= 2^cost * prod n_i^n_i, with n = sum n_i;
    shLen(N, m)  = the least l with N <= m * 2^l.
 1. Kraft. For L = 0..3, every set of words of length at most L (2, 8, 128, 32768 sets): the
    prefix-free ones are counted (2, 5, 26, 677 expected from a(L) = a(L-1)^2 + 1) and each
    has kraft <= 2^L. A prefix-free code that holds the empty word is that word alone. A word
    listed twice is refused.
 2. Converse. For L = 0..3 the multisets of lengths of the prefix-free codes of step 1 are
    exactly the multisets of at most 2^L + 1 lengths in 0..L that are feasible. For L = 0..4
    and every such feasible multiset, in three orders with labels attached, the canonical code
    (sort by length, hand out consecutive blocks of 2^(L - l) words of length L, write the
    block's start in l bits) is prefix-free and keeps each label with its length. Feasibility
    is compared with the exact fraction sum of 2^(-l) <= 1.
 3. Decoding. For every prefix-free code of step 1 without the empty word and every two
    sequences of at most 3 codewords: equal concatenations come from equal sequences. The
    code 0, 01, 10, which is not prefix-free, has two sequences with one concatenation.
 4. Floor. For every count vector of 1..4 letters with counts 1..4 and every length vector
    with entries 0..3: if feasible, the floor holds, with equality exactly when
    n_i * 2^l_i = n for every i; if not feasible, the floor is evaluated and the outcomes are
    counted. Also for every prefix-free code of step 1 with 1..4 words and counts 1..3.
 5. Shannon lengths. For 1 <= m <= N <= 64: shLen is the least such l, agrees with a search
    with fuel N and with the bit length of ceil(N / m) - 1, and m * 2^shLen < 2 N. For every
    count vector of 1..5 letters with counts 1..5: the lengths shLen(n, n_i) are feasible,
    their canonical code is prefix-free, the floor holds and
    2^cost * prod n_i^n_i < 2^n * n^n strictly.
 6. Fixtures, exact numbers: 0, 10, 11 is prefix-free with kraft 4 at L = 2; counts (2,1,1)
    with lengths (1,2,2) give 4^4 = 2^6 * 4, these are the Shannon lengths and the canonical
    code is 0, 10, 11; counts (3,1) give Shannon lengths (1,2), cost 5 and 256 <= 864 < 4096,
    and the code 0, 1 costs 4 with 256 <= 432; lengths (1,1,2) are not feasible, 0, 1, 10 is
    not prefix-free and for counts (2,1,1) the floor fails, 256 > 128; eight unit counts
    give lengths 3 and 8^8 = 2^24; a zero count has no length and the search returns its
    fuel, 4.

One minimum is reported (step 4 with step 5). Task: lossless prefix coding of a count
vector. Comparison class: the feasible length vectors with entries 0..3, for count vectors
of 1..4 letters with counts 1..4. Cost measure: total length sum n_i * l_i in bits; the
codebook and running cost are not counted. Reported: on how many of these count vectors the
Shannon lengths cost more than the least cost in the class. No least cost is claimed
outside the class.

Negative cases, each must be refused: "some prefix-free code has kraft above 2^L"; "some
length multiset that is not feasible is the lengths of a prefix-free code"; "the floor holds
for every length vector, feasible or not"; "Shannon lengths always have the least cost";
"the upper bound is not strict on some count vector"; "0, 01, 10 decodes uniquely"; "a word
may be listed twice in a prefix-free code".

Source: new code for DER-501 and DER-502 (2026-11-12). Nothing is copied from a legacy
repository.

Not covered here: codes that are uniquely decodable and not prefix-free (McMillan); the exact
minimum for general sources (Huffman); any limit, block coding or real-valued entropy;
alphabets of more than two marks. A pass shows only the counts printed, at these bounds.
"""
import argparse
import itertools
import json
import sys
from fractions import Fraction

CODE_LEVELS = [0, 1, 2, 3]
CANON_LEVELS = [0, 1, 2, 3, 4]
DECODE_SEQUENCE = 3
FLOOR_LETTERS = [1, 2, 3, 4]
FLOOR_COUNTS = [1, 2, 3, 4]
FLOOR_LENGTHS = [0, 1, 2, 3]
CODE_COUNTS = [1, 2, 3]
SHANNON_TABLE = 64
SHANNON_LETTERS = [1, 2, 3, 4, 5]
SHANNON_COUNTS = [1, 2, 3, 4, 5]


def words(max_length):
    out = []
    for n in range(max_length + 1):
        out.extend(itertools.product((0, 1), repeat=n))
    return out


def is_prefix(a, b):
    return len(a) <= len(b) and b[:len(a)] == a


def is_prefix_free(code):
    """No word is a prefix of a word at another position."""
    return not any(i != j and is_prefix(code[i], code[j])
                   for i in range(len(code)) for j in range(len(code)))


def kraft(level, lengths):
    return sum(2 ** (level - l) for l in lengths)


def kraft_feasible(level, lengths):
    return all(l <= level for l in lengths) and kraft(level, lengths) <= 2 ** level


def kraft_fraction_feasible(lengths):
    return sum(Fraction(1, 2 ** l) for l in lengths) <= 1


def canonical_code(level, labelled):
    """labelled: list of (label, length). Sort by length (stable), give each the next free
    block of 2^(level - length) words of length `level`, written as `length` bits."""
    out = []
    start = 0
    for label, l in sorted(labelled, key=lambda p: p[1]):
        value = start >> (level - l)
        out.append((label, tuple((value >> (l - 1 - bit)) & 1 for bit in range(l))))
        start += 2 ** (level - l)
    return out


def shannon_length(total, m):
    """The least l with total <= m * 2^l; m positive."""
    l = 0
    while total > m * 2 ** l:
        l += 1
    return l


def shannon_search_with_fuel(total, m):
    """The search as a recursion with fuel `total`; returns the fuel when nothing is met."""
    fuel, l = total, 0
    while fuel > 0:
        if total <= m * 2 ** l:
            return l
        fuel, l = fuel - 1, l + 1
    return l


def cost(counts, lengths):
    return sum(n * l for n, l in zip(counts, lengths))


def self_product(counts):
    out = 1
    for n in counts:
        out *= n ** n
    return out


def floor_sides(counts, lengths):
    n = sum(counts)
    return n ** n, 2 ** cost(counts, lengths) * self_product(counts)


def prefix_free_codes(level, prefix_free):
    """Every set of words of length at most `level`, kept when the predicate accepts it."""
    ws = words(level)
    out = []
    for mask in range(1 << len(ws)):
        code = [w for bit, w in enumerate(ws) if (mask >> bit) & 1]
        if prefix_free(code):
            out.append(code)
    return out


def multisets(values, max_size):
    for size in range(max_size + 1):
        yield from itertools.combinations_with_replacement(values, size)


def run(prefix_free=is_prefix_free, feasible=kraft_feasible, sh_len=shannon_length):
    report = {"work_units": 0}
    failures = {}

    def fail(name):
        failures[name] = failures.get(name, 0) + 1

    # 1. Kraft on every prefix-free code.
    codes = {}
    code_counts = {}
    kraft_equal = {}
    above = 0
    expected = 1
    for level in CODE_LEVELS:
        expected = expected * expected + 1
        found = prefix_free_codes(level, prefix_free)
        report["work_units"] += 1 << len(words(level))
        codes[level] = found
        code_counts[str(level)] = len(found)
        if len(found) != expected:
            fail("prefix_free_code_count")
        kraft_equal[str(level)] = 0
        for code in found:
            k = kraft(level, [len(w) for w in code])
            above += k > 2 ** level
            kraft_equal[str(level)] += k == 2 ** level
            if () in code and code != [()]:
                fail("empty_word_stands_alone")
    if above:
        fail("kraft")
    duplicates_refused = sum(not prefix_free([w, w]) for w in words(CODE_LEVELS[-1]))
    if duplicates_refused != len(words(CODE_LEVELS[-1])):
        fail("word_listed_twice")
    report.update({
        "prefix_free_codes_by_level": code_counts,
        "prefix_free_codes_with_kraft_above_bound": above,
        "prefix_free_codes_with_kraft_equal_to_bound": kraft_equal,
        "words_refused_when_listed_twice": duplicates_refused,
    })

    # 2. Converse.
    infeasible_with_code = feasible_without_code = 0
    feasible_by_level = {}
    canon_cases = canon_failures = fraction_disagreements = 0
    for level in CANON_LEVELS:
        feasible_sets = set()
        for ls in multisets(range(level + 1), 2 ** level + 1):
            report["work_units"] += 1
            ok = feasible(level, ls)
            if ok != kraft_fraction_feasible(ls):
                fraction_disagreements += 1
            if not ok:
                continue
            feasible_sets.add(ls)
            for order in (ls, ls[::-1], ls[1:] + ls[:1]):
                labelled = list(enumerate(order))
                canon_cases += 1
                built = canonical_code(level, labelled)
                if (not is_prefix_free([w for _, w in built])
                        or sorted((x, len(w)) for x, w in built) != sorted(labelled)):
                    canon_failures += 1
        feasible_by_level[str(level)] = len(feasible_sets)
        if level in codes:
            achieved = {tuple(sorted(len(w) for w in code)) for code in codes[level]}
            infeasible_with_code += len(achieved - feasible_sets)
            feasible_without_code += len(feasible_sets - achieved)
    if infeasible_with_code or feasible_without_code:
        fail("kraft_both_directions")
    if canon_failures:
        fail("canonical_code")
    if fraction_disagreements:
        fail("feasible_differs_from_fraction_form")
    report.update({
        "feasible_length_multisets_by_level": feasible_by_level,
        "infeasible_multisets_that_are_code_lengths": infeasible_with_code,
        "feasible_multisets_that_are_no_code_lengths": feasible_without_code,
        "canonical_code_cases": canon_cases,
        "canonical_code_failures": canon_failures,
    })

    # 3. Decoding.
    decode_codes = decode_collisions = 0
    for level in CODE_LEVELS:
        for code in codes[level]:
            if () in code or not code:
                continue
            decode_codes += 1
            seen = {}
            for size in range(DECODE_SEQUENCE + 1):
                for seq in itertools.product(code, repeat=size):
                    flat = tuple(bit for w in seq for bit in w)
                    if seen.setdefault(flat, seq) != seq:
                        decode_collisions += 1
    if decode_collisions:
        fail("decoding")
    bad_code = [(0,), (0, 1), (1, 0)]
    bad_collision = ((0,), (1, 0)), ((0, 1), (0,))
    bad_collides = (all(w in bad_code for seq in bad_collision for w in seq)
                    and len({tuple(b for w in seq for b in w) for seq in bad_collision}) == 1)
    report.update({"codes_decoded": decode_codes, "decoding_collisions": decode_collisions,
                   "non_prefix_free_code_has_a_collision": bad_collides})

    # 4. Floor.
    level = FLOOR_LENGTHS[-1]
    floor_cases = floor_failures = equalities = equality_rule_failures = 0
    infeasible_floor_fails = infeasible_floor_holds = 0
    least_cost = {}
    for k in FLOOR_LETTERS:
        for counts in itertools.product(FLOOR_COUNTS, repeat=k):
            n = sum(counts)
            for lengths in itertools.product(FLOOR_LENGTHS, repeat=k):
                report["work_units"] += 1
                left, right = floor_sides(counts, lengths)
                if feasible(level, lengths):
                    floor_cases += 1
                    floor_failures += left > right
                    equalities += left == right
                    matched = all(m * 2 ** l == n for m, l in zip(counts, lengths))
                    equality_rule_failures += (left == right) != matched
                    c = cost(counts, lengths)
                    if counts not in least_cost or c < least_cost[counts]:
                        least_cost[counts] = c
                elif left > right:
                    infeasible_floor_fails += 1
                else:
                    infeasible_floor_holds += 1
    code_floor_cases = code_floor_failures = 0
    for lvl in CODE_LEVELS:
        for code in codes[lvl]:
            if not 1 <= len(code) <= 4:
                continue
            lengths = [len(w) for w in code]
            for counts in itertools.product(CODE_COUNTS, repeat=len(code)):
                code_floor_cases += 1
                left, right = floor_sides(counts, lengths)
                code_floor_failures += left > right
    if floor_failures or code_floor_failures:
        fail("floor")
    if equality_rule_failures:
        fail("floor_equality_rule")
    report.update({
        "floor_cases_feasible": floor_cases, "floor_failures_feasible": floor_failures,
        "floor_equalities": equalities,
        "floor_fails_on_infeasible_lengths": infeasible_floor_fails,
        "floor_holds_on_infeasible_lengths": infeasible_floor_holds,
        "floor_cases_on_codes": code_floor_cases,
        "floor_failures_on_codes": code_floor_failures,
    })

    # 5. Shannon lengths.
    table_cases = table_failures = 0
    for total in range(1, SHANNON_TABLE + 1):
        for m in range(1, total + 1):
            table_cases += 1
            l = sh_len(total, m)
            good = (total <= m * 2 ** l and all(m * 2 ** j < total for j in range(l))
                    and l == shannon_search_with_fuel(total, m)
                    and l == ((total + m - 1) // m - 1).bit_length()
                    and m * 2 ** l < 2 * total)
            table_failures += not good
    if table_failures:
        fail("shannon_length_table")
    sources = shannon_infeasible = shannon_floor_fail = shannon_upper_fail = 0
    shannon_code_fail = 0
    for k in SHANNON_LETTERS:
        for counts in itertools.product(SHANNON_COUNTS, repeat=k):
            sources += 1
            report["work_units"] += 1
            n = sum(counts)
            lengths = [sh_len(n, m) for m in counts]
            top = max(lengths)
            if not feasible(top, lengths):
                shannon_infeasible += 1
                continue
            built = canonical_code(top, list(zip(counts, lengths)))
            if (not is_prefix_free([w for _, w in built])
                    or sorted((m, len(w)) for m, w in built) != sorted(zip(counts, lengths))):
                shannon_code_fail += 1
            left, right = floor_sides(counts, lengths)
            shannon_floor_fail += left > right
            shannon_upper_fail += not right < 2 ** n * left
    if shannon_infeasible or shannon_floor_fail or shannon_upper_fail or shannon_code_fail:
        fail("shannon_lengths")
    above_least = below_least = 0
    for counts, least in least_cost.items():
        n = sum(counts)
        c = cost(counts, [sh_len(n, m) for m in counts])
        above_least += c > least
        below_least += c < least
    if below_least:
        fail("shannon_cost_below_class_minimum")
    report.update({
        "shannon_table_cases": table_cases, "shannon_table_failures": table_failures,
        "shannon_sources": sources, "shannon_lengths_infeasible": shannon_infeasible,
        "shannon_floor_failures": shannon_floor_fail,
        "shannon_upper_bound_not_strict": shannon_upper_fail,
        "shannon_canonical_code_failures": shannon_code_fail,
        "sources_compared_with_least_cost": len(least_cost),
        "sources_where_shannon_cost_exceeds_least_cost": above_least,
    })

    # 6. Fixtures.
    dyadic = [sh_len(4, m) for m in (2, 1, 1)]
    three_one = [sh_len(4, m) for m in (3, 1)]
    eight = [sh_len(8, 1) for _ in range(8)]
    fixtures = {
        "code_0_10_11_prefix_free": prefix_free([(0,), (1, 0), (1, 1)]),
        "code_0_10_11_kraft_at_2": kraft(2, [1, 2, 2]),
        "dyadic_sides": list(floor_sides((2, 1, 1), (1, 2, 2))),
        "dyadic_cost": cost((2, 1, 1), (1, 2, 2)),
        "dyadic_self_product": self_product((2, 1, 1)),
        "dyadic_shannon_lengths": dyadic,
        "dyadic_canonical_code": [[m, list(w)] for m, w in
                                  canonical_code(max(dyadic), list(zip((2, 1, 1), dyadic)))],
        "three_one_shannon_lengths": three_one,
        "three_one_cost": cost((3, 1), three_one),
        "three_one_sides": list(floor_sides((3, 1), three_one)),
        "three_one_upper": 2 ** 4 * 4 ** 4,
        "three_one_code_0_1_cost": cost((3, 1), (1, 1)),
        "three_one_code_0_1_sides": list(floor_sides((3, 1), (1, 1))),
        "lengths_1_1_2_kraft_at_2": kraft(2, [1, 1, 2]),
        "lengths_1_1_2_feasible": feasible(2, [1, 1, 2]),
        "code_0_1_10_prefix_free": prefix_free([(0,), (1,), (1, 0)]),
        "lengths_1_1_2_sides": list(floor_sides((2, 1, 1), (1, 1, 2))),
        "uniform_eight_lengths": eight,
        "uniform_eight_sides": list(floor_sides((1,) * 8, eight)),
        "zero_count_search": shannon_search_with_fuel(4, 0),
        "zero_count_met": 4 <= 0 * 2 ** shannon_search_with_fuel(4, 0),
    }
    expected_fixtures = {
        "code_0_10_11_prefix_free": True,
        "code_0_10_11_kraft_at_2": 4,
        "dyadic_sides": [256, 256],
        "dyadic_cost": 6,
        "dyadic_self_product": 4,
        "dyadic_shannon_lengths": [1, 2, 2],
        "dyadic_canonical_code": [[2, [0]], [1, [1, 0]], [1, [1, 1]]],
        "three_one_shannon_lengths": [1, 2],
        "three_one_cost": 5,
        "three_one_sides": [256, 864],
        "three_one_upper": 4096,
        "three_one_code_0_1_cost": 4,
        "three_one_code_0_1_sides": [256, 432],
        "lengths_1_1_2_kraft_at_2": 5,
        "lengths_1_1_2_feasible": False,
        "code_0_1_10_prefix_free": False,
        "lengths_1_1_2_sides": [256, 128],
        "uniform_eight_lengths": [3] * 8,
        "uniform_eight_sides": [2 ** 24, 2 ** 24],
        "zero_count_search": 4,
        "zero_count_met": False,
    }
    for name, value in expected_fixtures.items():
        if fixtures[name] != value:
            fail("fixture_" + name)
    report["fixtures"] = fixtures

    report["negative_cases"] = {
        "a_prefix_free_code_has_kraft_above_bound":
            "REFUSED" if above == 0 else "NOT REFUSED",
        "an_infeasible_multiset_is_the_lengths_of_a_prefix_free_code":
            "REFUSED" if infeasible_with_code == 0 else "NOT REFUSED",
        "the_floor_holds_for_every_length_vector":
            "REFUSED" if infeasible_floor_fails > 0 else "NOT REFUSED",
        "shannon_lengths_always_have_the_least_cost":
            "REFUSED" if above_least > 0 else "NOT REFUSED",
        "the_upper_bound_is_not_strict_somewhere":
            "REFUSED" if shannon_upper_fail == 0 else "NOT REFUSED",
        "code_0_01_10_decodes_uniquely": "REFUSED" if bad_collides else "NOT REFUSED",
        "a_word_may_be_listed_twice":
            "REFUSED" if duplicates_refused == len(words(CODE_LEVELS[-1])) else "NOT REFUSED",
    }
    report["failures"] = dict(sorted(failures.items()))
    ok = not failures and "NOT REFUSED" not in report["negative_cases"].values()
    report["verdict"] = "PASS" if ok else "FAIL"
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", help="write the JSON report to this path")
    args = parser.parse_args()
    report = run()
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.report:
        with open(args.report, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text + "\n")
    print(text)
    return 0 if report["verdict"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
