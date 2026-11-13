#!/usr/bin/env python3
"""Finite computation: step tables on small carriers, the three clauses of DER-500, the
countermodels, the composition relation and the count of occurrences.

Independent of Lean: nothing here reads lean4/WitnessedDifference/SuccessionNaturals.lean or
its receipt. The definitions are restated on finite data and enumerated.

What is computed (integers and tuples only).
A table is a carrier 0..k-1, an origin and a step. The step may be undefined at some elements:
a table with an undefined step is a finite window of a structure whose step runs on. A table
with the step defined everywhere is called total.
    (I) the step is injective where it is defined;
    (O) the origin is not a step value;
    (M) every subset that holds the origin and is closed under the step is the whole carrier
        (all 2^k subsets are tried; compared with the set reached from the origin).
    iter n     = n steps from the origin, defined while the steps are defined;
    Plus a b c = for some n, iter n = b and n steps from a give c;
    Coherent   = step counts that reach the same element from the origin act the same way
                 on every element (undefined counted as a value).
 1. Recovery on windows. For every table with k = 1..4 (2712 tables, 1114 of them total): the
    iterate map is defined on a first segment of the step counts, injective there and onto
    the carrier, exactly when (I), (O) and (M) hold. Counted: such tables per k (k! expected,
    each a relabelled window 0..k-1 of the naturals); total tables with all three (0
    expected: the clauses force an undefined step on a finite carrier). (I) with (O) gives an
    injective iterate map; (M) holds exactly when the iterate map is onto.
 2. Uniqueness of the iterate map. Total tables, k = 1..3: among all maps from 0..3 to the
    carrier, exactly one sends 0 to the origin and commutes with the step.
 3. Correspondence. For every two tables of one size with (I), (O), (M): the relation
    "reached by the same step count" is total and single-valued both ways, relates the
    origins and respects the step where it is defined.
 4. Composition relation, with the clause each law uses. On every table: right identity; left
    identity as a value; the step law where both steps are defined; (M) gives Coherent;
    (I) with (O) gives Coherent; Coherent gives single-valuedness and associativity between
    given sums; (I) with Coherent gives right cancellation; (I) with (M) gives left
    cancellation; (M) gives commutativity; (O) gives that only the origin has an inverse;
    under (I) and (O) the relation on iterates is addition of step counts. On total tables
    also: associativity in existence form; Plus is total exactly when (M) holds; Plus is
    single-valued exactly when Coherent holds. Total tables, k = 1..3: every operation f with
    f(a, origin) = a and f(a, step b) = step f(a, b) agrees with Plus.
 5. Countermodels. boolRho (two elements, both step to the second): (O), (M), not (I);
    iter 1 = iter 2; cancellation fails. cycle n for n = 0..5: (I), (M), not (O); iter (n+1)
    = iter 0; in cycle (n+1) a non-origin element has an inverse. twoChain window (two chains
    of four elements, origin in the first): (I), (O), not (M); the second chain is not
    reached; Plus has no value at an unreached second argument; one order of a sum exists
    and the other does not. loopSwap (a fixed origin and two elements that swap): (I), not
    (O), not (M); Plus has two values; not Coherent.
 6. Window of the naturals, 0..5: Plus a b c exactly when a + b = c.
 7. Occurrences. Histories are tuples over two kinds of occurrence, length at most 4.
    Extending by one occurrence is injective and never gives the empty history; the length
    goes up by one whatever the occurrence; forgetting the kinds gives the iterate of the
    length in the histories of one kind; the length of an append is the sum. Uniqueness of
    the count: among all 5^7 maps from the histories of length at most 2 to 0..4, exactly one
    is additive over every append inside the window and sends each single occurrence to 1,
    and it is the length. Counted: how many survive without the second condition.
 8. One minimum. Task: a total table with (O) and (M) and without (I). Comparison class:
    total tables on carriers of 1..4 elements. Cost measure: number of elements. Reported per
    size; the least size with such a table is checked to be 2.

Negative cases, each must be refused: "a total table on 1..4 elements has (I), (O), (M)";
"boolRho has (I)"; "a cycle has (O)"; "the twoChain window has (M)"; "Plus is single-valued
on loopSwap"; "Plus is total on every total table"; "right cancellation holds on every total
table with (O) and (M)"; "only the origin has an inverse on every total table with (I) and
(M)"; "a map other than the length is additive and sends single occurrences to 1".

Source: new code for DER-500 (2026-11-12). Nothing is copied from a legacy repository.

Not covered here: any carrier that is not finite (so the host Nat as a structure with a
step that never ends is seen only through its windows); FinitePath and the duration of
TFQ-0550; the universe-polymorphic statements. A pass shows only the counts printed, at
these bounds.
"""
import argparse
import itertools
import json
import sys
from math import factorial

SIZES = [1, 2, 3, 4]
LAW_SIZES = [1, 2, 3]
UNIQUE_WINDOW = 4
NAT_WINDOW = 6
CHAIN_WINDOW = 4
CYCLES = [0, 1, 2, 3, 4, 5]
ALPHABET = ("a", "b")
HISTORY_LENGTH = 4
COUNT_LENGTH = 2
COUNT_VALUES = range(5)


def lcm_upto(k):
    out = 1
    for d in range(2, k + 1):
        a, b = out, d
        while b:
            a, b = b, a % b
        out = out * d // a
    return out


class Table:
    """A carrier 0..k-1, an origin and a step; step[a] is None where undefined."""

    def __init__(self, k, origin, step):
        self.k = k
        self.origin = origin
        self.step = tuple(step)
        self.total = None not in self.step
        # Every power of the step as a partial map equals one with exponent below this bound:
        # tails have length at most k and every cycle length divides lcm(1..k).
        self.bound = k + lcm_upto(k)
        powers = [tuple(range(k))]
        for _ in range(self.bound - 1):
            last = powers[-1]
            powers.append(tuple(None if x is None else self.step[x] for x in last))
        self.powers = powers

    def iterate(self, n):
        if n >= self.bound:
            period = self.bound - self.k
            n = self.k + (n - self.k) % period
        return self.powers[n][self.origin]


def is_injective(t):
    values = [x for x in t.step if x is not None]
    return len(values) == len(set(values))


def is_fresh(t):
    return t.origin not in t.step


def is_minimal(t):
    """All 2^k subsets: holds the origin, closed under the step, then the whole carrier."""
    for mask in range(1 << t.k):
        if not (mask >> t.origin) & 1:
            continue
        closed = all(t.step[a] is None or (mask >> t.step[a]) & 1
                     for a in range(t.k) if (mask >> a) & 1)
        if closed and mask != (1 << t.k) - 1:
            return False
    return True


def reached(t):
    seen = {t.origin}
    x = t.step[t.origin]
    while x is not None and x not in seen:
        seen.add(x)
        x = t.step[x]
    return seen


def orbit(t):
    """The iterates in order until the step is undefined; second value says whether it ran
    into an element already met (then the iterate map is defined for every step count)."""
    out = [t.origin]
    while True:
        nxt = t.step[out[-1]]
        if nxt is None:
            return out, False
        if nxt in out:
            return out, True
        out.append(nxt)


def iter_injective(t):
    return not orbit(t)[1]


def iter_onto(t):
    return len(set(orbit(t)[0])) == t.k


def iter_bijective(t):
    return iter_injective(t) and iter_onto(t)


def is_coherent(t):
    for m in range(t.bound):
        for n in range(m + 1, t.bound):
            if (t.iterate(m) is not None and t.iterate(m) == t.iterate(n)
                    and t.powers[m] != t.powers[n]):
                return False
    return True


def plus_triples(t):
    out = set()
    for n in range(t.bound):
        b = t.iterate(n)
        if b is None:
            continue
        for a in range(t.k):
            c = t.powers[n][a]
            if c is not None:
                out.add((a, b, c))
    return out


def all_tables(k, total_only=False):
    values = list(range(k)) if total_only else list(range(k)) + [None]
    for origin in range(k):
        for step in itertools.product(values, repeat=k):
            yield Table(k, origin, step)


def bool_rho():
    return Table(2, 0, (1, 1))


def cycle(n):
    return Table(n + 1, 0, tuple((i + 1) % (n + 1) for i in range(n + 1)))


def two_chain_window(w):
    step = [i + 1 if i + 1 < w else None for i in range(w)]
    step += [w + i + 1 if i + 1 < w else None for i in range(w)]
    return Table(2 * w, 0, step)


def loop_swap():
    return Table(3, 0, (0, 2, 1))


def nat_window(w):
    return Table(w, 0, tuple(i + 1 if i + 1 < w else None for i in range(w)))


def laws(t, i, o, m, coherent, plus):
    """The laws of statement 4 on one table; returns the names that fail."""
    bad = []
    k, org = t.k, t.origin
    by_ab = {}
    for a, b, c in plus:
        by_ab.setdefault((a, b), set()).add(c)
    functional = all(len(v) == 1 for v in by_ab.values())
    if any((a, org, a) not in plus for a in range(k)):
        bad.append("right_identity")
    if any(a == org and c != b for a, b, c in plus):
        bad.append("left_identity_value")
    if any(t.step[b] is not None and t.step[c] is not None
           and (a, t.step[b], t.step[c]) not in plus for a, b, c in plus):
        bad.append("step_law")
    if m and not coherent:
        bad.append("minimal_gives_coherent")
    if i and o and not coherent:
        bad.append("injective_fresh_gives_coherent")
    if coherent and not functional:
        bad.append("coherent_gives_single_valued")
    if coherent:
        for a, b, ab in plus:
            for (b2, c), bcs in by_ab.items():
                if b2 != b:
                    continue
                for abc in by_ab.get((ab, c), ()):
                    if any((a, bc, abc) not in plus for bc in bcs):
                        bad.append("associativity_between_given_sums")
    firsts, seconds = {}, {}
    for a, b, c in plus:
        firsts.setdefault((b, c), set()).add(a)
        seconds.setdefault((a, c), set()).add(b)
    cancel_right = all(len(v) == 1 for v in firsts.values())
    cancel_left = all(len(v) == 1 for v in seconds.values())
    conical = all(a == org and b == org for a, b, c in plus if c == org)
    commutative = all((b, a, c) in plus for a, b, c in plus)
    if i and coherent and not cancel_right:
        bad.append("right_cancellation")
    if i and m and not cancel_left:
        bad.append("left_cancellation")
    if m and not commutative:
        bad.append("commutativity")
    if o and not conical:
        bad.append("only_origin_has_inverse")
    if i and o:
        seq, loops = orbit(t)
        if loops:
            bad.append("iterates_end_under_injective_fresh")
        else:
            d = len(seq)
            for x in range(d):
                for y in range(d):
                    for z in range(d):
                        if ((seq[x], seq[y], seq[z]) in plus) != (x + y == z):
                            bad.append("addition_of_step_counts")
    is_total_law = all((a, b) in by_ab for a in range(k) for b in range(k))
    if t.total:
        for a, b, ab in plus:
            for (b2, c), bcs in by_ab.items():
                if b2 == b and not any((a, bc, abc) in plus
                                       for bc in bcs for abc in by_ab.get((ab, c), ())):
                    bad.append("associativity_existence")
        if is_total_law != m:
            bad.append("total_exactly_when_minimal")
        if functional != coherent:
            bad.append("single_valued_exactly_when_coherent")
    return sorted(set(bad)), {
        "functional": functional, "cancel_right": cancel_right, "conical": conical,
        "commutative": commutative, "total_law": is_total_law}


def forced_law_failures(t):
    """Every f with f(a, origin) = a and f(a, step b) = step f(a, b) agrees with Plus."""
    k, org = t.k, t.origin
    plus = plus_triples(t)
    free = [(a, b) for a in range(k) for b in range(k) if b != org]
    failures = admitted = 0
    for values in itertools.product(range(k), repeat=len(free)):
        f = {(a, org): a for a in range(k)}
        f.update(zip(free, values))
        if any(f[(a, t.step[b])] != t.step[f[(a, b)]] for a in range(k) for b in range(k)):
            continue
        admitted += 1
        if any(f[(a, b)] != c for a, b, c in plus):
            failures += 1
    return admitted, failures


def histories(alphabet, max_length):
    for n in range(max_length + 1):
        yield from itertools.product(alphabet, repeat=n)


def count_maps(require_single=True):
    """Maps from histories of length at most COUNT_LENGTH to COUNT_VALUES that are additive
    over every append inside the window (and send single occurrences to 1)."""
    hs = list(histories(ALPHABET, COUNT_LENGTH))
    splits = [(h, h[:cut], h[cut:]) for h in hs for cut in range(len(h) + 1)]
    out = []
    for values in itertools.product(COUNT_VALUES, repeat=len(hs)):
        f = dict(zip(hs, values))
        if any(f[h] != f[a] + f[b] for h, a, b in splits):
            continue
        if require_single and any(f[(x,)] != 1 for x in ALPHABET):
            continue
        out.append(f)
    return out


def run(injective=is_injective, fresh=is_fresh, minimal=is_minimal):
    report = {"work_units": 0}
    failures = {}

    def fail(name):
        failures[name] = failures.get(name, 0) + 1

    # 1 and 4, every table.
    tables = total_tables = 0
    models = {str(k): 0 for k in SIZES}
    total_models = 0
    not_total_law = cancel_fails_om = conical_fails_im = 0
    least = {str(k): 0 for k in SIZES}
    model_tables = {k: [] for k in SIZES}
    for k in SIZES:
        for t in all_tables(k):
            tables += 1
            total_tables += t.total
            report["work_units"] += 1
            i, o, m = injective(t), fresh(t), minimal(t)
            if m != (reached(t) == set(range(k))):
                fail("minimal_differs_from_reached_set")
            if iter_bijective(t) != (i and o and m):
                fail("bijective_exactly_under_three_clauses")
            if i and o and not iter_injective(t):
                fail("injective_fresh_gives_injective_iterates")
            if m != iter_onto(t):
                fail("minimal_exactly_when_iterates_onto")
            if i and o and m:
                models[str(k)] += 1
                total_models += t.total
                model_tables[k].append(t)
                if sorted(orbit(t)[0]) != list(range(k)) or t.step[orbit(t)[0][-1]] is not None:
                    fail("model_is_a_window")
            coherent = is_coherent(t)
            plus = plus_triples(t)
            bad, facts = laws(t, i, o, m, coherent, plus)
            for name in bad:
                fail(name)
            if t.total:
                not_total_law += not facts["total_law"]
                cancel_fails_om += o and m and not facts["cancel_right"]
                conical_fails_im += i and m and not facts["conical"]
                least[str(k)] += o and m and not i
    for k in SIZES:
        if models[str(k)] != factorial(k):
            fail("model_count_is_k_factorial")
    report.update({
        "tables": tables, "total_tables": total_tables,
        "tables_with_three_clauses_by_size": models,
        "total_tables_with_three_clauses": total_models,
        "total_tables_where_plus_is_not_total": not_total_law,
        "total_tables_fresh_minimal_where_right_cancellation_fails": cancel_fails_om,
        "total_tables_injective_minimal_where_a_non_origin_has_an_inverse": conical_fails_im,
        "total_tables_fresh_minimal_not_injective_by_size": least,
    })
    sizes_with = [int(k) for k, v in least.items() if v]
    report["least_size_fresh_minimal_not_injective"] = min(sizes_with) if sizes_with else None
    if report["least_size_fresh_minimal_not_injective"] != 2:
        fail("least_size_is_two")

    # 2 and the forced law, total tables of the smaller sizes.
    unique_cases = forced_admitted = 0
    for k in LAW_SIZES:
        for t in all_tables(k, total_only=True):
            report["work_units"] += 1
            unique_cases += 1
            commuting = [f for f in itertools.product(range(k), repeat=UNIQUE_WINDOW)
                         if f[0] == t.origin
                         and all(f[n + 1] == t.step[f[n]] for n in range(UNIQUE_WINDOW - 1))]
            if commuting != [tuple(t.iterate(n) for n in range(UNIQUE_WINDOW))]:
                fail("iterate_map_unique")
            admitted, wrong = forced_law_failures(t)
            forced_admitted += admitted
            if wrong:
                fail("law_forced_by_step")
    report["iterate_uniqueness_cases"] = unique_cases
    report["operations_with_the_two_laws"] = forced_admitted

    # 3, pairs of models of one size.
    pairs = 0
    for k in SIZES:
        for s in model_tables[k]:
            so = orbit(s)[0]
            for t in model_tables[k]:
                pairs += 1
                to = orbit(t)[0]
                corr = {(so[n], to[n]) for n in range(min(len(so), len(to)))}
                ok = (len(corr) == k
                      and len({a for a, _ in corr}) == k and len({b for _, b in corr}) == k
                      and (s.origin, t.origin) in corr
                      and all((s.step[a], t.step[b]) in corr for a, b in corr
                              if s.step[a] is not None and t.step[b] is not None)
                      and all((s.step[a] is None) == (t.step[b] is None) for a, b in corr))
                if not ok:
                    fail("correspondence")
    report["model_pairs"] = pairs

    # 5, the countermodels.
    fixtures = {}
    rho = bool_rho()
    rho_plus = plus_triples(rho)
    fixtures["boolRho"] = {
        "injective": injective(rho), "fresh": fresh(rho), "minimal": minimal(rho),
        "iter_1_equals_iter_2": rho.iterate(1) == rho.iterate(2),
        "bijective": iter_bijective(rho),
        "cancellation_fails": (0, 1, 1) in rho_plus and (1, 1, 1) in rho_plus,
    }
    if fixtures["boolRho"] != {"injective": False, "fresh": True, "minimal": True,
                               "iter_1_equals_iter_2": True, "bijective": False,
                               "cancellation_fails": True}:
        fail("boolRho")
    cycle_ok = 0
    for n in CYCLES:
        c = cycle(n)
        good = (injective(c) and minimal(c) and not fresh(c) and not iter_bijective(c)
                and all(c.iterate(j) == j for j in range(n + 1))
                and c.iterate(n + 1) == c.iterate(0))
        c1 = cycle(n + 1)
        good = good and (1, c1.iterate(n + 1), c1.origin) in plus_triples(c1) and 1 != c1.origin
        cycle_ok += good
        if not good:
            fail("cycle")
    fixtures["cycles_as_stated"] = cycle_ok
    w = CHAIN_WINDOW
    tc = two_chain_window(w)
    tc_plus = plus_triples(tc)
    fixtures["twoChain_window"] = {
        "injective": injective(tc), "fresh": fresh(tc), "minimal": minimal(tc),
        "second_chain_reached": any(x >= w for x in reached(tc)),
        "bijective": iter_bijective(tc),
        "plus_has_a_value_at_unreached_second_argument":
            any(b == w for _, b, _ in tc_plus),
        "one_order_exists": (w, 1, w + 1) in tc_plus,
        "other_order_exists": (1, w, w + 1) in tc_plus,
    }
    if fixtures["twoChain_window"] != {
            "injective": True, "fresh": True, "minimal": False, "second_chain_reached": False,
            "bijective": False, "plus_has_a_value_at_unreached_second_argument": False,
            "one_order_exists": True, "other_order_exists": False}:
        fail("twoChain_window")
    ls = loop_swap()
    ls_plus = plus_triples(ls)
    fixtures["loopSwap"] = {
        "injective": injective(ls), "fresh": fresh(ls), "minimal": minimal(ls),
        "two_values": (2, 0, 2) in ls_plus and (2, 0, 1) in ls_plus,
        "coherent": is_coherent(ls),
    }
    if fixtures["loopSwap"] != {"injective": True, "fresh": False, "minimal": False,
                                "two_values": True, "coherent": False}:
        fail("loopSwap")
    report["fixtures"] = fixtures

    # 6, a window of the naturals.
    nat = nat_window(NAT_WINDOW)
    nat_plus = plus_triples(nat)
    expected = {(a, b, a + b) for a in range(NAT_WINDOW) for b in range(NAT_WINDOW)
                if a + b < NAT_WINDOW}
    report["nat_window_plus_triples"] = len(nat_plus)
    if nat_plus != expected or not (injective(nat) and fresh(nat) and minimal(nat)):
        fail("nat_window")

    # 7, occurrences.
    hs = list(histories(ALPHABET, HISTORY_LENGTH))
    report["histories"] = len(hs)
    for x in ALPHABET:
        extended = [(x,) + h for h in hs]
        if len(set(extended)) != len(hs) or () in extended:
            fail("history_step_injective_fresh")
        if any(len((x,) + h) != len(h) + 1 for h in hs):
            fail("length_step")
    units = list(histories(("u",), HISTORY_LENGTH))
    index = {h: n for n, h in enumerate(units)}
    unit = Table(len(units), index[()], [index.get(("u",) + h) for h in units])
    if not (injective(unit) and fresh(unit) and minimal(unit)):
        fail("unit_histories")
    for h in hs:
        if index[tuple("u" for _ in h)] != unit.iterate(len(h)):
            fail("forget_is_iterate_of_length")
    for a in hs:
        for b in hs:
            if len(a) + len(b) <= HISTORY_LENGTH and len(a + b) != len(a) + len(b):
                fail("count_append")
    with_single = count_maps(True)
    without_single = count_maps(False)
    report["count_maps_additive_and_single_to_one"] = len(with_single)
    report["count_maps_additive_only"] = len(without_single)
    if len(with_single) != 1 or any(v != len(h) for h, v in with_single[0].items()):
        fail("count_unique")

    report["negative_cases"] = {
        "a_total_table_has_the_three_clauses":
            "REFUSED" if total_models == 0 else "NOT REFUSED",
        "boolRho_is_injective": "REFUSED" if not injective(rho) else "NOT REFUSED",
        "a_cycle_has_a_fresh_origin":
            "REFUSED" if not any(fresh(cycle(n)) for n in CYCLES) else "NOT REFUSED",
        "the_twoChain_window_is_minimal": "REFUSED" if not minimal(tc) else "NOT REFUSED",
        "plus_is_single_valued_on_loopSwap":
            "REFUSED" if fixtures["loopSwap"]["two_values"] else "NOT REFUSED",
        "plus_is_total_on_every_total_table":
            "REFUSED" if not_total_law > 0 else "NOT REFUSED",
        "right_cancellation_on_every_total_fresh_minimal_table":
            "REFUSED" if cancel_fails_om > 0 else "NOT REFUSED",
        "only_the_origin_has_an_inverse_on_every_total_injective_minimal_table":
            "REFUSED" if conical_fails_im > 0 else "NOT REFUSED",
        "a_map_other_than_length_is_additive_with_single_to_one":
            "REFUSED" if len(with_single) == 1 else "NOT REFUSED",
    }
    if len(without_single) <= 1:
        fail("single_to_one_is_used")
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
