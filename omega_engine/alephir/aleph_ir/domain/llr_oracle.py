"""Reference-only last-occurrence oracle.

Does not import Lean, call lake, or use dedupL or fiberIdx.
Candidate-certificate rows are not mutations of a checker implementation.
"""

from __future__ import annotations


def conflicting(rows):
    seen = {}
    for source, value in rows:
        if source in seen and seen[source] != value:
            return True
        seen.setdefault(source, value)
    return False


def canonical(values):
    last = {}
    for index, value in enumerate(values):
        last[value] = index
    ordered = sorted(last, key=last.get)
    index_of = {value: index for index, value in enumerate(ordered)}
    return [index_of[value] for value in values], ordered


def canonical_scan(values):
    """Second reference: keep the last copy while scanning left to right."""
    signatures = [[value] for value in values]
    kept = []
    for position, signature in enumerate(signatures):
        if signature in signatures[position + 1 :]:
            continue
        kept.append(signature[0])
    index_of = {value: index for index, value in enumerate(kept)}
    return [index_of[value] for value in values], kept


def decode(word, dictionary):
    out = []
    for label in word:
        if label >= len(dictionary):
            return None
        out.append(dictionary[label])
    return out


def property_results(word, dictionary, values):
    return {
        "length": len(word) == len(values),
        "decode": decode(word, dictionary) == values,
        "distinct": len(set(dictionary)) == len(dictionary),
        "bounds": all(label < len(dictionary) for label in word),
        "slots": set(word) == set(range(len(dictionary))),
    }


def sweep_lines():
    """Reference sweep as report lines and a pass flag (no I/O; the
    entrypoint `domain_reference_checks llr` prints them)."""
    lines = []
    alphabet = (0, 1, 2)
    rows_lists = [[]]
    layer = [[]]
    for _length in range(4):
        nxt = []
        for prefix in layer:
            for source in alphabet:
                for value in alphabet:
                    nxt.append(prefix + [(source, value)])
        rows_lists.extend(nxt)
        layer = nxt

    by_length = {
        n: {"inputs": 0, "consistent": 0, "conflicting": 0} for n in range(5)
    }
    props = ("length", "decode", "distinct", "bounds", "slots", "references_agree")
    passed = {name: 0 for name in props}
    failed = {name: 0 for name in props}
    skipped_inapplicable = {
        "reconstruction_on_conflicting_rows": 0,
        "checker_implementation_mutations": 7,
    }
    failures = []

    for rows in rows_lists:
        values = [value for _source, value in rows]
        bucket = by_length[len(rows)]
        bucket["inputs"] += 1
        if conflicting(rows):
            bucket["conflicting"] += 1
            skipped_inapplicable["reconstruction_on_conflicting_rows"] += 1
            continue
        bucket["consistent"] += 1
        word, dictionary = canonical(values)
        scan_word, scan_dictionary = canonical_scan(values)
        results = property_results(word, dictionary, values)
        results["references_agree"] = (word, dictionary) == (scan_word, scan_dictionary)
        for name, ok in results.items():
            if ok:
                passed[name] += 1
            else:
                failed[name] += 1
                failures.append((rows, name))

    expected = {
        (7, 9, 7): ([1, 0, 1], [9, 7]),
        (7, 9): ([0, 1], [7, 9]),
        (9, 7): ([0, 1], [9, 7]),
        (7, 7): ([0, 0], [7]),
        (8, 10, 8): ([1, 0, 1], [10, 8]),
        (0, 0, 0): ([0, 0, 0], [0]),
        (): ([], []),
    }
    example_failures = []
    for values, want in expected.items():
        if canonical(list(values)) != want:
            example_failures.append((values, canonical(list(values)), want))

    mutations = [
        ([0, 1, 0], [7, 9]),
        ([1, 0, 1], [7, 9]),
        ([1, 0, 1], [9, 7, 42]),
        ([2, 0, 2], [9, 42, 7]),
        ([2, 0, 2], [9, 7]),
        ([1, 0], [9, 7]),
        ([1, 0, 1, 0], [9, 7]),
    ]
    canon = canonical([7, 9, 7])
    distinct = [item for item in mutations if item != canon]
    same_as_canon = [item for item in mutations if item == canon]

    domain_expect = {
        0: (1, 1, 0),
        1: (9, 9, 0),
        2: (81, 63, 18),
        3: (729, 333, 396),
        4: (6561, 1359, 5202),
    }
    domain_failures = []
    for length, expect in domain_expect.items():
        got = (
            by_length[length]["inputs"],
            by_length[length]["consistent"],
            by_length[length]["conflicting"],
        )
        if got != expect:
            domain_failures.append((length, got, expect))

    lines.append("mode reference-only")
    lines.append("lean_invoked false")
    lines.append("checker_implementation_mutated false")
    lines.append(f"inputs {len(rows_lists)}")
    lines.append(f"consistent {sum(item['consistent'] for item in by_length.values())}")
    lines.append(f"conflicting {sum(item['conflicting'] for item in by_length.values())}")
    for length in range(5):
        item = by_length[length]
        lines.append(
            f"length {length} inputs {item['inputs']} "
            f"consistent {item['consistent']} conflicting {item['conflicting']}"
        )
    for name in props:
        lines.append(f"property {name} passed {passed[name]} failed {failed[name]}")
    lines.append(
        "skipped reconstruction_on_conflicting_rows "
        f"{skipped_inapplicable['reconstruction_on_conflicting_rows']}"
    )
    lines.append(
        "skipped checker_implementation_mutations "
        f"{skipped_inapplicable['checker_implementation_mutations']}"
    )
    lines.append(f"example_cases {len(expected)}")
    lines.append(f"example_failures {len(example_failures)}")
    lines.append(f"candidate_certificate_mutations {len(mutations)}")
    lines.append(f"candidate_mutations_distinct_from_reference {len(distinct)}")
    lines.append(f"candidate_mutations_equal_to_reference {len(same_as_canon)}")
    lines.append(f"domain_count_failures {len(domain_failures)}")
    lines.append(f"property_failure_rows {len(failures)}")
    ok = not (example_failures or domain_failures or failures)
    lines.append("RESULT pass" if ok else "RESULT fail")
    return lines, ok
