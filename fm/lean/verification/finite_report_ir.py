"""Replay an aleph.finite-report.v1 JSON packet exported by FiniteReportReplay.lean.

Run from fm/lean after building the Aleph library:

    lake env lean --run verification/FiniteReportReplay.lean | python3 verification/finite_report_ir.py

Rows are ordered [source identifier, reported value] pairs of naturals.
Certificates have one natural label per row. Each label counts the distinct
values whose last occurrence precedes the last occurrence of that row's value.
"""

import json
import sys


def is_nat(value):
    return type(value) is int and value >= 0


def normalize(rows):
    if not isinstance(rows, list):
        raise ValueError("expected a list of rows")
    reports = {}
    last_position = {}
    for position, row in enumerate(rows):
        if not isinstance(row, list) or len(row) != 2 or not all(map(is_nat, row)):
            raise ValueError("expected [natural source, natural value]")
        source, value = row
        if source in reports and reports[source] != value:
            return None
        reports[source] = value
        last_position[value] = position
    ranks = {value: rank for rank, value in
             enumerate(sorted(last_position, key=last_position.__getitem__))}
    return [ranks[value] for _, value in rows]


def replay(packet):
    if not isinstance(packet, dict) or packet.get("format") != "aleph.finite-report.v1":
        raise ValueError("unsupported finite report format")
    examples = packet.get("examples")
    if not isinstance(examples, list):
        raise ValueError("expected a list of examples")
    for example in examples:
        if not isinstance(example, dict) or type(example.get("accepted")) is not bool:
            raise ValueError("expected a Boolean verdict")
        certificate = example.get("certificate")
        if not isinstance(certificate, list) or not all(map(is_nat, certificate)):
            raise ValueError("expected a list of natural labels")
        rows = example.get("rows")
        expected = normalize(rows)
        accepted = expected is not None and certificate == expected
        if accepted != example["accepted"]:
            raise ValueError(f"disagreement on {example.get('name')!r}")
        if accepted:
            reembedded = [[row[0], label] for row, label in zip(rows, certificate)]
            if normalize(reembedded) != certificate:
                raise ValueError(f"failed round trip on {example.get('name')!r}")
    return len(examples)


if __name__ == "__main__":
    try:
        count = replay(json.load(sys.stdin))
    except ValueError as exc:
        sys.exit(f"finite report replay failed: {exc}")
    print(f"Verified {count} finite report examples.")
