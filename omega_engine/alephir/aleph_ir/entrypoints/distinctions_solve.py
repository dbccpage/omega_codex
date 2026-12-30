"""Distinctions quotient solver CLI: INPUT.json RECEIPT.json --budget N (entrypoint).

AuthorityEffect: None.

Moved out of `aleph_ir/distinctions/quotient.py` in ALEPHIR_REFACTOR_006 so the
distinctions package stays free of file and stream I/O. Arguments, output
and exit codes are unchanged.
"""
from __future__ import annotations

import json
import sys

from ..distinctions.quotient import InvalidInput, parse_json_text, solve


def main(argv):
    if len(argv) != 5 or argv[3] != "--budget":
        sys.stderr.write(
            "usage: quotient.py INPUT.json RECEIPT.json --budget N\n"
            "  --budget is required and explicit (positive integer work units)\n")
        return 1
    try:
        budget_limit = int(argv[4], 10)
    except ValueError:
        sys.stderr.write("budget must be a positive integer\n")
        return 1
    try:
        with open(argv[1], "r", encoding="utf-8") as fh:
            obj = parse_json_text(fh.read())
        receipt = solve(obj, budget_limit)
    except InvalidInput as exc:
        sys.stderr.write(json.dumps(
            {"status": "INVALID_INPUT", "reason": str(exc)},
            sort_keys=True) + "\n")
        return 2
    except OSError as exc:
        sys.stderr.write("io error: " + str(exc) + "\n")
        return 1
    with open(argv[2], "w", encoding="utf-8") as fh:
        fh.write(json.dumps(receipt, sort_keys=True, indent=2,
                            ensure_ascii=False) + "\n")
    sys.stdout.write(json.dumps(
        {"status": receipt["status"], "input_digest": receipt["input_digest"],
         "work_used": receipt["work_used"], "budget": receipt["budget"]},
        sort_keys=True) + "\n")
    return 0 if receipt["status"] == "SUCCESS" else 3


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    sys.exit(run_capped(lambda: main(sys.argv)))
