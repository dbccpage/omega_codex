"""Independent distinctions receipt checker CLI: INPUT.json RECEIPT.json (entrypoint).

Imports only the checker, never the solver (the checker's independence is
its purpose).

AuthorityEffect: None.

Moved out of `aleph_ir/distinctions/quotient_checker.py` in ALEPHIR_REFACTOR_006 so the
distinctions package stays free of file and stream I/O. Arguments, output
and exit codes are unchanged.
"""
from __future__ import annotations

import json
import sys

from ..distinctions.quotient_checker import Reject, check_receipt, load_json


def main(argv):
    if len(argv) != 3:
        sys.stderr.write("usage: checker.py INPUT.json RECEIPT.json\n")
        return 1
    try:
        with open(argv[1], "r", encoding="utf-8") as fh:
            system_obj = load_json(fh.read(), "input")
        with open(argv[2], "r", encoding="utf-8") as fh:
            receipt = load_json(fh.read(), "receipt")
    except Reject as exc:
        sys.stdout.write(json.dumps(
            {"status": "REJECTED", "reason": str(exc)}, sort_keys=True) + "\n")
        return 2
    except OSError as exc:
        sys.stderr.write("io error: " + str(exc) + "\n")
        return 1
    try:
        verdict = check_receipt(system_obj, receipt)
    except Reject as exc:
        sys.stdout.write(json.dumps(
            {"status": "REJECTED", "reason": str(exc)}, sort_keys=True) + "\n")
        return 2
    sys.stdout.write(json.dumps(verdict, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    sys.exit(run_capped(lambda: main(sys.argv)))
