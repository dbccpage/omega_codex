"""`woland pfp-workflows`: list and run the PFP workflow catalogue offline.

AuthorityEffect: None.

    woland pfp-workflows list
    woland pfp-workflows check-all [--workdir DIR]
    woland pfp-workflows run WF4 [WF7 ...] [--workdir DIR]

All three commands are offline and make no model call. A live WF1-WF5 run uses
that workflow's own runner, e.g. `python -m omega_engine_pfp.workflows.wf0001 run`.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Sequence
from dataclasses import asdict
from pathlib import Path

from omega_engine_woland.use_cases import pfp_workflows


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="woland pfp-workflows")
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("list")
    check = sub.add_parser("check-all")
    check.add_argument("--workdir", type=Path)
    run = sub.add_parser("run")
    run.add_argument("wf_ids", nargs="+")
    run.add_argument("--workdir", type=Path)
    args = parser.parse_args(argv)

    if args.command == "list":
        for row in pfp_workflows.catalogue():
            deps = ",".join(row.depends_on) or "-"
            print(f"{row.wf_id:5} {row.kind:11} {row.name}  deps={deps}")
        return 0
    targets = None if args.command == "check-all" else [w.upper() for w in args.wf_ids]
    try:
        results = pfp_workflows.run_offline(targets, args.workdir)
    except KeyError as exc:
        print(json.dumps({"status": "REFUSED", "reason": str(exc.args[0]), "authority_effect": "None"}))
        return 2
    except OSError as exc:
        print(json.dumps({"status": "REFUSED", "reason": f"WORKDIR_UNAVAILABLE: {exc}",
                          "authority_effect": "None"}))
        return 2
    if args.command == "run":
        print(json.dumps([asdict(r) for r in results], indent=2))
    else:
        print(json.dumps(pfp_workflows.summary(results), indent=2))
    return 0 if all(r.ok for r in results) else 1
