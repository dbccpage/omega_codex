"""Freeze/run/replay the bounded matched finite-cochain experiment."""

import argparse
import json
from pathlib import Path


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    freeze = sub.add_parser("freeze")
    freeze.add_argument("root", type=Path); freeze.add_argument("--mirror", required=True, type=Path)
    freeze.add_argument("--binary", required=True, type=Path)
    freeze.add_argument("--supersedes",type=Path); freeze.add_argument("--supersedes-mirror",type=Path)
    freeze.add_argument("--study", default="v8", choices=("v8", "v9"))
    run = sub.add_parser("run")
    run.add_argument("root", type=Path); run.add_argument("--mirror", required=True, type=Path)
    run.add_argument("--env-file", required=True, type=Path)
    run.add_argument("--pilot", action="store_true"); run.add_argument("--pilot-index", type=int, default=0)
    run.add_argument("--workers", type=int, default=3)
    audit = sub.add_parser("audit")
    audit.add_argument("root", type=Path); audit.add_argument("--mirror", required=True, type=Path)
    audit.add_argument("--phase", default="main", choices=("main","pilot-0","pilot-1"))
    export = sub.add_parser("export")
    export.add_argument("root", type=Path); export.add_argument("destination", type=Path)
    args = parser.parse_args(argv)
    from omega_engine_pfp.infrastructure import finite_cochain_study_run as owner
    if args.command == "freeze":
        if args.study != "v8" and args.supersedes is not None:
            parser.error("--supersedes applies only to the v8 pilot amendment")
        result = owner.freeze(args.root, args.mirror, args.binary,supersedes=args.supersedes,
                              supersedes_mirror=args.supersedes_mirror, version=args.study)
        print(json.dumps(dict(status="FROZEN", study=result.get("study_version", "v8"), tasks=result["main_tasks"],
            underdetermined=result["underdetermined"], provider=result["provider"], model=result["model"],
            new_allowance_microusd=result["budget"]["new_max_allowances_microusd"])))
    elif args.command == "run":
        print(json.dumps(owner.run(args.root, args.mirror, args.env_file,
            pilot=args.pilot, pilot_index=args.pilot_index, workers=args.workers)))
    else:
        from omega_engine_pfp.infrastructure import finite_cochain_study_evidence as evidence
        result = evidence.audit(args.root,args.mirror,args.phase) if args.command == "audit" else evidence.export(args.root,args.destination)
        print(json.dumps({key:value for key,value in result.items() if key != "rows"}))


if __name__ == "__main__": main()
