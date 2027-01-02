"""CLI entrypoint for ``python -m omega_engine_pfp.convergence``.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from omega_engine_pfp.convergence.verify import (
    MANIFEST_PATH,
    build_manifest,
    discover_repo_root,
    require_regular_control_file,
    verify_convergence,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="omega_engine_pfp.convergence",
        description="Build or verify the cross-repository SHA-256 convergence manifest.",
    )
    parser.add_argument("--check", action="store_true", help="verify convergence digests (default)")
    parser.add_argument("--write", action="store_true", help="regenerate convergence_manifest.json")
    parser.add_argument("--repo-root", type=Path, default=None, help="anomalon checkout root")
    parser.add_argument("--pfp-root", type=Path, default=None, help="proposal_fidelity_protocol_pfp root")
    parser.add_argument("--tfqm-root", type=Path, default=None, help="theory_of_finite_quantum_mechanics root")
    parser.add_argument("--manifest", type=Path, default=MANIFEST_PATH, help="path to convergence_manifest.json")
    parser.add_argument("--json", action="store_true", help="emit JSON report only")
    args = parser.parse_args(argv)

    if args.write:
        try:
            require_regular_control_file(args.manifest)
        except FileNotFoundError:
            pass
        except (OSError, ValueError) as exc:
            parser.error(str(exc))
        repo_root = (args.repo_root or discover_repo_root() or Path.cwd()).resolve()
        pfp_root = (args.pfp_root or (repo_root.parent / "proposal_fidelity_protocol_pfp")).resolve()
        tfqm_root = (args.tfqm_root or (repo_root.parent / "theory_of_finite_quantum_mechanics")).resolve()
        manifest = build_manifest(repo_root, pfp_root, tfqm_root)
        args.manifest.write_text(
            json.dumps(manifest, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )

    try:
        report = verify_convergence(
            repo_root=args.repo_root,
            manifest_path=args.manifest,
            pfp_root=args.pfp_root,
            tfqm_root=args.tfqm_root,
        )
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        status = "PASS" if report["ok"] else "FAIL"
        print(
            f"convergence_verifier: {status} "
            f"(quantum_physics={report['quantum_physics_parity']}, "
            f"lean4_bound={report['lean4_bound_modules']}, "
            f"mismatches={report['mismatch_count']})"
        )
        for item in report["mismatches"]:
            print(f"  MISMATCH: {item}", file=sys.stderr)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
