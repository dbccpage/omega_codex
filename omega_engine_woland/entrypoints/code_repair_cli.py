"""Run one offline, supplied-patch DDC attempt with fixed host-selected checks."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from omega_engine.moscow.operads.contracts.ddc_code_repair_v1 import CodeRepairRequestV1
from omega_engine_woland.infrastructure.ddc_code_repair import CodeRepairRuntime
from omega_engine_woland.infrastructure.estates.oeeis_immune import OeeisImmuneAdapter
from omega_engine_woland.infrastructure.estates.prompt_civ_genealogy import (
    PromptCivGenealogyAdapter,
)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--run-directory", type=Path, required=True)
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args(argv)
    try:
        request = CodeRepairRequestV1.model_validate_json(args.request.read_bytes())
        runtime = CodeRepairRuntime(
            request, args.source_root, args.run_directory, repo_root=args.repo_root,
            immune_checker=OeeisImmuneAdapter(args.repo_root).as_candidate_checker(),
            genealogy=PromptCivGenealogyAdapter(args.run_directory / "lineage.jsonl"),
        )
        result = runtime.run()
        execution = result["execution"]
        print(json.dumps({
            "outcome": execution["outcome"], "run_key": execution["run_key"],
            "candidate_id": execution["candidate_id"],
            "receipt": str(args.run_directory.absolute() / "receipt.json") if runtime._owns_run else None,
            "native_steps": len(execution["native_run"]["steps"]),
            "source_application": "NOT_PERFORMED", "mathematical_measurement": "NOT_MEASURED",
            "authority_effect": "None",
        }, sort_keys=True))
        return 0 if execution["outcome"] in {"REPAIRED", "NO_REPAIR_NEEDED"} else 2
    except (OSError, ValueError, TypeError) as error:
        print(json.dumps({"outcome": "REFUSED", "code": getattr(error, "code", "INPUT_REFUSED"),
                          "detail": str(error), "authority_effect": "None"}, sort_keys=True))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
