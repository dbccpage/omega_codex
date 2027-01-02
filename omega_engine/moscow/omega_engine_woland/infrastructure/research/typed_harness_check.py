"""The existing C/R/E/I/M/T repair path with container-backed, host-owned checks."""

import difflib
import hashlib
import subprocess
import tempfile
from pathlib import Path

from omega_engine.moscow.operads.contracts.ddc_code_repair_v1 import CodeRepairRequestV1, LocalCheckV1
from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical
from omega_engine_woland.infrastructure.ddc_code_repair import CodeRepairRuntime
from omega_engine_woland.infrastructure.estates.oeeis_immune import OeeisImmuneAdapter
from omega_engine_woland.infrastructure.estates.prompt_civ_genealogy import (
    PromptCivGenealogyAdapter,
)
from omega_engine_woland.infrastructure.research.harness_tasks import execute_cases


def typed_check(repo, runner, store, code, task, cases):
    initial = "import json\nprint(json.dumps({'unimplemented': True}))\n"
    patch = "".join(
        difflib.unified_diff(
            initial.splitlines(True),
            (code.rstrip() + "\n").splitlines(True),
            fromfile="a/solution.py",
            tofile="b/solution.py",
        )
    )
    if not patch:
        return False, store.put(canonical({"status": "INEFFECTIVE"}))
    with tempfile.TemporaryDirectory(prefix="oe-typed-check-") as temp:
        root = Path(temp)
        source = root / "source"
        source.mkdir()
        (source / "solution.py").write_bytes(initial.encode())
        request = CodeRepairRequestV1(
            run_key="harness-check",
            objective="Execute a typed repair and verify downstream outputs",
            sources={"solution.py": hashlib.sha256(initial.encode()).hexdigest()},
            write_paths=("solution.py",),
            checks=(
                LocalCheckV1(check_id="downstream", argv=("rootless-container", "downstream")),
            ),
            candidate_patch=patch,
        )
        observations = []

        def checks(check, workspace):
            rows = execute_cases(
                runner, (workspace / "solution.py").read_text(encoding="utf-8"), task, cases, store
            )
            observations.append(rows)
            return subprocess.CompletedProcess(
                check.argv, 0 if all(r["passed"] for r in rows) else 1, canonical(rows), b""
            )

        runtime = CodeRepairRuntime(
            request,
            source,
            root / "execution",
            repo_root=repo,
            immune_checker=OeeisImmuneAdapter(repo).as_candidate_checker(),
            genealogy=PromptCivGenealogyAdapter(root / "lineage.jsonl"),
            check_runner=checks,
        )
        result = runtime.run()
        retained = {
            "code": store.put(code.encode()),
            "task": task["id"],
            "cases": [store.put(canonical(c)) for c in cases],
            "runtime": result,
            "observations": observations,
            "container_image": runner.image,
            "environment_profile": "rootless-container-v1",
        }
        key = store.put(canonical(retained))
        return result["execution"]["outcome"] == "REPAIRED", key
