"""Evidence-bound harness evolution: preflight, run, resume, replay and report."""

import argparse
import ast
import hashlib
import json
import os
from pathlib import Path

from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical, digest
from omega_engine.moscow.operads.domain.autopoiesis.research import HarnessCandidateV1
from omega_engine_operating_system.adapters.research_container import RootlessContainerRunner
from omega_engine_operating_system.adapters.rust_host.ffi import locate_host_binary
from omega_engine_operations.domain.rop.result import Err
from omega_engine_pfp.infrastructure.adapters.harness_provider import HarnessProvider
from omega_engine_prompt_civilization.use_cases.research_mutation import bind_mutation
from omega_engine_prompt_civilization.use_cases.research_selection import decide
from omega_engine_woland.infrastructure.estates.prompt_civ_genealogy import (
    PromptCivGenealogyAdapter,
)
from omega_engine_woland.infrastructure.research.checker_adapter import CheckerAdapterV1
from omega_engine_woland.infrastructure.research.harness_evaluator import (
    HarnessEvaluator,
    HarnessProposer,
    validate_projection,
)
from omega_engine_woland.infrastructure.research.harness_protocol import PLAN, prepare
from omega_engine_woland.infrastructure.research.harness_replay import markdown_report, replay
from omega_engine_woland.infrastructure.research.harness_store import HarnessStore
from omega_engine_woland.infrastructure.research.harness_tasks import (
    install_checker_adapter,
    require_checkers,
)
from omega_engine_woland.infrastructure.research.reference_harness import (
    POLICY_ENTRYPOINT,
    reference,
)
from omega_engine_woland.use_cases.research.harness_campaign import HarnessCampaign

ROOT = Path(__file__).resolve().parents[3]


def controls(candidate, *, runner, store, spec):
    existing = store.lookup("controls/" + candidate.candidate_id)
    if existing:
        return existing["passed"]
    files = dict(candidate.files)
    for name in ("search_policy.py", "context_policy.py"):
        ast.parse(files[name])
    options = json.loads(files["workflow.json"])
    if set(options) != {"diversification", "compression", "failure_memory", "diagnosis"} or any(
        type(v) is not bool for v in options.values()
    ):
        raise ValueError("WORKFLOW_OPTIONS_REFUSED")
    parent = store.load(candidate.parent)
    genome = bind_mutation(spec, parent, candidate)
    state = {
        "seed": 1,
        "root": candidate.candidate_id,
        "attempts": [],
        "task": {"id": "control", "contract": "Return a JSON object from stdin."},
        "options": options,
        "memory": [],
    }
    observations = []
    valid = True
    for removed in (None, "diversification", "compression", "failure_memory", "diagnosis"):
        trial = {**state, "options": {**options, **({removed: False} if removed else {})}}
        if removed:
            trial["attempts"] = [
                {
                    "strategy": "conservative",
                    "score": 0,
                    "error": "control",
                    "code": "print('{}')",
                    "evidence": candidate.parent,
                }
            ]
        observation = runner.execute({**files, "entrypoint.py": POLICY_ENTRYPOINT}, trial)
        observed_valid = False
        if (
            observation["returncode"] == 0
            and not observation["truncated"]
            and not observation["timeout"]
        ):
            try:
                projected = json.loads(observation["stdout"])
                packet = validate_projection(projected, trial)
                observed_valid = candidate.candidate_id in packet["evidence_refs"]
            except (ValueError, KeyError, TypeError):
                pass
        observations.append(
            {"removed": removed, "execution": observation, "passed": observed_valid}
        )
        valid = valid and observed_valid
    store.record(
        "controls/" + candidate.candidate_id,
        {
            "candidate": candidate.candidate_id,
            "genome": genome.prompt_id,
            "observations": observations,
            "passed": valid,
        },
    )
    return valid


def execute_campaign(spec, store, provider, runner):
    tasks = store.lookup("tasks")
    evaluator = HarnessEvaluator(
        spec=spec, store=store, provider=provider, runner=runner, tasks=tasks, repo=ROOT
    )
    proposer = HarnessProposer(provider, store)
    genealogy = PromptCivGenealogyAdapter(store.root / "lineage.jsonl")
    reference_candidate = reference(spec.source)
    current = reference(spec.source, baseline=True)
    for candidate in (reference_candidate, current):
        store.retain(candidate)
    campaign = HarnessCampaign(
        spec=spec,
        store=store,
        evaluator=evaluator,
        proposer=proposer,
        select=decide,
        controls=lambda c: controls(c, runner=runner, store=store, spec=spec),
        genealogy=genealogy,
    )
    finals = [
        campaign.trajectory(reference_candidate, name=f"discovery/trajectory-{i}") for i in range(3)
    ]
    arms = {
        "current": current,
        "reference": reference_candidate,
        **{f"trajectory-{i}": c for i, c in enumerate(finals)},
    }
    store.record("transfer/arms", {k: c.candidate_id for k, c in arms.items()})
    # Only this phase accesses the frozen transfer tasks. Discovery has completed.
    for label, candidate in arms.items():
        evaluator.evaluate(
            candidate, panel="transfer", phase="transfer", occurrence="transfer/" + label
        )
    evaluator.evaluate(finals[0], panel="ablations", phase="ablations", occurrence="ablations/full")
    for option in PLAN["ablations"]["remove"]:
        files = dict(finals[0].files)
        settings = json.loads(files["workflow.json"])
        settings[option] = False
        files["workflow.json"] = json.dumps(settings, sort_keys=True)
        candidate = HarnessCandidateV1(
            spec.source, finals[0].candidate_id, tuple(sorted(files.items())), "ablation", option
        )
        store.retain(candidate)
        evaluator.evaluate(
            candidate, panel="ablations", phase="ablations", occurrence="ablations/" + option
        )
    ignition = HarnessEvaluator(
        spec=spec,
        store=store,
        provider=provider,
        runner=runner,
        tasks=tasks,
        repo=ROOT,
        repetitions=1,
        turns=1,
    )
    for repetition in range(3):
        for label, outer in (("original", None), ("evolved", finals[0])):
            loop = HarnessCampaign(
                spec=spec,
                store=store,
                evaluator=ignition,
                proposer=HarnessProposer(provider, store, outer=outer, runner=runner),
                select=decide,
                controls=lambda c: controls(c, runner=runner, store=store, spec=spec),
                genealogy=genealogy,
            )
            loop.trajectory(
                reference_candidate,
                name=f"ignition/{repetition}/{label}",
                steps=3,
                phase="ignition",
                panel="ignition",
                confirmation="ignition",
            )
    store.record(
        "campaign/completed",
        {"experiment": spec.experiment_id, "finals": [c.candidate_id for c in finals]},
    )


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("preflight", "run", "resume", "replay", "report"))
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument(
        "--prices", type=Path, required=True,
        help="Explicit pricing observations: current for live runs, frozen for historical replay",
    )
    parser.add_argument(
        "--pricing-evidence", type=Path, required=True,
        help="Evidence bytes whose SHA-256 is bound by every supplied pricing row"
    )
    parser.add_argument(
        "--image", help="Local Podman image ID, sha256:..., required for live execution"
    )
    parser.add_argument(
        "--live",
        action="store_true",
        help="Run paid compatibility preflight within the original $2 phase cap",
    )
    parser.add_argument(
        "--windows-runtime",
        type=Path,
        help="Pinned local Python 3.12 runtime; offline isolation preflight only",
    )
    parser.add_argument(
        "--windows-runtime-sha256", help="Digest returned by the OEOS runtime preparation command"
    )
    parser.add_argument(
        "--checker-corpus",
        type=Path,
        default=os.environ.get("WOLAND_HARNESS_CHECKER_CORPUS") or None,
        help="proposal_fidelity_protocol_pfp checkout holding the pinned flow, linear and SQL "
        "checkers (default: WOLAND_HARNESS_CHECKER_CORPUS)",
    )
    args = parser.parse_args(argv)
    # Composition: the corpus judges come only from this explicit, digest-checked adapter.
    install_checker_adapter(
        None if args.checker_corpus is None else CheckerAdapterV1.load(args.checker_corpus)
    )
    windows = None
    if args.windows_runtime is not None or args.windows_runtime_sha256 is not None:
        if args.command != "preflight" or args.live or args.image:
            raise ValueError("WINDOWS_PAID_CAMPAIGN_DEFERRED")
        if args.windows_runtime is None:
            raise ValueError("WINDOWS_RUNTIME_REQUIRED")
        from omega_engine_operating_system.adapters.research_windows import WindowsResearchRunner

        windows = WindowsResearchRunner(args.windows_runtime, args.windows_runtime_sha256)
    if args.command in ("run", "resume") or (args.command == "preflight" and args.live):
        require_checkers()
    store = HarnessStore(args.output)
    prices = json.loads(args.prices.read_text(encoding="utf-8"))
    pricing_evidence = args.pricing_evidence.read_bytes()
    evidence_digest = hashlib.sha256(pricing_evidence).hexdigest()
    if any(row["evidence_digest"] != "sha256:" + evidence_digest for row in prices.values()):
        raise ValueError("PRICING_EVIDENCE_DIGEST_MISMATCH")
    store.record("pricing-evidence/" + evidence_digest, {"bytes": store.put(pricing_evidence)})
    execution = windows.configuration if windows else None
    if args.command in ("replay", "report") and store.lookup("configuration"):
        execution = store.lookup("configuration").get("execution")
    spec = (
        prepare(ROOT, store, prices)
        if execution is None
        else prepare(ROOT, store, prices, execution=execution)
    )
    if args.command in ("replay", "report"):
        result = replay(ROOT, store)
    elif args.command == "preflight" and not args.live:
        if windows:
            try:
                observation = windows.preflight()
            except (OSError, RuntimeError, ValueError) as error:
                failure = {
                    "status": "FAIL",
                    "configuration": windows.configuration,
                    "error": str(error),
                    "provider_calls": 0,
                }
                store.record("preflight/windows-isolation-failure/" + digest(failure), failure)
                raise
            store.record(
                "preflight/windows-isolation-observation/" + digest(observation), observation
            )
            store.record(
                "preflight/windows-isolation",
                {"status": "PASS", "configuration": windows.configuration},
            )
        store.record(
            "preflight/offline",
            {
                "status": "OFFLINE_PREPARED",
                "protocol": spec.configuration,
                "provider_compatibility": "NOT_RUN",
                "container_isolation": "NOT_RUN",
                "windows_isolation": "PASS" if windows else "NOT_RUN",
                "remote_handoff": "NOT_APPLICABLE"
                if windows
                else "SSH hostname, username and independently verified host identity required",
            },
        )
        result = replay(ROOT, store)
    else:
        if not args.image:
            raise ValueError("PINNED_CONTAINER_IMAGE_REQUIRED")
        runner = RootlessContainerRunner(args.image)
        observed = runner.preflight()
        store.record("preflight/isolation", observed)
        native = locate_host_binary()
        if isinstance(native, Err):
            raise ValueError(native.error.code)
        store.record(
            "preflight/native",
            {
                "name": native.value.binary.name,
                "sha256": hashlib.sha256(native.value.binary.read_bytes()).hexdigest(),
            },
        )
        provider = HarnessProvider(spec=spec, store=store, prices=prices)
        if args.command == "preflight":
            for role in ("inner", "outer"):
                occurrence = "preflight/compatibility/" + role
                # The provider reuses a settled occurrence without dispatching.
                # A retained refusal must still prevent READY on every resume.
                call = provider.call(
                    "Return a JSON object with a readiness boolean.",
                    "Report readiness.",
                    role=role,
                    phase="preflight",
                    occurrence=occurrence,
                )
                if call.status != "PROVIDER_COMPLETED":
                    raise ValueError("PROVIDER_COMPATIBILITY_FAILED")
            store.record(
                "preflight/live",
                {"status": "READY", "image": args.image, "experiment": spec.experiment_id},
            )
        else:
            preflight = store.lookup("preflight/live")
            if preflight is None or preflight["image"] != args.image:
                raise ValueError("LIVE_PREFLIGHT_REQUIRED")
            execute_campaign(spec, store, provider, runner)
        result = replay(ROOT, store)
    (store.root / "report.json").write_bytes(canonical(result) + b"\n")
    (store.root / "report.md").write_text(markdown_report(result), encoding="utf-8")
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
