"""Freeze source, checkers, partitions, prices and analysis before discovery."""

import hashlib
from pathlib import Path

from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from omega_engine.moscow.operads.domain.autopoiesis.research import PHASE_CAPS, ExperimentSpecV1
from omega_engine_woland.infrastructure.research.harness_tasks import (
    freeze_tasks,
    installed_checker_adapter,
)

PLAN = {
    "schema": "woland.harness-protocol.v1",
    "total_microusd": 40_000_000,
    "phase_caps": dict(PHASE_CAPS),
    "trajectories": 3,
    "rewrite_steps": 6,
    "repetitions": 3,
    "max_inner_turns": 6,
    "max_input_tokens": 8000,
    "max_inner_output_tokens": 2000,
    "max_outer_output_tokens": 3000,
    "max_provider_concurrency": 2,
    "actual_dispatch": "sequential",
    "softmax_probability": "3/10",
    "softmax_temperature": 1,
    "ucb_exploration_squared": 2,
    "fork_period": 5,
    "failure_threshold": "3/20",
    "failure_signatures": 3,
    "recent_context_attempts": 2,
    "candidate_serialized_file_byte_cap": 3600,
    "outer_context": "root, current champion, six task aggregates, two recent trajectory-local decision references",
    "selection": "exact-correctness-first, exact-cost-second, incumbent-on-tie; Pareto front retained",
    "confirmation": "fresh calls on frozen confirmation panel; no family regression; invariant controls",
    "transfer": {"repair": 4, "certificate": 4, "workflow": 4, "sql": 8, "repetitions": 3},
    "ablations": {
        "panel": "distinct 12 tasks",
        "incumbent": "trajectory-0 (fixed before transfer)",
        "remove": ["diversification", "compression", "failure_memory", "diagnosis"],
        "repetitions": 3,
    },
    "ignition": {
        "paired_repetitions": 3,
        "rewrite_steps": 3,
        "inner_repetitions": 1,
        "inner_turns": 1,
        "outer_model": "claude-sonnet-5-5",
        "inner_model": "claude-haiku-5-5",
        "scope": "exploratory",
    },
    "analysis": {
        "unit": "task; average three fresh model trials within task",
        "ci": "95% paired task bootstrap, 2000 draws, seed 26457",
        "test": "two-sided exact paired sign test on task completion differences",
        "multiplicity": "Holm: seven transfer contrasts; four ablation contrasts as a separate family",
        "missing": "retain assignment; zero completion credit; withhold comparative claims for incomplete panels",
    },
    "baseline": "Existing sequential propose/check policy projected into the same bounded task adapter; no strategy mixture, compression, memory or diagnosis requirement. Not the unchanged production learning service.",
    "no_seed_claim": "Local seeds reproduce scheduling only; provider repetitions are fresh unseeded calls.",
    "checkers": "immutable within experiment; defects require a new checker version and new baselines",
    "retained_holds": "missing or ambiguous usage halts dispatch; no implicit retries",
    "authority": "experimental incumbent only; no PR, production admission or activation",
    "source_pdf": {
        "file": "2609.26457v1.pdf",
        "sha256": "8ba79e0ad1028e43b0a47ee06162c9b3996ec90f7990b7ec35993444e505409b",
        "url": "https://arxiv.org/abs/2609.26457v1",
        "pages": 28,
    },
}

SOURCE_DIRS = (
    "omega_engine/crates_rs/omega_woland",
    "src/omega_engine_v0_runtime/crates/omega_operads",
    "omega_engine/crates_rs/omega_functional",
    "omega_engine/crates_rs/omega_symbol_game",
    "omega_engine_governance/domain",
    "omega_engine_pfp/domain",
    "omega_engine_operations/domain",
    "omega_engine_operations/use_cases/verification",
    "omega_engine_operads/domain",
    "omega_engine_operads/skill_operad/domain",
    "omega_engine_operating_system/domain",
    "omega_engine_operating_system/application",
    "omega_engine_operating_system/adapters/intelligence_custody",
    "omega_engine_prompt_civilization/controllers",
    "omega_engine_woland/domain",
    "omega_engine_woland/infrastructure/estates",
    "omega_engine/moscow/operads/domain/anti_skills",
    "omega_engine_operations/domain/rop",
    "omega_engine_epistemic_immune_system/domain",
    "omega_engine_epistemic_immune_system/infrastructure",
    "omega_engine_woland/infrastructure/research",
    "omega_engine_woland/infrastructure/providers",
    "omega_engine_woland/domain/providers",
    "omega_engine_woland/use_cases/providers",
    "omega_engine_woland/use_cases/research",
    "omega_engine_woland/entrypoints/research",
    "omega_engine/moscow/operads/domain/autopoiesis",
    "omega_engine_operads/contracts",
    "omega_engine_operads/application",
    "omega_engine_operads/infrastructure",
    "omega_engine/moscow/operads/domain/entities",
    "omega_engine/moscow/operads/domain/value_objects",
    "omega_engine_operads/catalog/contracts/v1",
    "omega_engine_operads/skill_operad/resolver",
    "omega_engine_operads/skill_operad/skill_compiler",
    "omega_engine_prompt_civilization/use_cases",
    "omega_engine_prompt_civilization/domain",
    "omega_engine_prompt_civilization/infrastructure",
    "omega_engine_epistemic_immune_system/use_cases",
    "omega_engine_pfp/infrastructure/adapters",
    "omega_engine_operating_system/adapters/rust_host",
    "omega_engine_woland/tests/pilots/c052_maxflow_mincut_certificates/judge_packet",
    "omega_engine_woland/tests/pilots/c054_exact_linear_systems/judge_packet",
    "omega_engine_woland/tests/pilots/c059_sql_null_total_query_synthesis/judge_packet",
    "omega_engine_woland/tests/pilots/c059_sql_null_total_query_synthesis/reference_solver",
)
SOURCE_FILES = (
    "omega_engine_governance/contracts/__init__.py",
    "omega_engine_governance/contracts/ddc_packets.py",
    "omega_engine_governance/contracts/dda_packets.py",
    "omega_engine/crates_rs/omega_wdp/src/ddc/ddc_alphabet.rs",
    "omega_engine_governance/_law/__init__.py",
    "omega_engine_governance/anomalon_councils/__init__.py",
    "omega_engine_pfp/functional_boundary.py",
    "omega_engine_operating_system/adapters/fixtures.py",
    "omega_engine/crates_rs/Cargo.toml",
    "omega_engine/crates_rs/Cargo.lock",
    "omega_engine_operating_system/adapters/research_container.py",
    "omega_engine_operating_system/adapters/research_windows.py",
    "omega_engine_operating_system/adapters/windows_research_native.py",
    "omega_engine_operating_system/adapters/windows_research_runtime.py",
    "omega_engine_operating_system/adapters/windows_research_probe.py",
    "omega_engine_woland/infrastructure/ddc_code_repair.py",
    "omega_engine_woland/infrastructure/estates/oeeis_immune.py",
    "omega_engine_woland/infrastructure/estates/prompt_civ_genealogy.py",
)


def source_manifest(repo):
    paths = {Path(p) for p in SOURCE_FILES}
    for directory in SOURCE_DIRS:
        paths.update(
            p.relative_to(repo)
            for p in (repo / directory).rglob("*")
            if p.suffix in (".py", ".json", ".yaml", ".rs", ".toml", ".lock")
            and "__pycache__" not in p.parts
        )
    # Include package initializers needed for an extracted, non-ambient replay.
    parents = {parent for path in paths for parent in path.parents}
    for parent in parents:
        initializer = parent / "__init__.py"
        if (repo / initializer).is_file():
            paths.add(initializer)
    return {
        p.as_posix(): hashlib.sha256((repo / p).read_bytes()).hexdigest() for p in sorted(paths)
    }


def prepare(repo, store, prices, *, execution=None):
    existing = store.lookup("experiment")
    if existing:
        spec = ExperimentSpecV1(**existing)
        verify_frozen(repo, store, spec)
        if store.lookup("configuration").get("execution") != execution:
            raise ValueError("FROZEN_EXECUTION_CHANGED")
        original = store.lookup("prices")
        economic_fields = (
            "model_deployment_id",
            "input_microusd_per_mtok",
            "output_microusd_per_mtok",
        )

        def economics(value):
            return {model: tuple(row[k] for k in economic_fields) for model, row in value.items()}

        if economics(original) != economics(prices):
            raise ValueError("FROZEN_PRICING_CHANGED")
        if original != prices:
            # Observation freshness may change; economic terms and the original wallet may not.
            store.record("pricing-refresh/" + digest(prices), prices)
        return spec
    sources = source_manifest(repo)
    checker = {
        k: v
        for k, v in sources.items()
        if "judge_packet" in k
        or "reference_solver" in k
        or k.endswith(("harness_tasks.py", "typed_harness_check.py", "harness_evaluator.py"))
    }
    adapter = installed_checker_adapter()
    if adapter is not None:
        # The external corpus is part of the checker the experiment is frozen on.
        checker["checker_adapter"] = adapter.record()
    tasks = freeze_tasks()
    config = {"protocol": PLAN, "prices": prices}
    if execution is not None:
        config["execution"] = execution
    campaign = "aide2-" + digest({"source": sources, "tasks": tasks, "config": config})[:24]
    spec = ExperimentSpecV1(
        campaign, digest(sources), digest(checker), digest(tasks), campaign, digest(config)
    )
    for name, value in (
        ("sources", sources),
        ("checker", checker),
        ("tasks", tasks),
        ("configuration", config),
        ("prices", prices),
    ):
        store.record(name, value)
    store.record("experiment", spec.to_dict())
    return spec


def verify_frozen(repo, store, spec):
    if digest(source_manifest(repo)) != spec.source:
        raise ValueError("FROZEN_SOURCE_CHANGED")
    for name, key in (
        ("sources", spec.source),
        ("checker", spec.checker),
        ("tasks", spec.split),
        ("configuration", spec.configuration),
    ):
        if digest(store.lookup(name)) != key:
            raise ValueError("FROZEN_BINDING_CHANGED:" + name)
    frozen_adapter = store.lookup("checker").get("checker_adapter")
    adapter = installed_checker_adapter()
    if frozen_adapter is not None and adapter is None:
        raise ValueError("FROZEN_CHECKER_ADAPTER_MISSING")
    current_adapter = None if adapter is None else adapter.record()
    if current_adapter != frozen_adapter:
        # Absence is frozen too: adding judges after offline preparation would
        # evaluate an experiment against a checker its spec never bound.
        raise ValueError("FROZEN_CHECKER_ADAPTER_CHANGED")
    list(store.events())
    return True
