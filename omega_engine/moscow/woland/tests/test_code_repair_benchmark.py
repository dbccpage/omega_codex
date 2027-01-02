"""Tests for multi-seed multi-file code-repair convergence benchmark, OEEIS antibody retention,
and F6/L1-L3 campaign digestion.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from omega_engine_woland.use_cases.code_repair_benchmark import (
    compare_live_vs_seeded_benchmarks,
    digest_campaign_f6_l1,
    run_multiseed_code_repair_benchmark,
)

REPO_ROOT = Path(__file__).resolve().parents[2]


def test_multiseed_code_repair_benchmark_executes_real_multifile_ddc_runtime() -> None:
    report = run_multiseed_code_repair_benchmark(
        REPO_ROOT, seeds=(11, 23, 37), max_rounds=3
    )
    assert report["authority_effect"] == "None"
    assert report["seeds"] == [11, 23, 37]
    assert len(report["tasks"]) == 3
    for paths in report["write_paths_by_task"].values():
        assert len(paths) == 2

    arms = {a["arm"]: a for a in report["arms"]}
    assert set(arms) == {
        "single_critic_core",
        "quorum3_blind_cheap_falsifiers",
        "cross_family_quorum3_blind",
    }
    assert (
        arms["cross_family_quorum3_blind"]["rate"]
        >= arms["single_critic_core"]["rate"]
    )
    assert arms["quorum3_blind_cheap_falsifiers"]["total_defect_reduction"] > 0
    assert report["ddc_outcomes"]["REPAIRED"] > 0
    assert report["f6_attached_candidates"] > 0

    retention = report["antibody_retention"]
    assert retention["autonomous_self_promotions"] == 0
    assert retention["thymus_autoimmune_purged"] == 3
    assert retention["human_thymus_admitted_retained"] == 9
    assert retention["planted_defect_coverage_rate"] == 1.0

    comparison = compare_live_vs_seeded_benchmarks(report, report)
    assert comparison["authority_effect"] == "None"
    assert len(comparison["schedule_convergence_comparison"]) == 3
    assert (
        comparison["antibody_retention_comparison"][
            "seeded_autonomous_self_promotions"
        ]
        == 0
    )


def test_digest_campaign_f6_l1_attaches_only_reproduced_findings(tmp_path: Path) -> None:
    campaign = tmp_path / "campaign"
    campaign.mkdir()
    run_dir = campaign / "trial_1"
    run_dir.mkdir()
    state = {
        "observations": [
            {
                "blocked": False,
                "findings": [],
                "metadata": {
                    "execution_kind": "pfp",
                    "role_id": "azazello",
                    "phase": "intake",
                    "model": "anthropic/claude-3.5-sonnet",
                    "model_family": "anthropic",
                    "rated_cost_usd": "0.020000",
                },
            },
            {
                "blocked": False,
                "findings": [
                    "c2 is false: tally([]) returns [] without raising",
                    "c1 is false: wrong order",
                ],
                "metadata": {
                    "execution_kind": "pfp",
                    "role_id": "natasha",
                    "phase": "intake",
                    "model": "openai/gpt-4o-mini",
                    "model_family": "openai",
                    "rated_cost_usd": "0.002000",
                },
            },
        ]
    }
    (run_dir / "state.json").write_text(json.dumps(state), encoding="utf-8")
    arm_rec = {
        "label": "trial_1",
        "kind": "woland",
        "model": "anthropic/claude-3.5-sonnet",
        "checker_exit": 0,
        "rated_cost_usd": "0.022000",
        "notes": {
            "arm": "woland_preset_cheap_falsifiers_openrouter",
            "task": "review_code_claims",
            "schedule": "quorum3_blind",
        },
    }
    (campaign / "arms.jsonl").write_text(json.dumps(arm_rec) + "\n", encoding="utf-8")

    digest = digest_campaign_f6_l1(campaign)
    assert digest["authority_effect"] == "None"
    assert digest["runs_digested"] == 1
    f6 = digest["f6_prompt_family_digestion"]
    assert f6["reproduced_candidate_antibodies"] == 1
    assert f6["unreproduced_findings_refused"] == 1
    assert f6["all_human_thymus_admitted_false"] is True
    f1 = digest["f1_cross_family_metrics"]
    assert f1["cross_family_claims"] == 2
    assert f1["cross_family_reproduced"] == 1


def _retention_for(pattern: str, *, task_id: str, tag: str, target_file: str, seeds: int) -> dict:
    from omega_engine_epistemic_immune_system.domain.external_admission import (
        AntibodyObservationV1,
    )
    from omega_engine_woland.use_cases.code_repair_benchmark import (
        evaluate_antibody_retention,
    )

    rule_id = f"ab_test_{task_id}_{tag.lower()}"
    observations = [
        AntibodyObservationV1(
            observation_digest="sha256:"
            + hashlib.sha256(f"{task_id}:{tag}:s{seed}".encode("utf-8")).hexdigest(),
            observer_id=f"test:s{seed}",
            run_id=f"run_s{seed}",
        )
        for seed in range(seeds)
    ]
    return evaluate_antibody_retention(
        producer_system="woland.test_epitope",
        candidate_rules=[
            {
                "rule_id": rule_id,
                "task_id": task_id,
                "defect_tag": tag,
                "target_file": target_file,
                "pattern": pattern,
            }
        ],
        observations_by_rule={rule_id: observations},
        f6_attached_count=seeds,
        unreproduced_refused_count=0,
    )


def test_line_epitopes_recover_the_two_recorded_live_misses_through_unchanged_gates() -> None:
    """The two normalizer.py defects the live arm never retained (EPIC-OE-WOLAND-005 next test).

    Recorded live regexes: `key = word\\.strip\\(\\)` fires on the clean file too, and
    `{8}out\\.append\\(key\\)` lost its leading space to a host trim and does not compile.
    The host's line-edge variants must pass compile_safe_pattern, ThymusGate, both fixtures and
    the three-seed promotion threshold with those gates unchanged.
    """
    from omega_engine_woland.use_cases.code_repair_benchmark import (
        REPAIR_BENCHMARK_TASKS,
        first_canonical_epitope,
    )

    task = next(t for t in REPAIR_BENCHMARK_TASKS if t.task_id == "repair_tally_normalization")
    buggy = task.buggy_files["normalizer.py"].decode("utf-8")
    clean = task.clean_files["normalizer.py"].decode("utf-8")

    for tag, recorded in (
        ("DEFECT_LOWERCASE", r"key = word\.strip\(\)"),
        ("DEFECT_EMPTY_GUARD", r"{8}out\.append\(key\)"),
    ):
        raw = _retention_for(
            recorded, task_id=task.task_id, tag=tag, target_file="normalizer.py", seeds=3
        )
        assert raw["human_thymus_admitted_retained"] == 0

        epitope = first_canonical_epitope(recorded, buggy, clean)
        assert epitope is not None
        report = _retention_for(
            epitope, task_id=task.task_id, tag=tag, target_file="normalizer.py", seeds=3
        )
        audit = report["rule_audits"][0]
        assert audit["pattern_compiled"] and audit["thymus_admitted"]
        assert audit["positive_fixture_matched"] and not audit["negative_fixture_matched"]
        assert report["human_thymus_admitted_retained"] == 1
        assert report["autonomous_self_promotions"] == 0

        # Two seeds stay below the unchanged three-seed threshold.
        thin = _retention_for(
            epitope, task_id=task.task_id, tag=tag, target_file="normalizer.py", seeds=2
        )
        assert thin["human_thymus_admitted_retained"] == 0


def test_line_epitopes_never_rescue_overbroad_or_absent_patterns() -> None:
    from omega_engine_woland.use_cases.code_repair_benchmark import (
        REPAIR_BENCHMARK_TASKS,
        first_canonical_epitope,
    )

    for task in REPAIR_BENCHMARK_TASKS:
        noisy_tag, noisy_file, noisy_rx = task.noisy_overbroad_regex
        buggy = task.buggy_files[noisy_file].decode("utf-8")
        clean = task.clean_files[noisy_file].decode("utf-8")
        assert first_canonical_epitope(noisy_rx, buggy, clean) is None
        assert first_canonical_epitope(r"no_such_token_\d{1,3}", buggy, clean) is None
        assert first_canonical_epitope(r"(a+)+$", buggy, clean) is None
