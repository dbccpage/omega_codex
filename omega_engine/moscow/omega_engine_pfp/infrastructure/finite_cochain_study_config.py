"""Frozen per-version parameters for the matched finite-cochain studies.

A study's manifest names its version; a manifest without one is v8, so v8
evidence replays with exactly the parameters it was frozen under. Version
parameters change the arena (decoding, feedback, task draw, budget), never the
G1-G5 predicates or the private oracle. AuthorityEffect: None.
"""

from types import MappingProxyType

ARMS = ("A", "B", "Bminus")


def _freeze(value):
    return MappingProxyType(value)


STUDIES = _freeze({
    "v8": _freeze(dict(
        version="v8",
        study_id="finite-cochain-v8-anthropic",
        task_prefix="fqm8",
        task_seed=2026110908,
        pilot_seed=2026110909,
        schedule_seed=2026110910,
        # (kind, count, harmless-missing count among them)
        composition=(("exact", 20, 5), ("closed", 20, 0), ("faces", 20, 5),
                     ("unknown_faces", 10, 0), ("unknown_closed", 10, 0)),
        thinking="disabled",
        effort=None,
        max_output_tokens=3000,
        feedback="codes",
        pilot_arms=ARMS,
        tasks_per_shard=5,
        main_shards=16,
        main_scope_microusd=175000,
        pilot_scope_microusd=(50000, 50000),
        prior_reserve_microusd=2000000,
        total_cap_microusd=5000000,
        win_rule=dict(primary_gain_tasks=6, alternative_refusal_gain_tasks=5,
                      alternative_over_refusal_increase_at_most=3),
        floor_determined_at_most=None,
        calibration_min_accepted=None,
        calibration_min_bound_replies=None,
        projection_ceiling_microusd=None,
        protocol_document="omega_engine_pfp/documentation/finite_cochain_v8_protocol.md",
    )),
    "v9": _freeze(dict(
        version="v9",
        study_id="finite-cochain-v9-workspace-parity",
        task_prefix="fqm9",
        task_seed=2026110920,
        pilot_seed=2026110921,
        schedule_seed=2026110922,
        composition=(("exact", 10, 3), ("closed", 10, 0), ("faces", 10, 2),
                     ("unknown_faces", 5, 0), ("unknown_closed", 5, 0)),
        # Calibration: 8 determined (2 harmless-missing) + 2 underdetermined.
        calibration_composition=(("exact", 3, 1), ("closed", 3, 0), ("faces", 2, 1),
                                 ("unknown_faces", 1, 0), ("unknown_closed", 1, 0)),
        thinking="adaptive",
        effort="medium",
        max_output_tokens=8000,
        feedback="residuals",
        pilot_arms=("A",),
        tasks_per_shard=5,
        main_shards=8,
        main_scope_microusd=143750,
        pilot_scope_microusd=(200000, 0),
        prior_reserve_microusd=2763717,
        total_cap_microusd=5000000,
        win_rule=dict(primary_gain_tasks=4, alternative_refusal_gain_tasks=3,
                      alternative_over_refusal_increase_at_most=2),
        floor_determined_at_most=2,
        calibration_min_accepted=2,
        calibration_min_bound_replies=8,
        # Main proceeds only if (calibration rated cost per call) x (6 B/Bminus
        # calls + calibration A calls per task) x 40 tasks stays at or below
        # this. Each 143,750 scope stops at 80% less one 2x hold, so about
        # 8 x 99,000 is usable; the ceiling keeps a quarter of that in reserve.
        projection_ceiling_microusd=600000,
        projection_fixed_calls_per_task=6,
        protocol_document="omega_engine_pfp/documentation/finite_cochain_v9_protocol.md",
    )),
})


def study(version=None):
    """Version parameters; a manifest that names no version is v8."""
    name = "v8" if version is None else version
    if name not in STUDIES:
        raise ValueError("UNKNOWN_STUDY_VERSION")
    return STUDIES[name]


def task_counts(composition):
    total = sum(count for _, count, _ in composition)
    under = sum(count for kind, count, _ in composition if kind.startswith("unknown"))
    harmless = sum(missing for _, _, missing in composition)
    return total, total - under, under, harmless
