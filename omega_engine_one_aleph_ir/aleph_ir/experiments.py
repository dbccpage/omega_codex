"""Fixture presence for experiments A, B, and C.

This module does not edit papers and does not run a Lake build.
``same_profile_holds`` checks the finite equation shape only.
"""
from __future__ import annotations

from pathlib import Path

SEARCH_PATHS = (
    "fm/lean/Aleph/0.0.0.0.3.Obstruction.lean",
    "fm/lean/Math/InformationTheory/ReportFiberDescent.lean",
    "fm/lean/Math/AlgebraicTopology/FiniteCochain.lean",
    "fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean",
    "omega_engine_one_aleph_ir/bridge/finite_lift_obstruction.py",
    "fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean",
    "atlas/papers/000_anomalon_cosmos/ANA-666-ONE/paper.md",
    "atlas/papers/000_anomalon_cosmos/ANA-668-ALEPH/paper.md",
)


def same_profile_holds(weights, values):
    """Per-index check of ``w p * total v = v p * total w``.

    The result is one boolean per index on these two rows. It is not a
    Lean replay of ``WeightProfile.lean``.
    """
    if len(weights) != len(values):
        raise ValueError("weight and value rows differ in length")
    total_w = sum(weights)
    total_v = sum(values)
    return [weights[index] * total_v == values[index] * total_w
            for index in range(len(weights))]


def fixture_report(repo_root):
    root = Path(repo_root)
    fixtures = []
    for rel in SEARCH_PATHS:
        fixtures.append({"path": rel, "exists": (root / rel).is_file()})
    return {
        "fixtures": fixtures,
        "lean_replay": "not-run",
        "experiment_a": "not-run",
        "experiment_b_lean": "not-run",
        "experiment_c_lean": "not-run",
        "experiment_c_python": "equation-only",
        "papers_changed": False,
        "one_derivation": "not-manufactured",
        "blocker": "Lean replay of experiments A, B, and C needs a Lake build; it was not run",
    }


def experiment_c():
    """Python equation checks for SameProfile. Lean replay is not run.

    ``[1, 2]`` against ``[2, 4]`` holds at both indexes. Index 0 of
    ``[1, 2]`` against ``[2, 2]`` is false because ``1 * 4 != 2 * 3``.
    ``[0, 0]`` against ``[1, 1]`` satisfies the cross-multiply equation and
    drops magnitude. That row is not called inequivalent. Substituting
    ``v := w`` into ``profile_refl`` yields ``SameProfile l w w``, which is
    not ``profile_trans``.
    """
    proportional = same_profile_holds([1, 2], [2, 4])
    mixed = same_profile_holds([1, 2], [2, 2])
    zero_scale = same_profile_holds([0, 0], [1, 1])
    return {
        "name": "C",
        "lean_replay": "not-run",
        "equation": "w p * total v = v p * total w",
        "proportional_1_2_vs_2_4": proportional,
        "mixed_1_2_vs_2_2": mixed,
        "index0_1_2_vs_2_2_is_false": mixed[0] is False,
        "zero_scale_0_0_vs_1_1": zero_scale,
        "zero_scale_satisfies_equation": zero_scale == [True, True],
        "zero_scale_preserves_magnitude": False,
        "zero_scale_called_inequivalent": False,
        "profile_refl_substitution_v_eq_w_produces_profile_trans": False,
        "profile_trans_keeps_positivity": True,
        "hypotheses_removed": False,
    }


def _read(root, rel):
    path = Path(root) / rel
    if not path.is_file():
        return ""
    return path.read_text(encoding="utf-8")


def experiment_a(repo_root):
    """Name the three decoder kinds. Reading the source is not a Lean replay."""
    root = Path(repo_root)
    descent = _read(root, "fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean")
    report = _read(root, "fm/lean/Math/InformationTheory/ReportFiberDescent.lean")
    obstruction = _read(root, "fm/lean/Aleph/0.0.0.0.3.Obstruction.lean")
    rows = [
        {
            "decoder": "total",
            "statement": "Descends",
            "domain": "R → R",
            "present": "abbrev Descends" in descent and "Factors p (p ∘ t)" in descent,
        },
        {
            "decoder": "realized-image",
            "statement": "unique_decoder_iff",
            "domain": "Image report → D",
            "present": "abbrev Image" in report and "unique_decoder_iff" in report,
        },
        {
            "decoder": "quotient",
            "statement": "ReportKernel",
            "domain": "source quotient by pi a = pi b",
            "present": "def ReportKernel" in obstruction,
        },
    ]
    return {
        "name": "A",
        "lean_replay": "not-run",
        "decoders": rows,
        "decoders_distinct": len({row["decoder"] for row in rows}) == 3,
        "descends_erases_image_or_quotient": False,
        "empty_source_no_factors": {
            "present": "theorem empty_source_no_factors" in obstruction,
            "refuses": "Factors",
            "reason": "no function from the empty source supplies the demanded map",
            "manufactured_proof": False,
            "lean_replay": "not-run",
        },
    }


def experiment_b():
    """Integer cochain report. This is not Lean transport."""
    from bridge.finite_lift_obstruction import cochain_report

    def _row(edges):
        report = cochain_report(tuple(edges))
        return {
            "edges": list(report["edges"]),
            "cycle_residual": report["cycle_residual"],
            "global_potential": (
                None if report["global_potential"] is None
                else list(report["global_potential"])),
            "every_edge_has_a_local_lift": report["every_edge_has_a_local_lift"],
        }

    triangle = _row((1, 1, 1))
    cocycle = _row((1, 1, -2))
    return {
        "name": "B",
        "lean_replay": "not-run",
        "lean_transport": "not-run",
        "triangle": triangle,
        "cocycle": cocycle,
        "triangle_residual_is_3": triangle["cycle_residual"] == 3,
        "triangle_has_global_potential": triangle["global_potential"] is not None,
        "cocycle_residual_is_0": cocycle["cycle_residual"] == 0,
        "cocycle_has_global_potential": cocycle["global_potential"] is not None,
        "negative_control": "a residual of 3 is not given a global potential",
    }


def experiment_reports(repo_root):
    """Run C, then A, then B. Fixture text is not replay credit."""
    order = []
    report_c = experiment_c()
    order.append(report_c["name"])
    report_a = experiment_a(repo_root)
    order.append(report_a["name"])
    try:
        report_b = experiment_b()
    except Exception as exc:
        report_b = {
            "name": "B",
            "lean_replay": "not-run",
            "error": type(exc).__name__,
            "detail": str(exc),
        }
    order.append(report_b["name"])
    return {"order": order, "C": report_c, "A": report_a, "B": report_b}
