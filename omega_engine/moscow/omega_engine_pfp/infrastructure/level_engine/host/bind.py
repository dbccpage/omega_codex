"""Write or check the binding layer: ``bindings/L<NNN>.json``.

The binding is the only place a level number appears.  The ladder row is
bound by the SHA-256 of its bytes (the line whose first field is the level,
without its line ending) in the authenticated packaged table. Its historical
commit and path are retained as provenance. Row text is never stored here.

This module reads the inputs (the level tables, the packaged table, the
registries, each challenge's fixture rows). The record order, the pin check,
the row digests, the fixture roles, the target and the drift comparison are
computed by the native engine (``omega_lifts::level_engine::bind``).

AuthorityEffect: None
"""

from __future__ import annotations

import argparse
import sys
from typing import Any

if __name__ == "__main__":
    import runpy

    sys.argv = [sys.argv[0], "bind", *sys.argv[1:]]
    raise SystemExit(runpy.run_module(
        "omega_engine_pfp.infrastructure.level_engine.host",
        run_name="__main__",
    ))

from omega_engine_pfp.infrastructure.level_engine.host import native_port as native
from omega_engine_pfp.infrastructure.level_engine.host.context import (
    LevelEngineOperationPorts,
    current_context,
)

ROOT = current_context().runtime_root

from omega_engine_pfp.infrastructure.level_engine.host.research_engine.canon import (  # noqa: E402
    load_path,
    write_bytes,
)
from omega_engine_pfp.infrastructure.level_engine.host.research_engine.level import (
    load_spec,  # noqa: E402
)

LEVELS: dict[int, dict[str, object]] = {
    0: {"challenge_id": "bare_inscription", "answer_type": "A", "kernel": "replay"},
    1: {"challenge_id": "first_separation", "answer_type": "D", "kernel": "replay"},
    2: {"challenge_id": "edge_endpoints", "answer_type": "D", "kernel": "relation_tables"},
    3: {"challenge_id": "cell_faces", "answer_type": "D", "kernel": "incidence_chains"},
    4: {"challenge_id": "cell_orientation", "answer_type": "D", "kernel": "incidence_chains"},
    5: {"challenge_id": "distance_form", "answer_type": "M", "kernel": "root_enclosures"},
    6: {"challenge_id": "conservative_embedding", "answer_type": "M", "kernel": "replay"},
    7: {"challenge_id": "cycle_words", "answer_type": "M", "kernel": "relation_tables"},
    8: {"challenge_id": "flow_certificate", "answer_type": "M", "kernel": "rational_tables"},
    9: {"challenge_id": "carried_reversal", "answer_type": "M", "kernel": "replay"},
    10: {"challenge_id": "scope_fence", "answer_type": "M", "kernel": "root_enclosures"},
    11: {"challenge_id": "positioned_join", "answer_type": "M", "kernel": "replay"},
    13: {"challenge_id": "route_replay", "answer_type": "M", "kernel": "replay"},
    14: {"challenge_id": "bounded_mask", "answer_type": "M", "kernel": "replay"},
    15: {"challenge_id": "host_bound_verdict", "answer_type": "M", "kernel": "replay"},
    16: {"challenge_id": "stage_chain", "answer_type": "M", "kernel": "replay"},
    17: {"challenge_id": "tagged_digest", "answer_type": "M", "kernel": "replay"},
    18: {"challenge_id": "three_way_split", "answer_type": "M", "kernel": "incidence_chains"},
    19: {"challenge_id": "table_polynomial", "answer_type": "M", "kernel": "root_enclosures"},
    21: {"challenge_id": "loop_products", "answer_type": "M", "kernel": "link_transport"},
    22: {"challenge_id": "reindexed_fibres", "answer_type": "M", "kernel": "relation_tables"},
    23: {"challenge_id": "glued_patches", "answer_type": "D", "kernel": "relation_tables"},
    24: {"challenge_id": "recomputed_labels", "answer_type": "M", "kernel": "relation_tables"},
    25: {"challenge_id": "formal_inverses", "answer_type": "D", "kernel": "relation_tables"},
    26: {"challenge_id": "coloured_slots", "answer_type": "M", "kernel": "relation_tables"},
    27: {"challenge_id": "associator_tables", "answer_type": "M", "kernel": "relation_tables"},
    28: {"challenge_id": "both_round_trips", "answer_type": "M", "kernel": "rational_tables"},
    29: {"challenge_id": "boundary_chain", "answer_type": "M", "kernel": "replay"},
    30: {"challenge_id": "filtered_pages", "answer_type": "M", "kernel": "incidence_chains"},
    31: {"challenge_id": "class_operations", "answer_type": "M", "kernel": "incidence_chains"},
    32: {"challenge_id": "observed_blocks", "answer_type": "M", "kernel": "replay"},
    33: {"challenge_id": "scale_steps", "answer_type": "M", "kernel": "rational_tables"},
    34: {"challenge_id": "weight_slopes", "answer_type": "M", "kernel": "rational_tables"},
    35: {"challenge_id": "step_weights", "answer_type": "M", "kernel": "rational_tables"},
    36: {"challenge_id": "weighted_update", "answer_type": "M", "kernel": "rational_tables"},
    37: {"challenge_id": "forced_differences", "answer_type": "M", "kernel": "finite_models"},
    38: {"challenge_id": "same_background", "answer_type": "M", "kernel": "finite_models"},
    39: {"challenge_id": "joint_payoffs", "answer_type": "M", "kernel": "finite_games"},
    40: {"challenge_id": "stable_profiles", "answer_type": "M", "kernel": "finite_games"},
    41: {"challenge_id": "use_once_terms", "answer_type": "M", "kernel": "relation_tables"},
    42: {"challenge_id": "dual_endpoints", "answer_type": "M", "kernel": "finite_automata"},
    43: {"challenge_id": "granted_steps", "answer_type": "M", "kernel": "replay"},
    44: {"challenge_id": "witnessed_triples", "answer_type": "M", "kernel": "bounded_triples"},
    45: {"challenge_id": "bound_axioms", "answer_type": "M", "kernel": "proof_tables"},
    46: {"challenge_id": "confirmed_runs", "answer_type": "M", "kernel": "proof_tables"},
    47: {"challenge_id": "mirror_pairs", "answer_type": "M", "kernel": "pair_arithmetic"},
    48: {"challenge_id": "unit_rows", "answer_type": "M", "kernel": "pair_arithmetic"},
    49: {"challenge_id": "named_frames", "answer_type": "M", "kernel": "pair_arithmetic"},
    50: {"challenge_id": "square_one", "answer_type": "M", "kernel": "pair_arithmetic"},
    51: {"challenge_id": "split_weights", "answer_type": "M", "kernel": "pair_arithmetic"},
    52: {"challenge_id": "ordered_splits", "answer_type": "M", "kernel": "pair_arithmetic"},
    53: {"challenge_id": "paired_frames", "answer_type": "M", "kernel": "pair_arithmetic"},
    54: {"challenge_id": "joint_rank", "answer_type": "M", "kernel": "pair_arithmetic"},
    55: {"challenge_id": "far_blind", "answer_type": "M", "kernel": "pair_arithmetic"},
    56: {"challenge_id": "side_reduction", "answer_type": "M", "kernel": "pair_arithmetic"},
    57: {"challenge_id": "size_keeping", "answer_type": "M", "kernel": "pair_arithmetic"},
    58: {"challenge_id": "overlap_choices", "answer_type": "M", "kernel": "finite_labels"},
    59: {"challenge_id": "two_party_bound", "answer_type": "M", "kernel": "rational_tables"},
    60: {"challenge_id": "commuting_checks", "answer_type": "M", "kernel": "parity_words"},
    61: {"challenge_id": "walk_transport", "answer_type": "M", "kernel": "link_transport"},
    62: {"challenge_id": "face_products", "answer_type": "M", "kernel": "link_transport"},
    63: {"challenge_id": "hinge_deficits", "answer_type": "M", "kernel": "root_enclosures"},
    64: {"challenge_id": "closed_faces", "answer_type": "M", "kernel": "link_transport"},
    65: {"challenge_id": "step_squares", "answer_type": "D", "kernel": "step_systems"},
    66: {"challenge_id": "signed_totals", "answer_type": "M", "kernel": "rational_tables"},
    67: {"challenge_id": "answer_keeping", "answer_type": "M", "kernel": "answer_maps"},
    68: {"challenge_id": "outward_bounds", "answer_type": "M", "kernel": "root_enclosures"},
    69: {"challenge_id": "isolated_roots", "answer_type": "M", "kernel": "root_enclosures"},
    70: {"challenge_id": "table_roots", "answer_type": "M", "kernel": "rational_tables"},
    71: {"challenge_id": "rated_limits", "answer_type": "M", "kernel": "root_enclosures"},
    72: {"challenge_id": "rim_cochains", "answer_type": "M", "kernel": "incidence_chains"},
    73: {"challenge_id": "refined_sums", "answer_type": "M", "kernel": "root_enclosures"},
    74: {"challenge_id": "typed_queries", "answer_type": "M", "kernel": "relation_tables"},
    75: {"challenge_id": "patched_views", "answer_type": "M", "kernel": "relation_tables"},
    76: {"challenge_id": "signed_cells", "answer_type": "M", "kernel": "incidence_chains"},
    77: {"challenge_id": "serial_receipts", "answer_type": "M", "kernel": "proof_tables"},
    78: {"challenge_id": "ordered_log", "answer_type": "M", "kernel": "relation_tables"},
    79: {"challenge_id": "merge_tables", "answer_type": "D", "kernel": "relation_tables"},
    80: {"challenge_id": "exact_grants", "answer_type": "D", "kernel": "relation_tables"},
    81: {"challenge_id": "budgeted_releases", "answer_type": "M", "kernel": "rational_tables"},
    82: {"challenge_id": "signed_chains", "answer_type": "M", "kernel": "proof_tables"},
    83: {"challenge_id": "lineage_pins", "answer_type": "M", "kernel": "proof_tables"},
    84: {"challenge_id": "rerun_calls", "answer_type": "M", "kernel": "proof_tables"},
    85: {"challenge_id": "narrowing_handoffs", "answer_type": "M", "kernel": "relation_tables"},
    86: {"challenge_id": "grounded_traces", "answer_type": "M", "kernel": "relation_tables"},
    87: {"challenge_id": "mutant_challenges", "answer_type": "M", "kernel": "relation_tables"},
    88: {"challenge_id": "limited_runs", "answer_type": "M", "kernel": "step_systems"},
    89: {"challenge_id": "composed_errors", "answer_type": "M", "kernel": "rational_tables"},
    90: {"challenge_id": "covered_clauses", "answer_type": "M", "kernel": "proof_tables"},
    91: {"challenge_id": "renamed_formulas", "answer_type": "M", "kernel": "finite_models"},
    92: {"challenge_id": "resolution_claims", "answer_type": "M", "kernel": "proof_tables"},
    93: {"challenge_id": "compiled_branches", "answer_type": "M", "kernel": "step_systems"},
    94: {"challenge_id": "wired_handshakes", "answer_type": "M", "kernel": "relation_tables"},
    95: {"challenge_id": "counted_runs", "answer_type": "M", "kernel": "step_systems"},
    96: {"challenge_id": "counted_trials", "answer_type": "M", "kernel": "rational_tables"},
    97: {"challenge_id": "killed_mutants", "answer_type": "M", "kernel": "relation_tables"},
    98: {"challenge_id": "differential_pairs", "answer_type": "M", "kernel": "rational_tables"},
    99: {"challenge_id": "seeded_shrinks", "answer_type": "M", "kernel": "step_systems"},
    100: {"challenge_id": "scoped_release", "answer_type": "M", "kernel": "relation_tables"},
}

# Research-tree replays (the author's ruling of 2026-09-25): a second record
# at a level, under the replayed-evidence key, whose witness a 19L57G1
# research tree holds, read through the vendored clone.  A level's first
# record is tagged ``L``; its research-tree replay ``T``.  Only a level whose
# first record is the harness's may carry one, so the two never share a key.
TREE_REPLAYS: dict[int, dict[str, object]] = {
    23: {"challenge_id": "observer_glue", "answer_type": "M", "kernel": "replay",
         "trees": ["g014_observer_descent"]},
    58: {"challenge_id": "shared_labels", "answer_type": "M", "kernel": "replay",
         "trees": ["natural_sections"]},
    59: {"challenge_id": "row_margin", "answer_type": "M", "kernel": "replay",
         "trees": ["p208b_contextuality_nonlocality"]},
    60: {"challenge_id": "site_checks", "answer_type": "M", "kernel": "replay",
         "trees": ["p209c_stabilizer_codes"]},
    61: {"challenge_id": "walk_relabels", "answer_type": "M", "kernel": "replay",
         "trees": ["convention_price", "sign_slice"]},
    62: {"challenge_id": "face_walk_products", "answer_type": "M", "kernel": "replay",
         "trees": ["natural_sections"]},
    65: {"challenge_id": "register_squares", "answer_type": "M", "kernel": "replay",
         "trees": ["native_bridge"]},
    66: {"challenge_id": "pairing_certificates", "answer_type": "M", "kernel": "replay",
         "trees": ["fresh_characters", "natural_sections"]},
    72: {"challenge_id": "chord_square_rim", "answer_type": "M", "kernel": "replay",
         "trees": ["natural_sections"]},
}


def record_tag(level: int, tree: bool = False) -> str:
    return f"{'T' if tree else 'L'}{level:03d}"


def _native(op: str, **payload: Any) -> Any:
    """One binding operation; a refusal keeps the engine's code as a ``ValueError``."""
    try:
        return native.evaluate("bind", op, **payload)
    except native.NativeRefusal as error:
        raise ValueError(str(error)) from error


def _tables() -> dict[str, object]:
    return {"levels": {str(lv): meta for lv, meta in LEVELS.items()},
            "tree_replays": {str(lv): meta for lv, meta in TREE_REPLAYS.items()}}


def records() -> list[tuple[str, int, dict[str, object]]]:
    """(tag, level, meta) of every record the engine binds, in level order."""
    answer = _native("records", **_tables())
    return [(str(r["tag"]), int(r["level"]), dict(r["meta"])) for r in answer["records"]]


def fixture_rows(challenge_id: str) -> list[tuple[str, str]]:
    """``(fixture id, role)`` rows.  A replay level states its fixtures as
    packets (its positive is computed from sealed evidence), so they are read
    from the spec; any other level's from its instance file."""
    d = ROOT / "payload" / challenge_id
    packets = getattr(load_spec(challenge_id), "packets", None)
    if packets is not None:
        return [(str(fid), str(role)) for fid, role, _, _ in packets()]
    inst = load_path(d / "instance.json")
    m = load_path(d / "mutation.json")
    if not (isinstance(inst, dict) and isinstance(inst["fixtures"], list) and isinstance(m, dict)):
        raise ValueError(f"FIXTURE_ROWS: {challenge_id} has no fixture list")
    return [(str(f["id"]), str(f["role"])) for f in inst["fixtures"]] + [(str(m["id"]), "mutation")]


def build(ports: LevelEngineOperationPorts, committed: bool) -> dict[str, Any]:
    """Every binding document, computed by the native engine from the read inputs."""
    pins = load_path(current_context().governance_path("PINS.json"))
    checkers = ports.registry("checkers", "v2")["checkers"]
    listed = _native("records", **_tables(), checkers=checkers)["records"]
    checker_sha256: dict[str, str] = {}
    for r in listed:
        if r["checker"] is not None:
            ports.checker(int(r["level"]))
            checker_sha256[str(r["level"])] = str(ports.checker_entry(int(r["level"]))["sha256"])
    rows = {str(r["meta"]["challenge_id"]): fixture_rows(str(r["meta"]["challenge_id"])) for r in listed}
    request: dict[str, Any] = {
        **_tables(), "table_hex": ports.stage_table_bytes().hex(), "pins": pins,
        "active_table": ports.registry("stage_registry", "v2")["table"], "fixture_rows": rows,
        "checkers": checkers, "checker_sha256": checker_sha256}
    if committed:
        request["committed_root"] = str(current_context().current_path("bindings"))
    answer: dict[str, Any] = _native("build", **request)
    return answer


def target(level: int, ports: LevelEngineOperationPorts) -> dict[str, Any]:
    """The binding's ``target``: the installed checker held to the checker of record."""
    checkers = ports.registry("checkers", "v2")["checkers"]
    listed = _native("records", levels={str(level): {}}, tree_replays={}, checkers=checkers)["records"]
    entry = None
    if listed[0]["checker"] is not None:
        ports.checker(level)
        entry = str(ports.checker_entry(level)["sha256"])
    answer: dict[str, Any] = _native("target", checkers=checkers, level=level, checker_sha256=entry)
    return answer


def main(argv: list[str] | None = None, ports: LevelEngineOperationPorts | None = None) -> int:
    if ports is None:
        raise ValueError("LEVEL_ENGINE_PORTS_REQUIRED")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    answer = build(ports, args.check)
    if not args.check:
        for tag, text in answer["bindings"].items():
            write_bytes(current_context().current_path(f"bindings/{tag}.json"), text.encode("ascii"))
        return 0
    for tag in answer["drift"]:
        print(f"BINDING DRIFT (ROW_DIGEST): {str(current_context().current_path(f'bindings/{tag}.json'))}")
    if not answer["drift"]:
        print("BINDINGS OK: row digests recompute at the pinned commit")
    return 1 if answer["drift"] else 0
