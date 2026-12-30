"""Evaluation scoring and reporting (domain). Layer: domain, pure. Owns evaluate() aggregation and the markdown table renderer.

AuthorityEffect: None.
"""
from __future__ import annotations

from collections import Counter, defaultdict



from .evaluate_methods import _eligible_defs
from .evaluate_methods import METHODS, _CANONICAL_METHODS
from .evaluate_records import DEFAULT_TOOLCHAIN, Decl, Edge, POSITIVE


def evaluate(decls: list[Decl], ground_truth: list[Edge],
             verification: list[Edge] | None = None,
             expected_toolchain: str = DEFAULT_TOOLCHAIN,
             expected_environment=None,
             expected_environment_kind=None,
             clock=None) -> dict:
    """`clock` (e.g. `time.perf_counter`, supplied by the entrypoint) times
    each method; without one `wall_s` is None (not measured), never 0."""
    by_name: dict[str, list[Decl]] = defaultdict(list)
    for d in decls:
        by_name[d.name].append(d)
    gt_lefts = sorted({e.left for e in ground_truth})
    # Edges are name-level: a query name matching several identities
    # is ambiguous.  Pick deterministically (lowest identity) and
    # report the ambiguity instead of last-row-wins by input order.
    ambiguous = sorted(n for n in gt_lefts
                       if len({d.identity for d in by_name.get(n, [])}) > 1)
    queries = [sorted(by_name[n], key=lambda d: d.identity)[0]
               for n in gt_lefts if n in by_name]
    positives = {(e.left, e.right) for e in ground_truth if e.evidence in POSITIVE}
    negatives = {(e.left, e.right) for e in ground_truth if e.evidence == "SEPARATED"}
    unresolved_gt = {(e.left, e.right) for e in ground_truth
                     if e.evidence == "UNRESOLVED"}
    eligible = _eligible_defs(decls)
    out: dict = {
        "decls": len(decls),
        "corpora": dict(Counter(d.corpus for d in decls)),
        "eligible_defs": len(eligible),
        "ground_truth_edges": len(ground_truth),
        "positive_bridges": len(positives),
        "separated": len(negatives),
        "unresolved_gt": len(unresolved_gt),
        "queries_total": len(gt_lefts),
        "queries_in_ir": len(queries),
        "ambiguous_query_names": ambiguous,
        "eligible_coverage": (len(queries) / len(gt_lefts)) if gt_lefts else 0.0,
        "expected_toolchain": expected_toolchain,
        "expected_environment": expected_environment,
        "expected_environment_kind": expected_environment_kind,
        # Shape/name/tree methods produce syntactic leads only; a
        # "verified hit" below means a ground-truth positive was
        # among the candidates, not that the method verified it.
        "shape_evidence_class": "syntactic-lead",
        "shape_is_verification": False,
        "methods": {},
    }
    for name in _CANONICAL_METHODS:
        fn = METHODS[name]
        t0 = clock() if clock is not None else None
        r = fn(decls, queries, verification=verification or [],
               expected_toolchain=expected_toolchain,
               expected_environment=expected_environment,
               expected_environment_kind=expected_environment_kind)
        if t0 is not None:
            r.wall_s = clock() - t0
        # Multiplicity counts: distinct same-named candidate
        # identities repeat in the ranked lists and must not
        # collapse into one candidate here.  Hit scoring below is
        # name-level because ground-truth edges carry names only.
        cand_pairs = {(q, c) for q, cs in r.candidates.items() for c in cs}
        top10 = {(q, c) for q, cs in r.candidates.items() for c in cs[:10]}
        false_prom = {p for p in r.promoted if p in negatives or p in unresolved_gt}
        unknown_prom = {p for p in r.promoted
                        if p not in positives and p not in false_prom}
        out["methods"][name] = {
            "candidates_per_query": (sum(len(c) for c in r.candidates.values())
                                     / len(queries)) if queries else 0.0,
            "candidates_total": sum(len(cs)
                                    for cs in r.candidates.values()),
            # Deprecated aliases of ground_truth_hits_*: a hit is a
            # ground-truth positive among candidates, not method
            # verification.  Kept for existing consumers.
            "verified_hits_first10": len(positives & top10),
            "verified_hits_total": len(positives & cand_pairs),
            "missed_known_bridges": len(positives - cand_pairs),
            "missed_in_first10": len(positives - top10),
            "false_promotions": len(false_prom),
            "promoted_total": len(r.promoted),
            "promoted_unknown": len(unknown_prom),
            "unresolved_count": len(unresolved_gt - cand_pairs)
                                + r.flags.get("toolchain_mismatch_not_promoted", 0)
                                + r.flags.get("toolchain_unknown_not_promoted", 0),
            "wall_s": None if r.wall_s is None else round(r.wall_s, 6),
            "storage_bytes": r.index_bytes,
            "flags": dict(r.flags),
            "evidence_levels": dict(r.evidence_levels),
            "candidate_basis": ("recorded-evidence"
                                if name == "recorded-evidence"
                                else "syntactic-lead"),
            "evidence_basis": (
                f"recorded-evidence; {r.promoted_current_replay} "
                f"promoted on current replay, "
                f"{r.promoted_recorded_only} on recorded evidence only"
                if name == "recorded-evidence"
                else "syntactic-lead; not verification"),
            "promoted_recorded_only": r.promoted_recorded_only,
            "promoted_current_replay": r.promoted_current_replay,
            "ground_truth_hits_first10": len(positives & top10),
            "ground_truth_hits_total": len(positives & cand_pairs),
        }
    # Deprecated alias entry: identical scoring under the old name, so
    # existing reports/consumers reading methods["lean-replay"] keep
    # working without the method being scored twice.
    out["methods"]["lean-replay"] = dict(out["methods"]["recorded-evidence"])
    return out


def markdown_table(report: dict) -> str:
    cols = ["candidates_per_query", "ground_truth_hits_first10",
            "missed_known_bridges",
            "false_promotions", "unresolved_count", "wall_s", "storage_bytes"]
    lines = ["| method | " + " | ".join(c.replace("_", " ") for c in cols) + " |",
             "|---|" + "---:|" * len(cols)]
    for name, m in report["methods"].items():
        if name == "lean-replay":  # deprecated alias of recorded-evidence
            continue
        cells = [f"{m[c]:.3f}" if isinstance(m[c], float) else str(m[c]) for c in cols]
        lines.append(f"| {name} | " + " | ".join(cells) + " |")
    return "\n".join(lines)
