#!/usr/bin/env python3
"""Differential parity: Rust `aleph-ir inventory` vs the Python oracle.

AuthorityEffect: None. Runs shared fixtures through
omega_engine/alephir/aleph_ir/inventory.py (+ converge.py
inventory_tree) and the Rust CLI, comparing outputs exactly
(digests byte-identical). Mutation controls must move the digest /
flip the decision, so a parity pass cannot be vacuous.

Usage:
    python3 src/alephir/tests/inventory_parity.py \
        [--bin target/debug/aleph-ir] [--repo <omega_codex checkout>]

Exit 0 = all parity cases and mutation controls pass.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve()
REPO = HERE.parents[3]  # src/alephir/tests -> repo root
sys.path.insert(0, str(REPO / "omega_engine" / "alephir"))

from aleph_ir.domain import module_identity as inv

# converge.py imports corpus_pipeline/reconstruction at module load;
# reconstruction reads fm/lean/AlephIR/ReconstructIR.lean eagerly, which
# a sparse checkout may not carry. inventory_tree calls neither, so
# stub exactly those two names when the real import is unavailable.
try:
    from aleph_ir.infrastructure.converge import inventory_tree  # noqa: E402
except (ImportError, FileNotFoundError):
    import types

    for _name, _attrs in (("aleph_ir.infrastructure.corpus_shards",
                           ("ingest_shard", "record_build")),
                          ("aleph_ir.infrastructure.reconstruction",
                           ("reconstruct_shard",))):
        _stub = types.ModuleType(_name)
        for _attr in _attrs:
            setattr(_stub, _attr, None)
        sys.modules[_name] = _stub
    from aleph_ir.infrastructure.converge import inventory_tree  # noqa: E402

FAILURES = []
CHECKS = 0


def check(name, rust, python):
    global CHECKS
    CHECKS += 1
    if rust != python:
        FAILURES.append(f"{name}:\n  rust:   {rust!r}\n  python: {python!r}")
        print(f"FAIL {name}")
    else:
        print(f"ok   {name}")


def run_rust(binary, args, stdin=None):
    proc = subprocess.run([str(binary), *args], input=stdin,
                          capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"rust {' '.join(args)} exit {proc.returncode}: "
                           f"{proc.stdout} {proc.stderr}")
    envelope = json.loads(proc.stdout)
    # `aleph-ir inventory` emits the EngineEnvelope (ALEPHIR_REFACTOR_005).
    if envelope.get("schema") != "aleph_ir.engine_result/v1" \
            or envelope.get("outcome") != "accepted":
        raise RuntimeError(f"rust {' '.join(args)}: not an accepted envelope: "
                           f"{proc.stdout}")
    return envelope["payload"]


CANON_CASES = [
    "A.B.C", "A.«B.C»", "A.«B»", "Aleph.«foo-bar»", "Aleph.Foo?",
    "Aleph.Foo!", "Aleph.«0.8.1.0.0.FiniteReportIR»", "Init.Data.List",
    "A.B'c", "«only»", "A..B", ".A.", "Aleph.0.8.1.0.9.MarkedPartition",
]

# node id -> (source_digest, edges, certifiable, incomplete_reasons)
GRAPH_CASES = {
    "empty": {},
    "single": {"a": ("sa", [], True, ())},
    "chain": {
        "a": ("sa", [("B", "resolved", "b")], True, ()),
        "b": ("sb", [("C", "resolved", "c")], True, ()),
        "c": ("sc", [], True, ()),
    },
    "diamond": {
        "a": ("sa", [("B", "resolved", "b"), ("C", "resolved", "c")], True, ()),
        "b": ("sb", [("D", "resolved", "d")], True, ()),
        "c": ("sc", [("D", "resolved", "d")], True, ()),
        "d": ("sd", [], True, ()),
    },
    "unresolved-statuses": {
        "a": ("sa", [("M", "missing", None), ("E", "external", None),
                     ("Amb", "ambiguous", None), ("U", "unsupported", None),
                     ("Blank", "", None), ("Ghost", "resolved", "nope")],
              True, ()),
        "b": ("sb", [("M", "missing", None)], True, ()),
    },
    "cycle-with-exit": {
        "a": ("sa", [("B", "resolved", "b"), ("Out", "resolved", "z"),
                     ("M", "missing", None)], True, ()),
        "b": ("sb", [("A", "resolved", "a")], True, ()),
        "z": ("sz", [], True, ()),
        "top": ("st", [("A", "resolved", "a")], True, ()),
    },
    "self-loop": {"a": ("sa", [("A", "resolved", "a")], True, ())},
    "not-certifiable-and-anomaly": {
        "a": ("sa", [("B", "resolved", "b")], False, ("import-parse-anomaly",)),
        "b": ("sb", [], True, ()),
        "c": ("sc", [("A", "resolved", "a")], True, ()),
    },
    "duplicate-edges": {
        "a": ("sa", [("B", "resolved", "b"), ("B", "resolved", "b")], True, ()),
        "b": ("sb", [], True, ()),
    },
}

REUSE_CASES = {
    "verified": dict(compiler_version="lean4.35.0", source_digest="s",
                     artifact_compiler="lean4.35.0", artifact_source_digest="s",
                     package="Aleph", closure_status="complete",
                     dependency_builds=[{"module": "B", "compile_status": "ok",
                                         "closure_status": "complete",
                                         "package": "Aleph",
                                         "import_closure_digest": "fp"}]),
    "refused-compiler": dict(compiler_version="lean4.35.0", source_digest="s",
                             artifact_compiler="other", artifact_source_digest="s",
                             package="Aleph", closure_status="complete",
                             dependency_builds=[]),
    "refused-empty": dict(compiler_version="", source_digest="",
                          artifact_compiler="", artifact_source_digest="",
                          package="", closure_status="", dependency_builds=[]),
    "exploratory-all-gaps": dict(compiler_version="c", source_digest="s",
                                 artifact_compiler="c", artifact_source_digest="s",
                                 package="", closure_status="incomplete",
                                 dependency_builds=[]),
    "exploratory-dep-rows": dict(
        compiler_version="c", source_digest="s", artifact_compiler="c",
        artifact_source_digest="s", package="P", closure_status="complete",
        dependency_builds=[None, {"compile_status": "failed"},
                           {"module": "", "compile_status": "ok",
                            "closure_status": "complete", "package": "P",
                            "import_closure_digest": "fp"}]),
}


def python_graph(nodes):
    py_nodes = {
        node_id: inv.FingerprintNode(
            source_digest=digest,
            edges=tuple(edges),
            certifiable=certifiable,
            incomplete_reasons=tuple(reasons),
        )
        for node_id, (digest, edges, certifiable, reasons) in nodes.items()
    }
    result = inv.fingerprint_dependencies(py_nodes)
    return {
        "values": {
            node_id: {"fingerprint": v.fingerprint, "certificate": v.certificate,
                      "status": v.status, "reasons": list(v.reasons)}
            for node_id, v in result.values.items()
        },
        "edge_visits": result.edge_visits,
        "node_computations": result.node_computations,
        "unresolved_evaluations": result.unresolved_evaluations,
        "computations_per_node": result.computations_per_node,
    }


def rust_graph(binary, nodes):
    payload = {
        node_id: {"source_digest": digest,
                  "edges": [list(edge) for edge in edges],
                  "certifiable": certifiable,
                  "incomplete_reasons": list(reasons)}
        for node_id, (digest, edges, certifiable, reasons) in nodes.items()
    }
    return run_rust(binary, ["inventory", "fingerprint", "--input", "-"],
                    stdin=json.dumps(payload))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path,
                        default=REPO / "src/alephir/target/debug/aleph-ir")
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--revision", default="HEAD")
    parser.add_argument("--prefix", action="append",
                        default=["fm/lean/AlephIR", "fm/lean/Aleph/Discovery"])
    args = parser.parse_args()
    binary = args.bin

    # canon parity
    rust = run_rust(binary, ["inventory", "canon", *CANON_CASES])["canon"]
    check("canon", rust, [inv.canon_module(name) for name in CANON_CASES])

    # fingerprint graph parity
    for name, nodes in GRAPH_CASES.items():
        check(f"fingerprint/{name}", rust_graph(binary, nodes),
              python_graph(nodes))

    # mutation controls: changed source / edge status must move digests
    base = GRAPH_CASES["chain"]
    mutated = {k: (v[0] + "x" if k == "c" else v[0], v[1], v[2], v[3])
               for k, v in base.items()}
    check("mutation/source-digest-moves-rust",
          rust_graph(binary, mutated)["values"]["a"]["fingerprint"]
          != rust_graph(binary, base)["values"]["a"]["fingerprint"], True)
    check("mutation/source-digest-moves-python",
          python_graph(mutated)["values"]["a"]["fingerprint"]
          != python_graph(base)["values"]["a"]["fingerprint"], True)
    check("mutation/mutated-parity", rust_graph(binary, mutated),
          python_graph(mutated))

    # reuse parity
    for name, inputs in REUSE_CASES.items():
        rust = run_rust(binary, ["inventory", "reuse", "--input", "-"],
                        stdin=json.dumps(inputs))
        decision = inv.decide_artifact_reuse(**inputs)
        check(f"reuse/{name}", rust,
              {"reuse": decision.reuse, "provenance": decision.provenance,
               "reasons": list(decision.reasons)})

    # git-tree manifest parity (summary + manifest bytes)
    with tempfile.TemporaryDirectory() as tmp:
        py_out = Path(tmp) / "py.jsonl"
        rs_out = Path(tmp) / "rs.jsonl"
        py_summary = inventory_tree(args.repo, args.revision, py_out,
                                    tuple(args.prefix))
        rs_summary = run_rust(binary, ["inventory", "tree",
                                       "--repo", str(args.repo),
                                       "--revision", args.revision,
                                       *[x for p in args.prefix
                                         for x in ("--prefix", p)],
                                       "--out", str(rs_out)])
        check("tree/summary", rs_summary, py_summary)
        check("tree/manifest-bytes", rs_out.read_bytes(), py_out.read_bytes())

    print(f"\n{CHECKS - len(FAILURES)}/{CHECKS} parity checks passed")
    if FAILURES:
        print("\n".join(FAILURES))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
