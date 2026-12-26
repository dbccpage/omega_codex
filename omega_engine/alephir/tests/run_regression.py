#!/usr/bin/env python3
"""Pilot-evidence regression pack (MUSE-IR-001 slice 5). AuthorityEffect: None.

Checks the frozen pilot evidence TSVs locally and, when a baseline run
exists, compares reproduced numbers against them.  Every check reports
PASS / FAIL / SKIP-with-reason; exit code is 1 iff any check FAILs.

Strict mode (MUSE-IR-002 slice D): ``--strict`` or
``ALEPH_REGRESSION_STRICT=1`` turns every missing-evidence SKIP into a
FAIL, so absent pilot/baseline evidence exits nonzero instead of
skipping to success.  ``tests/reproduction_manifest.json`` pins the
expected raw-byte sha256 of every pilot/baseline artifact; present
artifacts are digest-checked in both modes, and reproduced TSVs are
compared to pilot evidence as raw bytes (the byte-identical claim),
not as parsed rows.

Pilot evidence location: $ALEPH_PILOT_DIR, else omega_engine_one_aleph_ir/pilot/evidence.
Baseline run location:  $ALEPH_BASELINE_RUN, else
~/workspace/aleph_ir/work/baseline/run (decl.jsonl + reproduced TSVs).

Frozen expectations (Aleph_IR_NF.md section 1 / section 3):
  results.tsv     29 pairs, 12 RFL / 17 UNRESOLVED, 5 same-body
  adjudicated.tsv 29 pairs; final classes 5 same-body RFL / 7 diff-body RFL /
                  1 IFF / 1 SEPARATED / 15 UNRESOLVED
  laws.tsv        42 hits: 18 classifier / 15 round_trip /
                  7 readout_invariance / 1 idempotence / 1 binary_transport
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from aleph_ir.evaluate import evaluate, load_edges, load_ir, markdown_table  # noqa: E402

RESULTS: list[tuple[str, str, str]] = []
STRICT = False
DEFAULT_MANIFEST = Path(__file__).resolve().parent / "reproduction_manifest.json"


def check(name: str, ok: bool | None, detail: str = "") -> None:
    if ok is None and STRICT:
        # Strict: required evidence missing is a failure, not a skip.
        status = "FAIL"
        detail = (detail + " " if detail else "") + \
            "[strict: required evidence missing]"
    else:
        status = "SKIP" if ok is None else ("PASS" if ok else "FAIL")
    RESULTS.append((status, name, detail))
    print(f"{status} {name}" + (f" -- {detail}" if detail else ""))


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_manifest(manifest_path: Path, pilot: Path, baseline: Path) -> None:
    """Pin-check every manifest artifact's raw bytes (digest + size)."""
    if not manifest_path.exists():
        check("reproduction manifest present", None, f"missing at {manifest_path}")
        return
    try:
        manifest = json.loads(manifest_path.read_text())
        artifacts = manifest["artifacts"]
    except Exception as exc:  # malformed manifest is a failure, not a skip
        check("reproduction manifest parses", False, f"{manifest_path}: {exc}")
        return
    check("reproduction manifest parses", True,
          f"{manifest_path} ({len(artifacts)} artifacts, "
          f"schema_version={manifest.get('schema_version')})")
    dirs = {"pilot": pilot, "baseline": baseline}
    for art in artifacts:
        name = f"manifest {art.get('dir')}/{art.get('name')} sha256"
        base = dirs.get(art.get("dir"))
        path = (base / art["name"]) if base else None
        if path is None or not path.exists():
            check(name, None, f"missing at {path} "
                              f"(expected sha256 {art.get('sha256')}, "
                              f"status {art.get('status')})")
            continue
        data = path.read_bytes()
        digest = sha256_bytes(data)
        ok = digest == art.get("sha256") and len(data) == art.get("bytes")
        check(name, ok, f"{path} sha256={digest} bytes={len(data)}"
                        + ("" if ok else
                           f" expected sha256={art.get('sha256')} "
                           f"bytes={art.get('bytes')}"))


def read_tsv(path: Path) -> list[dict]:
    lines = [l for l in path.read_text().splitlines() if l.strip()]
    header = lines[0].split("\t")
    return [dict(zip(header, l.split("\t"))) for l in lines[1:]]


def main(argv=None) -> int:
    global STRICT
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--strict", action="store_true",
                    help="fail nonzero when required pilot/baseline "
                         "evidence is missing (default: SKIP-with-reason)")
    ap.add_argument("--manifest", default=str(DEFAULT_MANIFEST),
                    help="pinned reproduction manifest JSON")
    args = ap.parse_args(argv)
    STRICT = args.strict or os.environ.get(
        "ALEPH_REGRESSION_STRICT", "").lower() in ("1", "true", "yes")
    RESULTS.clear()
    if STRICT:
        print("STRICT mode: missing required evidence FAILs")

    pilot = Path(os.environ.get(
        "ALEPH_PILOT_DIR",
        Path(__file__).resolve().parent.parent / "pilot" / "evidence"))
    baseline = Path(os.environ.get(
        "ALEPH_BASELINE_RUN",
        Path.home() / "workspace/aleph_ir/work/baseline/run"))

    results_p, adj_p, laws_p = (pilot / "results.tsv", pilot / "adjudicated.tsv",
                                pilot / "laws.tsv")
    for p in (results_p, adj_p, laws_p):
        check(f"pilot file present: {p.name}", p.exists() or None,
              str(p) if p.exists() else f"missing at {p}")
    check_manifest(Path(args.manifest), pilot, baseline)
    if not all(p.exists() for p in (results_p, adj_p, laws_p)):
        return finish()

    results, adjudicated, laws = (read_tsv(results_p), read_tsv(adj_p),
                                  read_tsv(laws_p))

    check("results.tsv pair count = 29", len(results) == 29, f"got {len(results)}")
    rc = Counter(r["check"] for r in results)
    check("results.tsv checks 12 RFL / 17 UNRESOLVED",
          rc == {"RFL": 12, "UNRESOLVED": 17}, f"got {dict(rc)}")
    same_body = sum(r["same_body"] == "True" for r in results)
    check("results.tsv same-body count = 5", same_body == 5, f"got {same_body}")

    check("adjudicated.tsv pair count = 29", len(adjudicated) == 29,
          f"got {len(adjudicated)}")
    ac = Counter(r["evidence"] for r in adjudicated)
    check("adjudicated evidence 12 RFL / 1 IFF / 1 SEPARATED / 15 UNRESOLVED",
          ac == {"RFL": 12, "IFF": 1, "SEPARATED": 1, "UNRESOLVED": 15},
          f"got {dict(ac)}")

    # Final classes 5/7/1/1/15: split RFL by same_body from results.tsv.
    body_by_pair = {(r["Aleph"], r["Math"]): r["same_body"] == "True"
                    for r in results}
    pairs_match = {(r["Aleph"], r["Math"]) for r in adjudicated} == set(body_by_pair)
    check("adjudicated pairs == results pairs", pairs_match)
    classes = Counter()
    for r in adjudicated:
        if r["evidence"] == "RFL":
            classes["same_body_rfl" if body_by_pair[(r["Aleph"], r["Math"])]
                    else "diff_body_rfl"] += 1
        else:
            classes[r["evidence"].lower()] += 1
    expected = {"same_body_rfl": 5, "diff_body_rfl": 7, "iff": 1,
                "separated": 1, "unresolved": 15}
    check("final classes 5/7/1/1/15", classes == expected,
          f"got {dict(classes)}")

    check("laws.tsv hit count = 42", len(laws) == 42, f"got {len(laws)}")
    lc = Counter(r["role"] for r in laws)
    check("laws roles 18/15/7/1/1",
          lc == {"classifier": 18, "round_trip": 15, "readout_invariance": 7,
                 "idempotence": 1, "binary_transport": 1},
          f"got {dict(lc)}")

    # Baseline reproduction, when slice 1 outputs exist.
    decl = baseline / "decl.jsonl"
    if not decl.exists():
        check("baseline decl.jsonl method comparison", None,
              f"no baseline run at {baseline}; pilot methods not reproduced, "
              "synthetic harness numbers only (see evaluate --synthetic)")
    else:
        decls = load_ir(decl)
        kinds = Counter(d.kind for d in decls)
        check("baseline decl.jsonl non-empty", len(decls) > 0,
              f"{len(decls)} rows, kinds {dict(kinds)}")
        gt = load_edges(adj_p)
        # Pilot verification evidence was recorded under Lean 4.33.0; the
        # current expected toolchain is 4.35.0, so replay must flag it.
        ver = load_edges(results_p, toolchain="4.33.0")
        report = evaluate(decls, gt, ver, expected_toolchain="4.35.0")
        print(markdown_table(report))
        check("pilot eligible coverage = 1.0 (all GT queries in IR)",
              report["eligible_coverage"] == 1.0,
              f"{report['queries_in_ir']}/{report['queries_total']}")
        tree = report["methods"]["normalized-tree"]
        check("normalized-tree finds the 5 same-body bridges",
              tree["verified_hits_first10"] == 5,
              f"got {tree['verified_hits_first10']}")
        replay = report["methods"]["lean-replay"]
        check("lean-replay promotes nothing on 4.33.0 records vs 4.35.0 check",
              replay["promoted_total"] == 0
              and replay["flags"].get("toolchain_mismatch_not_promoted", 0) > 0,
              f"promoted={replay['promoted_total']} flags={replay['flags']}")
        for name in ("results.tsv", "adjudicated.tsv", "laws.tsv"):
            reproduced = baseline / name
            if not reproduced.exists():
                check(f"baseline reproduced {name}", None,
                      f"not present in {baseline}")
            else:
                # Raw-byte comparison: the claim is byte-identical
                # reproduction, which parsed-row equality cannot establish
                # (whitespace/ordering/encoding differences would pass).
                repro_bytes = reproduced.read_bytes()
                pilot_bytes = (pilot / name).read_bytes()
                same = repro_bytes == pilot_bytes
                check(f"baseline reproduced {name} byte-identical to pilot",
                      same,
                      f"sha256 reproduced={sha256_bytes(repro_bytes)} "
                      f"pilot={sha256_bytes(pilot_bytes)} "
                      f"bytes={len(repro_bytes)}/{len(pilot_bytes)}")

    return finish()


def finish() -> int:
    counts = Counter(s for s, _, _ in RESULTS)
    print(f"SUMMARY pass={counts['PASS']} fail={counts['FAIL']} "
          f"skip={counts['SKIP']}")
    return 1 if counts["FAIL"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
