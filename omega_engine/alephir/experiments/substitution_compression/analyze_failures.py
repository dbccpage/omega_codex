"""Smallest-failure analysis for the substitution candidate.

AuthorityEffect: None. Post-hoc analysis over the archives the
benchmark already produced: for every held-out record, compare the
candidate's per-declaration bytes against the DAG archive's
per-declaration bytes (dictionary costs are archive-level and are
reported in the ledger, not smeared into per-record numbers). The
smallest records where the candidate loses are the smallest failures;
families are ranked by their aggregate candidate/DAG ratio so the
worst family is named, not hidden.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1]))

from aleph_ir.infrastructure.production import canon_record, dumps  # noqa: E402
import subst  # noqa: E402


def main():
    results = HERE / "results"
    corpus = HERE / "corpus"
    split = json.loads((corpus / "split_manifest.json").read_text())
    heldout = [canon_record(json.loads(line)) for line in
               (corpus / "reference.jsonl").read_text().splitlines()
               if line.strip()
               and split["modules"][json.loads(line)["module"]]["split"]
               == "heldout"]
    candidate = json.loads((results / "archive_heldout.json").read_text())
    reference = [canon_record(json.loads(line)) for line in
                 (results / "reference_heldout.jsonl").read_text()
                 .splitlines() if line.strip()]
    assert [r["name"] for r in reference] == [r["name"] for r in heldout]
    baselines = subst.baseline_archives(heldout)
    dag_decls = baselines["dag"]["declarations"]
    rows = []
    families = {}
    for index, record in enumerate(heldout):
        cand_bytes = len(dumps(candidate["declarations"][index])
                         .encode("utf-8"))
        dag_bytes = len(dumps(dag_decls[index]).encode("utf-8"))
        fam = split["modules"][record["module"]]["family"]
        agg = families.setdefault(fam, {"records": 0, "candidate": 0,
                                        "dag": 0})
        agg["records"] += 1
        agg["candidate"] += cand_bytes
        agg["dag"] += dag_bytes
        rows.append({"index": index, "name": record["name"],
                     "module": record["module"], "family": fam,
                     "candidate_bytes": cand_bytes, "dag_bytes": dag_bytes,
                     "delta": cand_bytes - dag_bytes})
    losses = sorted((r for r in rows if r["delta"] > 0),
                    key=lambda r: (r["candidate_bytes"], r["name"]))
    wins = [r for r in rows if r["delta"] < 0]
    for fam, agg in families.items():
        agg["ratio"] = agg["candidate"] / max(1, agg["dag"])
    report = {"schema": "aleph_ir.subst-failures/v1",
              "authority_effect": "None",
              "heldout_records": len(rows),
              "records_where_candidate_loses_to_dag": len(losses),
              "records_where_candidate_beats_dag": len(wins),
              "smallest_failures": losses[:10],
              "families": families,
              "worst_family": max(
                  families, key=lambda f: families[f]["ratio"]),
              "best_family": min(
                  families, key=lambda f: families[f]["ratio"])}
    out = results / "failures.json"
    out.write_text(dumps(report) + "\n", encoding="utf-8")
    print(dumps({"losses": len(losses), "wins": len(wins),
                 "worst_family": report["worst_family"],
                 "smallest": losses[0] if losses else None}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
