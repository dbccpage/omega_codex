#!/usr/bin/env python3
"""Rewrite the stated counts in dag/derivation_dag.json and dag/README.md from the DAG itself.

tests/test_dag_scope_counts.py recomputes nodes, buckets, edges, modules and theorems from
the JSON and fails when a stated figure differs. After adding nodes, run this script to
update the bucket counts, the figures in claim_hygiene_scope and the summary lines of the
README, using the same patterns the test reads. Text other than the figures is unchanged.
Standard library only.

Usage: python scripts/refresh_dag_counts.py
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests"))
from test_dag_scope_counts import _facts  # noqa: E402

DAG_PATH = ROOT / "dag" / "derivation_dag.json"
README = ROOT / "dag" / "README.md"


def sub(text, pattern, values):
    """Replace the numeric groups of the first match of pattern with values, in order."""
    m = re.search(pattern, text)
    if m is None:
        raise SystemExit(f"pattern not found: {pattern}")
    out, last = [], m.start()
    for i, v in enumerate(values, start=1):
        out.append(text[last:m.start(i)])
        out.append(str(v))
        last = m.end(i)
    return text[:m.start()] + "".join(out) + text[last:]


def main():
    dag, f = _facts()
    for name, key in (("DERIVED", "derived"), ("OWED", "owed"), ("IMAGINED", "imagined")):
        dag["buckets"][name]["count"] = f[key]
    s = dag["claim_hygiene_scope"]
    s["supports"] = sub(s["supports"], r"separating (\d+) derived results \(checked by (\d+) constructive "
                        r"Lean 4\.33\.0 theorems across (\d+) modules", [f["derived"], f["theorems"], f["modules"]])
    s["supports"] = sub(s["supports"], r"(\d+) explicit admissions and open bridge obligations, and (\d+) planned",
                        [f["owed"], f["imagined"]])
    s["does_not_support"] = sub(s["does_not_support"], r"the (\d+) open proof obligations", [f["open"]])
    s["narrowest_defensible_claim"] = sub(
        s["narrowest_defensible_claim"],
        r"(\d+)-node derivation DAG is explicitly typed as DERIVED \((\d+)\), OWED \((\d+)\), "
        r"or IMAGINED \((\d+)\), all (\d+) theorems across (\d+) Lean modules",
        [f["nodes"], f["derived"], f["owed"], f["imagined"], f["theorems"], f["modules"]])
    DAG_PATH.write_bytes((json.dumps(dag, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))

    r = README.read_text(encoding="utf-8")
    r = sub(r, r"`DERIVED` \((\d+) nodes: (\d+) `DER-\*` and (\d+) `TFQ-\*`\)", [f["derived"], f["der"], f["tfq"]])
    r = sub(r, r"`lean4/`, (\d+) theorems across (\d+) modules with SHA-256", [f["theorems"], f["modules"]])
    r = sub(r, r": (\d+) nodes \((\d+) `DERIVED`, (\d+) `OWED`, (\d+) `IMAGINED`\), (\d+) edges "
               r"\((\d+) `requires_admission`\), and a `lean_inventory` of (\d+) modules with (\d+) theorems",
            [f["nodes"], f["derived"], f["owed"], f["imagined"], f["edges"], f["admission_edges"],
             f["modules"], f["theorems"]])
    r = sub(r, r"all (\d+) nodes and (\d+) directed edges \((\d+) `requires_admission` edges\)",
            [f["nodes"], f["edges"], f["admission_edges"]])
    r = sub(r, r"across all (\d+) Lean modules \(`(\d+)` total theorems\)", [f["modules"], f["theorems"]])
    README.write_text(r, encoding="utf-8", newline="\n")
    print(json.dumps({k: v for k, v in f.items() if k != "conditional"}))


if __name__ == "__main__":
    main()
