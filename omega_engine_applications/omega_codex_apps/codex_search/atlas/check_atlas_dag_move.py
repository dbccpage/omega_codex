"""Compare the DAG records at a base revision with the working tree after the move to atlas/000-ATLAS-DAG.

Checks, each against the base revision:
  1. dag/derivation_dag.json: every field of every node, edge and catalog is equal, except the
     Atlas file paths, which must equal the base path under the declared renames.
  2. dag/v2: the same comparison for every JSON file.
  3. Every moved Atlas file is present, and every line that differs differs only in a path.
  4. The `ana_010_normal_forms` section of atlas_claim_map.yaml rebuilds the ANA-010 DAG and its
     corpus files with no field lost, added or changed.

It does not judge whether any statement is true, or whether v1 and v2 agree with each other (it reports that count).
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from collections import Counter
from pathlib import Path
from typing import Any

import yaml

REPO = Path(__file__).resolve().parents[4]
OLD_HOME = "atlas/documentation/claims_and_dag"
NEW_HOME = "atlas/000-ATLAS-DAG"
ANA = "atlas/ANA-010-NORMAL-FORMS"
SECTION = "ana_010_normal_forms"
NODE_FIELDS = ("bucket", "status_detail", "layer", "title", "code", "statement")
RELATIVE = re.compile(r"(?:\.\./)+[^\s\"'<>)\]|,]*")


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(REPO), *args])


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"FAIL {message}")


def base_files(revision: str, prefix: str) -> dict[str, bytes]:
    """Read every blob under a prefix with one git process."""
    rows = [r.split("\t", 1) for r in git("ls-tree", "-rz", revision, "--", prefix).decode().split("\0") if r]
    request = "".join(row[0].split()[2] + "\n" for row in rows).encode()
    raw = subprocess.run(
        ["git", "-C", str(REPO), "cat-file", "--batch"], input=request, stdout=subprocess.PIPE, check=True
    ).stdout
    out, at = {}, 0
    for _, path in rows:
        end = raw.index(b"\n", at)
        size = int(raw[at:end].split()[2])
        out[path] = raw[end + 1 : end + 1 + size]
        at = end + 1 + size + 1
    return out


def renamer(names: list[str]):
    """The declared path renames: the old home, and the older direct form of the same files."""
    older = re.compile(r"atlas/documentation/(" + "|".join(map(re.escape, sorted(names, key=len, reverse=True))) + r")(?!\w)")
    return lambda text: older.sub(rf"{NEW_HOME}/\1", text.replace(OLD_HOME, NEW_HOME))


def rename_paths(value: Any, rename) -> Any:
    if isinstance(value, dict):
        return {k: rename_paths(v, rename) for k, v in value.items()}
    if isinstance(value, list):
        return [rename_paths(v, rename) for v in value]
    return rename(value) if isinstance(value, str) else value


def edge_key(edge: dict) -> tuple:
    return edge.get("from", edge.get("from_id")), edge.get("to", edge.get("to_id")), edge["kind"], edge.get("note")


def check_graphs(revision: str, rename) -> dict:
    base = json.loads(git("show", f"{revision}:dag/derivation_dag.json"))
    head = json.loads((REPO / "dag/derivation_dag.json").read_bytes())
    for before, after in zip(base["nodes"], head["nodes"], strict=True):
        for key in ("id", *NODE_FIELDS, "holds_on", "defines_terms"):
            require(before.get(key) == after.get(key), f"v1 {before['id']}.{key} changed")
    for key in ("edges", "terms_catalog", "buckets", "lean_inventory", "source_graphs"):
        require(base[key] == head[key], f"v1 {key} changed")
    require(rename_paths(base, rename) == head, "v1 differs by more than the declared path renames")

    before = base_files(revision, "dag/v2/")
    now = {p for p in git("ls-files", "-z", "--", "dag/v2/").decode().split("\0") if p}
    require(set(before) == now, "dag/v2 file set changed")
    changed, nodes, edges = 0, {}, []
    for path, raw in before.items():
        current = (REPO / path).read_bytes()
        if path.endswith(".json") and raw != current:
            changed += 1
            old, new = json.loads(raw), json.loads(current)
            require(rename_paths(old, rename) == new, f"{path} differs by more than path renames")
            for key in ("id", "statement", "statement_sha256", "bucket", "status_detail", "holds_on",
                        "defines_terms", "incoming_edge_ids"):
                require(old.get(key) == new.get(key), f"{path}.{key} changed")
        elif raw != current:
            require(False, f"{path} changed")
        if path.startswith("dag/v2/nodes/"):
            node = json.loads(current)
            nodes[node["id"]] = node
        elif path.startswith("dag/v2/edges/"):
            edges.append(json.loads(current))
    v1 = {n["id"]: n for n in head["nodes"]}
    require(set(v1) == set(nodes), "v1 and v2 node ids differ")
    differ = {k: sum(v1[i].get(k) != nodes[i].get(k) for i in v1) for k in NODE_FIELDS}
    differ["terms"] = sum(
        set(v1[i].get(k) or []) != set(nodes[i].get(k) or []) for i in v1 for k in ("holds_on", "defines_terms")
    )
    left, right = Counter(map(edge_key, head["edges"])), Counter(map(edge_key, edges))
    differ["edges"] = sum(((left - right) + (right - left)).values())
    return {"v1_nodes": len(v1), "v1_edges": len(head["edges"]), "v2_files": len(before),
            "v2_files_with_renamed_paths": changed, "v1_v2_disagreements_already_in_base": differ}


def check_moved_files(revision: str, rename) -> dict:
    exempt = {"atlas_claim_map.yaml", "test_fixture.sh", "update_references.py"}
    appended = {"atlas.md", "atlas_claim_ledger.md", "atlas_change_log.md"}
    result: Counter = Counter()
    for path, raw in base_files(revision, OLD_HOME + "/").items():
        name = path[len(OLD_HOME) + 1 :]
        current = (REPO / NEW_HOME / name).read_bytes()
        if raw == current:
            result["byte_identical"] += 1
            continue
        if name in exempt:
            result["edited_elsewhere_checked"] += 1
            continue
        cut = '<a id="ana-010-normal-forms'
        old, new = raw.decode(), current.decode()
        if name in appended:
            old, new = old.split(cut)[0], new.split(cut)[0]

        def plain(text: str) -> list[str]:
            return RELATIVE.sub(lambda m: "<REL>" + m.group(0).rsplit("../", 1)[1], text).split("\n")

        for number, (a, b) in enumerate(zip(plain(rename(old)), plain(new), strict=True), 1):
            require(a == b, f"{name}:{number} differs by more than a path")
        result["paths_only"] += 1
    require(not (REPO / "atlas/documentation").exists(), "atlas/documentation still exists")
    return dict(result)


def ana_sources(read) -> tuple[dict, dict]:
    root = json.loads(read(f"{ANA}/dag/derivation_dag.json"))
    return root, {p: json.loads(read(f"{ANA}/{p}")) for p in root["corpus_nodes"]}


def section_from_sources(root: dict, corpus: dict) -> dict:
    nodes = [{**n, "source_file": "dag/derivation_dag.json"} for n in root["nodes"]]
    nodes += [{**n, "source_file": p} for p, part in corpus.items() for n in part["nodes"]]
    graph = {k: v for k, v in root.items() if k not in ("nodes", "edges", "corpus_nodes")}
    return {
        "graph": graph,
        "corpus_nodes": [{"path": p, **{k: v for k, v in part.items() if k != "nodes"}} for p, part in corpus.items()],
        "nodes": nodes,
        "edges": root["edges"],
    }


def sources_from_section(section: dict) -> tuple[dict, dict]:
    def nodes(path: str) -> list[dict]:
        return [{k: v for k, v in n.items() if k != "source_file"} for n in section["nodes"] if n["source_file"] == path]

    root = {**section["graph"], "corpus_nodes": [c["path"] for c in section["corpus_nodes"]],
            "nodes": nodes("dag/derivation_dag.json"), "edges": section["edges"]}
    corpus = {c["path"]: {**{k: v for k, v in c.items() if k != "path"}, "nodes": nodes(c["path"])}
              for c in section["corpus_nodes"]}
    return root, corpus


def check_ana_010(revision: str) -> dict:
    text = (REPO / NEW_HOME / "atlas_claim_map.yaml").read_text(encoding="utf-8")
    marker = f"\n{SECTION}:\n"
    require(text.count(marker) == 1, f"{SECTION} section missing or repeated")
    base = git("show", f"{revision}:{OLD_HOME}/atlas_claim_map.yaml").decode()
    require(text.startswith(base), "the existing claim map was changed, not only appended to")
    section = yaml.load(text[text.index(marker) :], Loader=yaml.CSafeLoader)[SECTION]
    root, corpus = ana_sources(lambda p: git("show", f"{revision}:{p}"))
    got_root, got_corpus = sources_from_section(section)
    require(got_root == root, "ANA-010 root DAG does not rebuild from the claim map")
    require(got_corpus == corpus, "ANA-010 corpus does not rebuild from the claim map")
    ids = [n["id"] for n in section["nodes"]]
    require(len(ids) == len(set(ids)), "duplicate ANA-010 node id")
    status = dict(sorted(Counter(n["status"] for n in section["nodes"]).items()))
    require(status == root["counts"], "ANA-010 status counts differ")
    for node in section["nodes"]:
        require(all(d in ids for d in node.get("depends_on") or []), f"dangling dependency at {node['id']}")
    ledger = (REPO / NEW_HOME / "atlas_claim_ledger.md").read_text(encoding="utf-8").split('<a id="ana-010-normal-forms-claims">')[1]
    rows = dict(re.findall(r"^\| `([^`]+)` \| `([A-Z_]+)` \| ", ledger, re.M))
    require(all(rows.get(n["id"]) == n["status"] for n in section["nodes"]), "ledger row missing or with another status")
    main = {n["id"] for n in json.loads((REPO / "dag/derivation_dag.json").read_bytes())["nodes"]}
    cited = {i for n in section["nodes"] for i in n.get("main_dag_ids") or []}
    require(cited <= main, "ANA-010 cites a main DAG id that does not exist")
    return {"nodes": len(ids), "edges": len(section["edges"]),
            "depends_on": sum(len(n.get("depends_on") or []) for n in section["nodes"]),
            "status": status, "main_dag_ids_cited": len(cited)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", required=True, help="Revision before the move")
    revision = git("rev-parse", "--verify", f"{parser.parse_args().base}^{{commit}}").decode().strip()
    names = [p[len(OLD_HOME) + 1 :] for p in git("ls-tree", "-r", "--name-only", revision, "--", OLD_HOME + "/").decode().splitlines()]
    rename = renamer(names)
    report = {"base": revision, "graphs": check_graphs(revision, rename),
              "moved_files": check_moved_files(revision, rename), "ana_010": check_ana_010(revision)}
    print(json.dumps(report, indent=2))
    print("PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
