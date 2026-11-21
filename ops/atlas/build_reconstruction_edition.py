"""Bind the later native and TFQM graphs to the Atlas without moving its claim references.

Run with --root pointing to a Git clone containing --revision. The source
tree stays read-only. The claim map and its source line numbers keep their
original revision. Changes to the spine, terms, or linked IDs require review.
"""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess


PAGE = Path(__file__).resolve().parents[2] / "atlas/reconstruction_map.html"


def embedded(html, key):
    match = re.search(r'<script type="application/octet-stream" id="' + key + r'">([^<]+)</script>', html)
    if not match:
        raise ValueError(f"Missing {key} in Atlas page")
    return json.loads(gzip.decompress(base64.b64decode(match[1], validate=True)))


def read_edition(html):
    data = embedded(html, "snapshot")
    edition = embedded(html, "edition")
    if edition["claim_revision"] != data["revision"]:
        raise ValueError("Edition was built for a different claim map")
    data["nodes"].update(edition["nodes"])
    for index, edge in edition.get("discharged_edges", []):
        data["edges"][index] = edge
    data["edges"].extend(edition["edges"])
    data["dag_revision"] = edition["revision"]
    data["tfqm"] = edition["tfqm"]
    return data


def git_read(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def discharge_edits(edges, current, nodes, verified_owner):
    if len(current) < len(edges):
        raise ValueError("Review removed historical edges before refreshing")
    discharged_edges = []
    for index, (old, new) in enumerate(zip(edges, current)):
        if old == new:
            continue
        # Preserve the endpoints when a proposed or partial result gains a discharge receipt.
        same_pair = (old["from"], old["to"]) == (new["from"], new["to"])
        if not (same_pair and old["kind"] in ("motivates_bridge", "extends_to") and new["kind"] == "extends_to"
                and verified_owner(nodes[new["from"]])
                and nodes[new["to"]]["status_detail"] == "DISCHARGED_PROOF_OBLIGATION"):
            raise ValueError(f"Review changed historical edge {old['from']} → {old['to']}")
        discharged_edges.append((index, new))
    if any(e[k] not in nodes for e in current for k in ("from", "to")):
        raise ValueError("Unknown native edge endpoint")
    return discharged_edges


def has_receipt(node, inventory, read):
    artifacts = node.get("artifacts", {})
    module = inventory.get(artifacts.get("lean_module"))
    names = artifacts.get("lean_theorems", [])
    if (node["bucket"] != "DERIVED" or not names or not module
            or artifacts.get("receipt_json") != module["receipt"]
            or artifacts.get("lean_file") != module["source"]):
        return False
    receipt = json.loads(read(module["receipt"]))
    return (receipt.get("verified") is True and receipt.get("source") == module["source"]
            and receipt.get("source_sha256") == hashlib.sha256(read(module["source"])).hexdigest()
            and all(name in receipt.get("dependencies", {}) for name in names))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--revision", help="Git commit to publish; defaults to the current map edition")
    args = parser.parse_args()
    html = PAGE.read_text(encoding="utf-8")
    base = embedded(html, "snapshot")
    ref = args.revision or embedded(html, "edition")["revision"]
    rev = git_read(args.root, "rev-parse", "--verify", ref+"^{commit}").decode().strip()
    raw = git_read(args.root, "show", rev+":dag/derivation_dag.json")
    dag = json.loads(raw)
    spine = json.loads(git_read(args.root, "show", rev+":dag/codex_spine.json"))
    nodes = {n["id"]: n for n in dag["nodes"]}
    if len(nodes) != len(dag["nodes"]) or not base["nodes"].keys() <= nodes.keys():
        raise ValueError("Review removed or duplicate native nodes")
    if spine != base["spine"] or dag["terms_catalog"] != base["terms"]:
        raise ValueError("Review the spine and term suppliers before refreshing")
    for key, old in base["nodes"].items():
        if any(old[k] != nodes[key][k] for k in ("title", "code")):
            raise ValueError(f"Review the historical claim mapping at {key}")
    edges = base["edges"]
    inventory = {entry["module"]: entry for entry in dag["lean_inventory"]}
    def verified_owner(node):
        return has_receipt(node, inventory, lambda path: git_read(args.root, "show", rev+":"+path))
    discharged_edges = discharge_edits(edges, dag["edges"], nodes, verified_owner)
    source = dag["source_graphs"]["tfqm"]
    graph = source["graph"]
    ids = {n["id"] for n in graph["nodes"]}
    if len(ids) != len(graph["nodes"]) or any((set(r["inputs"]) | {r["output"]}) - ids for r in graph["routes"]):
        raise ValueError("Invalid TFQM route or repeated node")
    changed = {k: n for k,n in nodes.items() if n != base["nodes"].get(k)}
    edition = dict(revision=rev, claim_revision=base["revision"], dag_sha256=hashlib.sha256(raw).hexdigest(),
                   nodes=changed, edges=dag["edges"][len(edges):], tfqm=source)
    if discharged_edges:
        edition["discharged_edges"] = discharged_edges
    payload = json.dumps(edition, ensure_ascii=False, separators=(",", ":")).encode()
    encoded = base64.b64encode(gzip.compress(payload, mtime=0)).decode()
    html, count = re.subn(r'(?<=id="edition">)[^<]*(?=</script>)', encoded, html)
    if count != 1:
        raise ValueError("Expected one edition payload")
    PAGE.write_text(html, encoding="utf-8")
    print(f"{rev[:12]} · {len(nodes)} native nodes · {len(ids)} TFQM nodes · {len(graph['routes'])} TFQM routes")


if __name__ == "__main__":
    main()
