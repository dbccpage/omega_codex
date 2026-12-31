"""Pure domain rules for Atlas editions, crosswalk maps, file inventories, and relocation verification."""

from __future__ import annotations

import base64
from collections import defaultdict
import csv
import gzip
import hashlib
import io
import json
from pathlib import PurePosixPath
import re
from typing import Any, Callable, Iterator
import zlib

from ..models import DagFileRow, EditionBuildSummary, RelocationVerificationReport
from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result
from .dag_v2_reader import ATLAS_HOME

FILE_INDEX_FIELDS = (
    "path",
    "git_mode",
    "git_blob",
    "bytes",
    "topic",
    "kind",
    "preferred_path",
    "same_blob_paths",
    "native_artifact_owners",
    "previous_paths",
)


def extract_embedded_payload(html: str, key: str) -> Result[Any, Refusal]:
    match = re.search(r'<script type="application/octet-stream" id="' + key + r'">([^<]+)</script>', html)
    if not match:
        return Err(Refusal(AtlasErrorCode.MISSING_EMBEDDED_PAYLOAD, f"Missing {key} in Atlas page"))
    try:
        raw = gzip.decompress(base64.b64decode(match[1], validate=True))
        return Ok(json.loads(raw))
    except (ValueError, OSError, EOFError, zlib.error, json.JSONDecodeError) as exc:
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Invalid embedded {key} payload: {exc}"))


def encode_embedded_payload(payload_obj: Any, compresslevel: int = 9) -> str:
    payload = json.dumps(payload_obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return base64.b64encode(gzip.compress(payload, compresslevel=compresslevel, mtime=0)).decode("ascii")


def read_edition_payload(html: str) -> Result[dict[str, Any], Refusal]:
    snap_res = extract_embedded_payload(html, "snapshot")
    if snap_res.is_err:
        return Err(snap_res.unwrap_err())
    ed_res = extract_embedded_payload(html, "edition")
    if ed_res.is_err:
        return Err(ed_res.unwrap_err())
    data = snap_res.unwrap()
    edition = ed_res.unwrap()
    if edition.get("claim_revision") != data.get("revision"):
        return Err(Refusal(AtlasErrorCode.STALE_CROSSWALK, "Edition was built for a different claim map"))
    data["nodes"].update(edition["nodes"])
    for key, claim in edition.get("spine_claims", {}).items():
        data["spine"]["assignments"][key] = claim["rung"]
        data["claims"][key] = claim
        data["reverse"][key] = {"primary": [key]}
    for index, edge in edition.get("discharged_edges", []):
        data["edges"][index] = edge
    data["edges"].extend(edition["edges"])
    data["dag_revision"] = edition["revision"]
    data["tfqm"] = edition["tfqm"]
    return Ok(data)


def validate_discharge_edits(
    edges: list[dict[str, Any]],
    current: list[dict[str, Any]],
    nodes: dict[str, Any],
    verified_owner: Callable[[dict[str, Any]], bool],
) -> Result[list[tuple[int, dict[str, Any]]], Refusal]:
    if len(current) < len(edges):
        return Err(
            Refusal(AtlasErrorCode.HISTORICAL_EDGE_MUTATION, "Review removed historical edges before refreshing")
        )
    discharged_edges: list[tuple[int, dict[str, Any]]] = []
    for index, (old, new) in enumerate(zip(edges, current)):
        if old == new:
            continue
        same_pair = (old["from"], old["to"]) == (new["from"], new["to"])
        if not (
            same_pair
            and old["kind"] in ("motivates_bridge", "extends_to")
            and new["kind"] == "extends_to"
            and verified_owner(nodes[new["from"]])
            and nodes[new["to"]]["status_detail"] == "DISCHARGED_PROOF_OBLIGATION"
        ):
            return Err(
                Refusal(
                    AtlasErrorCode.HISTORICAL_EDGE_MUTATION,
                    f"Review changed historical edge {old['from']} → {old['to']}",
                )
            )
        discharged_edges.append((index, new))
    if any(e[k] not in nodes for e in current for k in ("from", "to")):
        return Err(Refusal(AtlasErrorCode.UNKNOWN_EDGE_ENDPOINT, "Unknown native edge endpoint"))
    return Ok(discharged_edges)


def has_verified_lean_receipt(
    node: dict[str, Any],
    inventory: dict[str, dict[str, Any]],
    read_bytes: Callable[[str], bytes],
) -> bool:
    artifacts = node.get("artifacts", {})
    module = inventory.get(artifacts.get("lean_module"))
    names = artifacts.get("lean_theorems", [])
    if (
        node.get("bucket") != "DERIVED"
        or not names
        or not module
        or artifacts.get("receipt_json") != module["receipt"]
        or artifacts.get("lean_file") != module["source"]
    ):
        return False
    receipt = json.loads(read_bytes(module["receipt"]))
    return (
        receipt.get("verified") is True
        and receipt.get("source") == module["source"]
        and receipt.get("source_sha256") == hashlib.sha256(read_bytes(module["source"])).hexdigest()
        and all(name in receipt.get("dependencies", {}) for name in names)
    )


def extract_added_spine_claims(
    base: dict[str, Any],
    spine: dict[str, Any],
    nodes: dict[str, Any],
    read_bytes: Callable[[str], bytes],
) -> Result[dict[str, Any], Refusal]:
    old = base["spine"]["assignments"]
    current = spine["assignments"]
    if {**spine, "assignments": old} != base["spine"] or any(current.get(key) != rung for key, rung in old.items()):
        return Err(
            Refusal(
                AtlasErrorCode.HISTORICAL_SPINE_MUTATION,
                "Review changes to the historical spine before refreshing",
            )
        )
    added = current.keys() - old.keys()
    if not added:
        return Ok({})
    ledger = read_bytes(f"{ATLAS_HOME}/atlas_claim_ledger.md").decode("utf-8").splitlines()
    atlas = read_bytes(f"{ATLAS_HOME}/atlas.md").decode("utf-8").splitlines()
    claims: dict[str, Any] = {}
    rungs = {r["key"] for r in spine["rungs"]}
    for key in sorted(added):
        if key in base["nodes"] or key in base["claims"] or key not in nodes or current[key] not in rungs:
            return Err(Refusal(AtlasErrorCode.HISTORICAL_SPINE_MUTATION, f"Review the new spine assignment at {key}"))
        node = nodes[key]
        anchor = f'<a id="{key.lower()}"></a>'
        if ledger.count(anchor) != 1 or atlas.count(anchor) != 1:
            return Err(
                Refusal(AtlasErrorCode.MISSING_EDITION_ANCHOR, f"Missing or duplicate edition anchors for {key}")
            )
        start = ledger.index(anchor)
        end = next((i for i in range(start + 1, len(ledger)) if ledger[i].startswith("<a id=")), len(ledger))
        entry = ledger[start:end]
        status = f"**{node['bucket']}** · `{node['status_detail']}` · "
        if (
            f"## {key} · {node['title']}" not in entry
            or node["statement"] not in entry
            or not any(line.startswith(status) for line in entry)
        ):
            return Err(Refusal(AtlasErrorCode.LEDGER_MISMATCH, f"Ledger entry differs from the DAG at {key}"))
        claims[key] = dict(
            rung=current[key],
            claim_id=key,
            claim_name=node["title"],
            claim_text=node["statement"],
            ledger_status=node["status_detail"],
            ledger_lines=start + 1,
            edition_atlas_line=atlas.index(anchor) + 1,
            dag=[dict(dag_id=key, title=node["title"], code=node["code"], relation="same_id")],
        )
    return Ok(claims)


def build_edition_html(
    html: str,
    rev: str,
    dag_raw: bytes,
    spine_raw: bytes,
    read_bytes: Callable[[str], bytes],
) -> Result[tuple[str, EditionBuildSummary], Refusal]:
    base_res = extract_embedded_payload(html, "snapshot")
    if base_res.is_err:
        return Err(base_res.unwrap_err())
    base = base_res.unwrap()

    dag = json.loads(dag_raw)
    spine = json.loads(spine_raw)
    nodes = {n["id"]: n for n in dag["nodes"]}
    if len(nodes) != len(dag["nodes"]) or not base["nodes"].keys() <= nodes.keys():
        return Err(Refusal(AtlasErrorCode.INVALID_DAG_SCHEMA, "Review removed or duplicate native nodes"))
    if dag["terms_catalog"] != base["terms"]:
        return Err(
            Refusal(AtlasErrorCode.STALE_CROSSWALK, "Review the spine and term suppliers before refreshing")
        )
    for key, old in base["nodes"].items():
        if any(old[k] != nodes[key][k] for k in ("title", "code")):
            return Err(Refusal(AtlasErrorCode.STALE_CROSSWALK, f"Review the historical claim mapping at {key}"))

    edges = base["edges"]
    inventory = {entry["module"]: entry for entry in dag["lean_inventory"]}

    def verified_owner(node: dict[str, Any]) -> bool:
        return has_verified_lean_receipt(node, inventory, read_bytes)

    discharged_res = validate_discharge_edits(edges, dag["edges"], nodes, verified_owner)
    if discharged_res.is_err:
        return Err(discharged_res.unwrap_err())
    discharged_edges = discharged_res.unwrap()

    source = dag["source_graphs"]["tfqm"]
    graph = source["graph"]
    ids = {n["id"] for n in graph["nodes"]}
    if len(ids) != len(graph["nodes"]) or any((set(r["inputs"]) | {r["output"]}) - ids for r in graph["routes"]):
        return Err(Refusal(AtlasErrorCode.INVALID_DAG_SCHEMA, "Invalid TFQM route or repeated node"))

    changed = {k: n for k, n in nodes.items() if n != base["nodes"].get(k)}
    edition: dict[str, Any] = dict(
        revision=rev,
        claim_revision=base["revision"],
        dag_sha256=hashlib.sha256(dag_raw).hexdigest(),
        nodes=changed,
        edges=dag["edges"][len(edges) :],
        tfqm=source,
    )
    additions_res = extract_added_spine_claims(base, spine, nodes, read_bytes)
    if additions_res.is_err:
        return Err(additions_res.unwrap_err())
    additions = additions_res.unwrap()
    if additions:
        edition["spine_claims"] = additions
    if discharged_edges:
        edition["discharged_edges"] = discharged_edges

    encoded = encode_embedded_payload(edition, compresslevel=9)
    updated_html, count = re.subn(r'(?<=id="edition">)[^<]*(?=</script>)', encoded, html)
    if count != 1:
        return Err(Refusal(AtlasErrorCode.MISSING_EMBEDDED_PAYLOAD, "Expected one edition payload"))
    return Ok(
        (
            updated_html,
            EditionBuildSummary(
                revision=rev,
                native_node_count=len(nodes),
                tfqm_node_count=len(ids),
                tfqm_route_count=len(graph["routes"]),
            ),
        )
    )


def build_snapshot_crosswalk_data(
    contents: dict[str, bytes],
    ledger: dict[str, Any],
    read_at_revision: Callable[[str, str], Result[bytes, Refusal]],
    path_exists: Callable[[str], bool],
) -> Result[dict[str, Any], Refusal]:
    files = (
        "dag/derivation_dag.json",
        "dag/codex_spine.json",
        f"{ATLAS_HOME}/atlas_claim_map.yaml",
        f"{ATLAS_HOME}/atlas.md",
        f"{ATLAS_HOME}/atlas_claim_ledger.md",
    )
    digest = {name: hashlib.sha256(data).hexdigest() for name, data in contents.items()}
    dag = json.loads(contents[files[0]])
    spine = json.loads(contents[files[1]])
    nodes = {node["id"]: node for node in dag["nodes"]}
    claims = {row["claim_id"]: row for row in ledger["claims"]}
    if len(nodes) != len(dag["nodes"]) or len(claims) != len(ledger["claims"]):
        return Err(Refusal(AtlasErrorCode.DUPLICATE_IDENTIFIER, "Duplicate claim or node identifier"))
    if set(nodes) != set(ledger["dag_to_ledger"]):
        return Err(
            Refusal(AtlasErrorCode.STALE_CROSSWALK, "Refresh the claim map against the current DAG before rendering.")
        )
    revision = ledger["revision"]
    for name in (files[0], files[1], files[3], files[4]):
        at_rev_res = read_at_revision(revision, name)
        if at_rev_res.is_err:
            return Err(at_rev_res.unwrap_err())
        if at_rev_res.unwrap().replace(b"\r\n", b"\n") != contents[name].replace(b"\r\n", b"\n"):
            return Err(
                Refusal(
                    AtlasErrorCode.STALE_CROSSWALK,
                    f"{name} differs from the claim-map revision. Refresh the crosswalk first.",
                )
            )
    if any(edge[k] not in nodes for edge in dag["edges"] for k in ("from", "to")):
        return Err(Refusal(AtlasErrorCode.UNKNOWN_EDGE_ENDPOINT, "DAG edge references an unknown node"))
    if set(spine["assignments"]) - nodes.keys():
        return Err(Refusal(AtlasErrorCode.UNKNOWN_EDGE_ENDPOINT, "Spine assigns a missing DAG node"))
    reverse = ledger["dag_to_ledger"]
    forward_pairs: set[tuple[str, str]] = set()
    for key, row in claims.items():
        for link in row["dag"]:
            n = nodes[link["dag_id"]]
            if (n["title"], n["code"]) != (link["title"], link["code"]):
                return Err(Refusal(AtlasErrorCode.STALE_CROSSWALK, f"Stale node metadata at {key}, {n['id']}"))
            pair = (key, n["id"])
            if pair in forward_pairs:
                return Err(Refusal(AtlasErrorCode.DUPLICATE_IDENTIFIER, f"Duplicate claim-to-node link: {pair}"))
            forward_pairs.add(pair)
    for node, groups in reverse.items():
        for strength, ids in groups.items():
            if strength not in ("primary", "claim_specific", "context"):
                return Err(
                    Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Unknown claim link strength at {node}: {strength}")
                )
            for claim in ids:
                if (claim, node) not in forward_pairs:
                    return Err(
                        Refusal(AtlasErrorCode.STALE_CROSSWALK, f"Unmatched reverse claim link: {claim}, {node}")
                    )
                forward_pairs.remove((claim, node))
    if forward_pairs:
        return Err(
            Refusal(
                AtlasErrorCode.STALE_CROSSWALK,
                f"Claim links missing from reverse index: {min(forward_pairs)}",
            )
        )
    evidence: set[str] = set()
    path_keys = {
        "lean_file",
        "lean_files",
        "receipt_json",
        "rust_checks",
        "rust_modules",
        "rust_receipt_json",
        "rust_diagnostics",
        "rust_adapters",
        "agda_files",
        "doc_refs",
        "legacy_audit_scripts",
        "receipt_checker_after_registration",
    }
    for n in nodes.values():
        for key, value in n["artifacts"].items():
            if key not in path_keys:
                continue
            for item in (value if isinstance(value, list) else [value]):
                if isinstance(item, str) and "/" in item and not any(c in item for c in "\n\r"):
                    evidence.add(item)
    available = {path: path_exists(path) for path in sorted(evidence)}
    return Ok(
        dict(
            revision=revision,
            hashes=digest,
            nodes=nodes,
            claims=claims,
            reverse=reverse,
            passages=ledger["atlas_passages"],
            node_prose={
                row["dag_id"]: row["atlas_prose"]
                for row in ledger["dag_nodes_without_ledger_entries"]
                if row.get("atlas_prose")
            },
            terms=dag["terms_catalog"],
            edges=dag["edges"],
            spine=spine,
            paths=available,
        )
    )


def render_snapshot_html(page_html: str, page_name: str, data: dict[str, Any]) -> Result[str, Refusal]:
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode("utf-8")

    def refresh_snapshot(match: re.Match[str]) -> str:
        try:
            if gzip.decompress(base64.b64decode(match[0], validate=True)) == raw:
                return match[0]
        except (ValueError, OSError, EOFError, zlib.error):
            pass
        return base64.b64encode(gzip.compress(raw, compresslevel=9, mtime=0)).decode("ascii")

    html, count = re.subn(
        r'(?<=<script type="application/octet-stream" id="snapshot">)[^<]*(?=</script>)',
        refresh_snapshot,
        page_html,
    )
    if count != 1:
        return Err(Refusal(AtlasErrorCode.MISSING_EMBEDDED_PAYLOAD, f"Expected one embedded snapshot in {page_name}"))
    return Ok(html)


def dag_file_kind(path: PurePosixPath) -> str:
    if "evidence" in path.parts or "lean_receipts" in path.parts:
        return "Evidence and data"
    if path.suffix.lower() == ".md":
        return "Markdown"
    if path.suffix.lower() in {".json", ".jsonl", ".tsv", ".csv", ".txt", ".log", ".out", ".png", ".svg", ".pdf", ".npz"}:
        return "Evidence and data"
    return "Source and other files"


def _iter_strings(value: Any) -> Iterator[str]:
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for item in value.values():
            yield from _iter_strings(item)
    elif isinstance(value, list):
        for item in value:
            yield from _iter_strings(item)


def build_dag_inventory_rows(
    ledger_tsv: str,
    tree_entries: dict[str, tuple[str, str, int]],
    dag: dict[str, Any],
) -> Result[list[DagFileRow], Refusal]:
    relocations = list(csv.DictReader(io.StringIO(ledger_tsv), delimiter="\t"))
    external = {row["current_path"] for row in relocations if row["current_path"].startswith(("lean4/", "fm/lean/", "experiments/"))}
    files: dict[str, tuple[str, str, int]] = {}
    copies: dict[str, list[str]] = defaultdict(list)
    for name, (mode, oid, size) in tree_entries.items():
        if not name.startswith("dag/") and name not in external:
            continue
        files[name] = (mode, oid, int(size))
        copies[oid].append(name)

    preferred = {
        oid: min(paths, key=lambda path: (path.startswith("dag/derivations/tfqm/"), path.count("/"), path))
        for oid, paths in copies.items()
    }
    owners: dict[str, set[str]] = defaultdict(set)
    for node in dag["nodes"]:
        for reference in _iter_strings(node.get("artifacts", {})):
            path = reference.partition("#")[0]
            if path in files:
                owners[path].add(node["id"])

    old: dict[str, list[str]] = defaultdict(list)
    seen: set[str] = set()
    for row in relocations:
        previous, current = row["previous_path"], row["current_path"]
        if previous in seen or previous in files or current not in files:
            return Err(Refusal(AtlasErrorCode.INVALID_RELOCATION, f"Invalid relocation: {previous} -> {current}"))
        edited_markdown = row["kind"] == "relocated" and previous.endswith(".md")
        if not edited_markdown and files[current][1] != row["previous_git_blob"]:
            return Err(Refusal(AtlasErrorCode.SOURCE_DIGEST_MISMATCH, f"Recorded bytes changed at {current}"))
        old[current].append(previous)
        seen.add(previous)

    rows: list[DagFileRow] = []
    for name, (mode, oid, size) in sorted(files.items()):
        path = PurePosixPath(name)
        topic = path.parts[2] if len(path.parts) > 3 and path.parts[1] == "derivations" else "DAG registers"
        if name in external:
            topic = ", ".join(sorted({PurePosixPath(origin).parts[2] for origin in old[name]}))
        rows.append(
            DagFileRow(
                path=name,
                git_mode=mode,
                git_blob=oid,
                bytes_count=size,
                topic=topic,
                kind=dag_file_kind(path),
                preferred_path=preferred[oid],
                same_blob_paths=len(copies[oid]),
                native_artifact_owners=" ".join(sorted(owners[name])),
                previous_paths_json=json.dumps(old[name], ensure_ascii=False),
            )
        )
    return Ok(rows)


def render_file_index_outputs(revision: str, rows: list[DagFileRow], template_html: str) -> tuple[bytes, bytes]:
    stream = io.StringIO(newline="")
    csv.writer(stream, delimiter="\t", lineterminator="\n").writerows(
        [FILE_INDEX_FIELDS, *(r.as_tuple() for r in rows)]
    )
    contents = json.dumps([r.as_tuple() for r in rows], ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    html = template_html.replace("{{REVISION}}", revision).replace(
        "{{PAYLOAD}}", base64.b64encode(gzip.compress(contents, mtime=0)).decode("ascii")
    )
    return stream.getvalue().encode("utf-8"), html.encode("utf-8")


def validate_relocation_verification(
    layout_tsv: str,
    staged_entries: list[tuple[str, str, str, str]],
    original_tree_entries: dict[str, tuple[str, str, int]],
    read_working_bytes: Callable[[str], Result[bytes, Refusal]],
    manifests: list[tuple[str, str]],
    read_captured_bytes: Callable[[str], Result[bytes, Refusal]],
    source_edition: str,
) -> Result[RelocationVerificationReport, Refusal]:
    rows = list(csv.DictReader(io.StringIO(layout_tsv), delimiter="\t"))
    moves = {row["previous_path"]: row["current_path"] for row in rows}
    if len(moves) != len(rows):
        return Err(Refusal(AtlasErrorCode.DUPLICATE_IDENTIFIER, "Repeated original path in derivation_layout.tsv"))

    dag_prefix = "dag/derivations/"
    index: dict[str, tuple[str, str]] = {}
    for path, mode, oid, stage in staged_entries:
        if stage != "0":
            return Err(Refusal(AtlasErrorCode.INVALID_RELOCATION, f"Unmerged file: {path}"))
        if path.startswith(dag_prefix) and path.lower().endswith(".lean"):
            return Err(Refusal(AtlasErrorCode.INVALID_RELOCATION, f"Lean source under dag/derivations: {path}"))
        index[path] = mode, oid

    sources = [row for row in rows if row["kind"] == "lean-source"]
    inputs = [row for row in rows if row["kind"] == "proof-input"]
    retained = {row["previous_path"]: row for row in sources + inputs}
    seen: set[str] = set()
    for source, (mode, oid, _) in original_tree_entries.items():
        if source.lower().endswith(".lean") or source in retained:
            row = retained.get(source)
            if row is None or row["previous_git_blob"] != oid or index.get(row["current_path"]) != (mode, oid):
                return Err(
                    Refusal(
                        AtlasErrorCode.INVALID_RELOCATION,
                        f"Missing or changed source from {source_edition}: {source}",
                    )
                )
            seen.add(source)
    if seen != retained.keys():
        return Err(
            Refusal(
                AtlasErrorCode.INVALID_RELOCATION,
                f"Unknown original paths: {sorted(retained.keys() - seen)}",
            )
        )

    for row in sources + inputs:
        path = row["current_path"]
        if not path.startswith(("lean4/", "fm/lean/", "experiments/")) or (row["kind"] == "lean-source" and not path.endswith(".lean")):
            return Err(Refusal(AtlasErrorCode.INVALID_RELOCATION, f"Invalid Lean source destination: {path}"))
        body_res = read_working_bytes(path)
        if body_res.is_err:
            return Err(body_res.unwrap_err())
        body = body_res.unwrap()
        oid = hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()
        if oid != row["previous_git_blob"] or index[path][1] != oid:
            return Err(
                Refusal(AtlasErrorCode.SOURCE_DIGEST_MISMATCH, f"Retained source or proof input differs: {path}")
            )

    captured_catalogs = {"external_sources/source-map.json", "papers_lean_recovery/inventory.json"}
    checks = 0
    for rel_manifest_dir, manifest_text in manifests:
        manifest_name = PurePosixPath(rel_manifest_dir, "SHA256SUMS.txt").name
        for line in manifest_text.splitlines():
            digest, relative = line.split("  ", 1)
            rel_under_recovered = PurePosixPath(rel_manifest_dir, relative)
            # Normalize `..` segments cleanly on PurePosixPath
            parts: list[str] = []
            for part in rel_under_recovered.parts:
                if part in ("", "."):
                    continue
                if part == "..":
                    if parts:
                        parts.pop()
                else:
                    parts.append(part)
            norm_under_recovered = "/".join(parts)
            original = "dag/derivations/integration/recovered_sources/" + norm_under_recovered
            target = moves.get(original, original)
            if norm_under_recovered in captured_catalogs:
                data_res = read_captured_bytes(original)
            else:
                data_res = read_working_bytes(target)
            if data_res.is_err:
                return Err(data_res.unwrap_err())
            if hashlib.sha256(data_res.unwrap()).hexdigest() != digest:
                return Err(
                    Refusal(
                        AtlasErrorCode.SOURCE_DIGEST_MISMATCH,
                        f"Source digest differs in {manifest_name}: {original}",
                    )
                )
            checks += 1

    return Ok(RelocationVerificationReport(relocated_lean_files=len(sources), recovered_sha256_entries=checks))
