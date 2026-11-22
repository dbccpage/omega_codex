"""Bind immutable source bytes and explicit receipt inputs to one task."""

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from urllib.parse import quote, urlparse
from urllib.request import urlopen

GRAPH = Path("dag/derivations/integration/grade5_directed_search/jobs.json")


def encode(obj):
    return json.dumps(
        obj, ensure_ascii=False, separators=(",", ":"), sort_keys=True, allow_nan=False
    ).encode()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def object_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def get_graph(root):
    raw = (root / GRAPH).read_bytes()
    g = json.loads(raw)
    jobs = {j["id"]: j for j in g["jobs"]}
    if len(jobs) != len(g["jobs"]) or any(
        x not in jobs for j in jobs.values() for x in j["requires"]
    ):
        raise ValueError("invalid task graph")
    return digest(raw), g, jobs


def resolve_blob(root, cachedir, source):
    sha = source["git_blob"]
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise ValueError("invalid source object ID")
    linked = urlparse(source["url"])
    match = re.fullmatch(
        r"/dbccpage/(omega_codex|proposal_fidelity_protocol_pfp)/blob/([0-9a-f]{40})/(.+)",
        linked.path,
    )
    if linked.netloc != "github.com" or not match or ".." in Path(match[3]).parts:
        raise ValueError("unsupported pinned source URL")
    repo, revision, path = match.groups()
    cache = cachedir / sha
    if cache.is_file():
        data = cache.read_bytes()
        if object_id(data) != sha:
            raise ValueError("source cache digest mismatch")
        return data
    checkout = (
        Path(os.environ.get("OMEGA_SOURCE_REPO", root))
        if repo == "omega_codex"
        else Path(
            os.environ.get("PFP_REPO", root.parent / "proposal_fidelity_protocol_pfp")
        )
    )
    data = None
    if checkout.is_dir():
        candidate = checkout / path
        if candidate.is_file():
            raw = candidate.read_bytes()
            if object_id(raw) == sha:
                data = raw
        if data is None:
            proc = subprocess.run(
                [
                    "git",
                    "--no-lazy-fetch",
                    "-C",
                    str(checkout),
                    "cat-file",
                    "blob",
                    sha,
                ],
                capture_output=True,
                check=False,
            )
            if proc.returncode == 0:
                data = proc.stdout
    if data is None and shutil.which("gh"):
        api_path = f"repos/dbccpage/{repo}/contents/{quote(path)}?ref={revision}"
        proc = subprocess.run(
            ["gh", "api", api_path, "-H", "Accept: application/vnd.github.raw+json"],
            capture_output=True,
            check=False,
            timeout=60,
        )
        if proc.returncode == 0 and object_id(proc.stdout) == sha:
            data = proc.stdout
    if data is None:
        with urlopen(
            f"https://raw.githubusercontent.com/dbccpage/{repo}/{revision}/{path}",
            timeout=30,
        ) as reply:
            data = reply.read(64 * 1024 * 1024)
    if object_id(data) != sha:
        raise ValueError("pinned source differs from Git blob")
    # Source cache is managed by the exclusive coordinator.
    cache.write_bytes(data)
    return data


def excerpts(key, raw, job):
    if key == "dag":
        obj = json.loads(raw)
        owe = "OWE-" + job["id"].split("-")[0]
        node = next(n for n in obj["nodes"] if n["id"] == owe)
        return {"node": node}
    lines = raw.decode().splitlines()
    # Select salient declaration/definition contexts. Preserve original line
    # numbers and disclose every omission to the model.
    text = " ".join(str(job[k]) for k in ("task", "check", "falsifier"))
    names = set(re.findall(r"[A-Za-z][A-Za-z0-9_]{4,}", text.lower()))
    score = []
    for i, line in enumerate(lines):
        tokens = set(re.findall(r"[a-z][a-z0-9_]{4,}", line.lower()))
        score.append((len(names & tokens), i))
    pick = set(range(min(4, len(lines))))
    for _, i in sorted(score, key=lambda x: (-x[0], x[1])):
        pick.update(range(max(i - 2, 0), min(i + 4, len(lines))))
        if len(pick) >= 20:
            break
    selected = [f"{i + 1} {lines[i][:260]}" for i in sorted(pick)]
    return {"line_count": len(lines), "selected_lines": selected, "excerpt_only": True}


def source_packet(root, cachedir, graph, job):
    group = graph["source_groups"][job["source_group"]]
    result = {}
    for key in group["sources"]:
        meta = graph["sources"][key]
        blob = resolve_blob(root, cachedir, meta)
        result[key] = {**meta, **excerpts(key, blob, job)}
    return {
        "job": job,
        "terms": group["terms"],
        "controls": group["existing_controls"],
        "sources": result,
    }
