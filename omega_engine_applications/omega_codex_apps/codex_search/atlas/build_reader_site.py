"""Build an edition-bound static reader from committed DAG and Atlas files."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path
from tempfile import TemporaryDirectory

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import render_thin_heatmap_html
from omega_engine_applications.omega_codex_apps.codex_search.atlas.pinned_sources import pilot_reader_links
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.build_dag_v2_reader import (
    BuildDagV2ThinReaderUseCase,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.render_pilot_pages import RenderPilotPagesUseCase

PILOT_MANIFEST = "omega_engine_applications/omega_codex_apps/codex_search/atlas/pilot_manifests/pilot_current_manifest.json"
PILOT_MANIFEST_CANDIDATES = (
    PILOT_MANIFEST,
    "omega_engine_applications/omega_codex_apps/codex_search/atlas/pilot_manifests/pilot_source_manifest.json",
    "plans/dag_v2/pilot_current_manifest.json",
    "plans/dag_v2/pilot_source_manifest.json",
)
READING_GUIDES = "omega_engine_applications/omega_codex_apps/codex_search/atlas/reading_guides"


def _git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *args])


def _load_reading_guides(repo: Path, commit: str, nodes: list[dict]) -> dict[str, dict]:
    """Keep guides fresh at this edition and byte-bound to their cited commit."""
    statements = {node["id"]: node["statement"] for node in nodes}
    guides: dict[str, dict] = {}
    paths = _git(repo, "ls-tree", "-rz", "--name-only", commit, "--", READING_GUIDES)
    for path in paths.decode().split("\0"):
        if not path.endswith(".json"):
            continue
        guide = json.loads(_git(repo, "show", f"{commit}:{path}"))
        claim_id = guide["claim_id"]
        references = []
        statement = statements.get(claim_id)
        if (
            statement is None
            or hashlib.sha256(statement.encode("utf-8")).hexdigest() != guide["statement_sha256"]
        ):
            print(f"{claim_id} guide needs review after a statement change", file=sys.stderr)
            continue
        cited_revision = guide.get("source_revision", "")
        if not isinstance(cited_revision, str) or not re.fullmatch(r"[0-9a-f]{40}", cited_revision):
            print(f"{claim_id} guide needs an immutable source revision", file=sys.stderr)
            continue
        try:
            resolved = _git(repo, "rev-parse", "--verify", "--end-of-options", f"{cited_revision}^{{commit}}")
        except subprocess.CalledProcessError:
            print(f"{claim_id} guide needs an available source revision", file=sys.stderr)
            continue
        if resolved.decode().strip() != cited_revision:
            print(f"{claim_id} guide source revision must identify a commit", file=sys.stderr)
            continue
        for source in guide["sources"]:
            try:
                contents = _git(repo, "show", f"{commit}:{source['path']}")
                cited_contents = _git(repo, "show", f"{cited_revision}:{source['path']}")
            except subprocess.CalledProcessError:
                break
            if any(hashlib.sha256(raw).hexdigest() != source["sha256"] for raw in (contents, cited_contents)):
                break
            first, last = source["start_line"], source["end_line"]
            if (
                type(first) is not int or type(last) is not int
                or not 1 <= first <= last
                or any(last > len(raw.splitlines()) for raw in (contents, cited_contents))
            ):
                raise ValueError(f"Invalid source span in {path}")
            references.append({**source, "revision": cited_revision})
        else:
            if not references or claim_id in guides:
                raise ValueError(f"Missing sources or duplicate guide in {path}")
            guides[claim_id] = {"prose": guide["prose"], "math": guide["math"], "sources": references}
            if "next_work" in guide:
                guides[claim_id]["next_work"] = guide["next_work"]
            continue
        print(f"{claim_id} guide needs review after a source change", file=sys.stderr)
    return guides


def build_reader_site(repo: Path, revision: str, out: Path, *, site_root: bool = False) -> Path:
    """Build a new directory with the map, pilot exports and Atlas originals."""
    commit = _git(repo, "rev-parse", "--verify", "--end-of-options", f"{revision}^{{commit}}").decode().strip()
    target = out if site_root else out / commit
    if target.exists():
        raise FileExistsError(f"Edition already exists: {target}")
    target.parent.mkdir(parents=True, exist_ok=True)

    atlas_files: list[str] = []
    atlas_source_subpath = Path("atlas")
    try:
        doc_entries = _git(repo, "ls-tree", "-z", f"{commit}:atlas/documentation").decode().split("\0")
    except subprocess.CalledProcessError:
        doc_entries = []
    for entry in doc_entries:
        mode, _, name = entry.partition("\t")
        if mode.startswith("100"):
            atlas_files.append(f"atlas/documentation/{name}")
    if atlas_files:
        atlas_source_subpath = Path("atlas") / "documentation"
    else:
        atlas_entries = _git(repo, "ls-tree", "-z", f"{commit}:atlas").decode().split("\0")
        for entry in atlas_entries:
            mode, _, name = entry.partition("\t")
            if mode.startswith("100"):
                atlas_files.append(f"atlas/{name}")
    pilot_manifest = next(
        (candidate for candidate in PILOT_MANIFEST_CANDIDATES if _git(repo, "ls-tree", commit, "--", candidate)),
        None,
    )
    if pilot_manifest is None:
        raise FileNotFoundError(f"No pilot manifest found at revision {commit}")
    manifest = json.loads(_git(repo, "show", f"{commit}:{pilot_manifest}"))
    paths = {"dag/v2/nodes", "dag/v2/edges", pilot_manifest, *atlas_files}
    for page in manifest["pages"]:
        for source in page["sources"]:
            path = source["path"]
            if _git(repo, "ls-tree", commit, "--", path).startswith(b"100"):
                paths.add(path)

    with TemporaryDirectory(prefix=".reader-", dir=target.parent) as scratch:
        staging = Path(scratch)
        snapshot = staging / "snapshot"
        snapshot.mkdir()
        with subprocess.Popen(
            ["git", "-C", str(repo), "archive", "--format=tar", commit, "--", *sorted(paths)],
            stdout=subprocess.PIPE,
        ) as archive:
            if archive.stdout is None:
                raise RuntimeError("Git archive output unavailable")
            with tarfile.open(fileobj=archive.stdout, mode="r|") as stream:
                for member in stream:
                    if not (member.isfile() or member.isdir()):
                        raise ValueError(f"Unexpected member in reader snapshot: {member.name}")
                    stream.extract(member, snapshot, filter="data")
            if archive.wait() != 0:
                raise RuntimeError("Git archive failed")

        model, _ = BuildDagV2ThinReaderUseCase().execute(
            workspace_root=snapshot, edition_revision=commit, atlas_base_href="./atlas/",
        ).unwrap()
        if not model["node_count"] or not model["edge_count"]:
            raise ValueError("The reader requires both nodes and edges at the selected revision")

        publish = staging / "site"
        publish.mkdir()
        pilot = RenderPilotPagesUseCase().execute(
            workspace_root=snapshot, manifest_path=snapshot / pilot_manifest,
            out_root=publish / "pilot", edition_label=commit,
        ).unwrap()
        model["reading_guides"] = _load_reading_guides(repo, commit, model["nodes"])
        model["source_base_href"] = f"https://github.com/dbccpage/omega_codex/blob/{commit}/"
        model["pilot_pages"] = [pilot_reader_links(commit, claim) for claim in pilot.pages]
        shutil.move(snapshot / atlas_source_subpath, publish / "atlas")
        (publish / "edition.json").write_text(
            json.dumps({"commit": commit, "source_base": model["source_base_href"]}, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (publish / "index.html").write_text(render_thin_heatmap_html(model), encoding="utf-8", newline="\n")
        publish.rename(target)
    return target


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD", help="Git commit, branch or tag")
    parser.add_argument("--out", required=True, type=Path, help="Directory for immutable site editions")
    parser.add_argument(
        "--site-root", action="store_true", help="Write the site's index and assets directly under --out"
    )
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[4]
    print(build_reader_site(repo, args.revision, args.out.resolve(), site_root=args.site_root))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
