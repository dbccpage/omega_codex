"""Use cases for G0 Atlas 25-file custody verification and parameterized thin heat-map reader.

AuthorityEffect: None.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
from typing import Any, Mapping, Sequence

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    ATLAS_HOMES,
    ATLAS_MAINTENANCE_FILES,
    Atlas25CustodyReport,
    build_thin_heatmap_model,
    render_thin_heatmap_html,
    verify_atlas_25_inventory,
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def resolve_atlas_25_dir(atlas_dir: Path) -> Path:
    """Resolve the active Atlas 25-file folder: the newest home in `ATLAS_HOMES` that holds `atlas.md`."""
    for home in ATLAS_HOMES:
        candidate = atlas_dir.joinpath(*home.split("/")[1:])
        if (candidate / "atlas.md").is_file():
            return candidate
    return atlas_dir


class VerifyAtlas25CustodyUseCase:
    """Verify byte custody of all 25 immediate files under the Atlas home without altering them."""

    def execute(self, atlas_dir: Path, edition_revision: str) -> Result[Atlas25CustodyReport, Refusal]:
        resolved = resolve_atlas_25_dir(atlas_dir)
        if not resolved.is_dir():
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Atlas directory not found: {resolved}"))
        observed: dict[str, tuple[int, str]] = {}
        for entry in sorted(resolved.iterdir(), key=lambda p: p.name):
            if not entry.is_file() or entry.name in ATLAS_MAINTENANCE_FILES:
                continue
            raw = entry.read_bytes()
            observed[entry.name] = (len(raw), _sha256_bytes(raw))
        return verify_atlas_25_inventory(edition_revision=edition_revision, observed_files=observed)


class BuildDagV2ThinReaderUseCase:
    """Build a parameterized, edition-bound G0 horizontal heat-map reader from a DAG v2 store."""

    def __init__(self) -> None:
        self._atlas_verifier = VerifyAtlas25CustodyUseCase()

    def execute(
        self,
        *,
        workspace_root: Path,
        edition_revision: str,
        out_html_path: Path | None = None,
        atlas_base_href: str = "../../atlas/",
        routes: Sequence[Mapping[str, Any]] = (),
        obligations: Sequence[Mapping[str, Any]] = (),
        transitions: Sequence[Mapping[str, Any]] = (),
        external_credits: Sequence[Mapping[str, Any]] = (),
    ) -> Result[tuple[dict[str, Any], str], Refusal]:
        atlas_res = self._atlas_verifier.execute(workspace_root / "atlas", edition_revision=edition_revision)
        if atlas_res.is_err:
            return Err(atlas_res.unwrap_err())

        v2_root = workspace_root / "dag" / "v2"
        nodes: dict[str, dict[str, Any]] = {}
        edges: dict[str, dict[str, Any]] = {}

        def _scan_json_files(root: Path) -> list[Path]:
            if not root.is_dir():
                return []
            found: list[Path] = []
            stack: list[Path] = [root]
            while stack:
                cur = stack.pop()
                with os.scandir(cur) as entries:
                    for entry in entries:
                        if entry.is_dir(follow_symlinks=True):
                            stack.append(Path(entry.path))
                        elif entry.is_file(follow_symlinks=True) and entry.name.endswith(".json"):
                            found.append(Path(entry.path))
            found.sort()
            return found

        def _load_json_pair(fpath: Path) -> tuple[Path, Any, str | None]:
            try:
                return fpath, json.loads(fpath.read_bytes()), None
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                return fpath, None, str(exc)

        node_paths = _scan_json_files(v2_root / "nodes")
        edge_paths = _scan_json_files(v2_root / "edges")
        all_paths = node_paths + edge_paths

        if all_paths:
            worker_count = min(16, max(4, (os.cpu_count() or 4) * 2))
            with ThreadPoolExecutor(max_workers=worker_count) as pool:
                loaded = list(pool.map(_load_json_pair, all_paths))

            node_count = len(node_paths)
            for fpath, obj, err_msg in loaded[:node_count]:
                if err_msg is not None:
                    return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Invalid node JSON {fpath}: {err_msg}"))
                if isinstance(obj, dict) and isinstance(obj.get("id"), str) and obj["id"].strip():
                    nodes[obj["id"].strip()] = obj

            for fpath, obj, err_msg in loaded[node_count:]:
                if err_msg is not None:
                    return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Invalid edge JSON {fpath}: {err_msg}"))
                if isinstance(obj, dict) and isinstance(obj.get("edge_id"), str) and obj["edge_id"].strip():
                    edges[obj["edge_id"].strip()] = obj

        model_res = build_thin_heatmap_model(
            edition_revision=edition_revision,
            nodes=nodes,
            edges=edges,
            atlas_inventory=atlas_res.unwrap(),
            atlas_base_href=atlas_base_href,
            routes=routes,
            obligations=obligations,
            transitions=transitions,
            external_credits=external_credits,
        )
        if model_res.is_err:
            return Err(model_res.unwrap_err())
        model = model_res.unwrap()
        html_doc = render_thin_heatmap_html(model)

        if out_html_path is not None:
            out_html_path.parent.mkdir(parents=True, exist_ok=True)
            out_html_path.write_text(html_doc, encoding="utf-8", newline="\n")
        return Ok((model, html_doc))


__all__ = [
    "BuildDagV2ThinReaderUseCase",
    "VerifyAtlas25CustodyUseCase",
    "resolve_atlas_25_dir",
]
