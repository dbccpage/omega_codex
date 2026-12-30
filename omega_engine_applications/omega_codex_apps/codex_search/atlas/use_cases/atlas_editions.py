"""Use cases for Atlas edition binding, crosswalk rendering, file index, wall maps, packaging, and source verification."""

from __future__ import annotations

import csv
import io
import json
from pathlib import Path, PurePosixPath
from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import EditionBuildSummary, RelocationVerificationReport
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import (
    ArchiveWriterPort,
    BrowserExportPort,
    FileSystemPort,
    GitRepositoryPort,
    ScriptRunnerPort,
    SvgToPdfPort,
    YamlParserPort,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services.dag_v2_reader import ATLAS_HOME, atlas_paths_at
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    build_dag_inventory_rows,
    build_edition_html,
    build_information_svg,
    build_overview_svg,
    build_snapshot_crosswalk_data,
    build_succession_svg,
    extract_embedded_payload,
    render_file_index_outputs,
    render_snapshot_html,
    serialize_screen_and_print_svg,
    validate_relocation_verification,
    validate_wall_sources,
)


class BuildReconstructionEditionUseCase:
    def __init__(self, fs: FileSystemPort, git: GitRepositoryPort) -> None:
        self._fs = fs
        self._git = git

    def execute(self, page_path: Path, revision: str | None = None) -> Result[EditionBuildSummary, Refusal]:
        html_res = self._fs.read_text(page_path, encoding="utf-8")
        if html_res.is_err:
            return Err(html_res.unwrap_err())
        html = html_res.unwrap()

        ref = revision
        if not ref:
            ed_res = extract_embedded_payload(html, "edition")
            if ed_res.is_err:
                return Err(ed_res.unwrap_err())
            ref = ed_res.unwrap()["revision"]

        rev_res = self._git.resolve_commit(ref + "^{commit}")
        if rev_res.is_err:
            return Err(rev_res.unwrap_err())
        rev = rev_res.unwrap()

        dag_res = self._git.read_blob(rev, "dag/derivation_dag.json")
        if dag_res.is_err:
            return Err(dag_res.unwrap_err())
        spine_res = self._git.read_blob(rev, "dag/codex_spine.json")
        if spine_res.is_err:
            return Err(spine_res.unwrap_err())

        def read_path(path: str) -> bytes:
            for candidate in atlas_paths_at(path):
                res = self._git.read_blob(rev, candidate)
                if res.is_ok:
                    break
            if res.is_err:
                raise ValueError(res.unwrap_err().message)
            return res.unwrap()

        try:
            built_res = build_edition_html(html, rev, dag_res.unwrap(), spine_res.unwrap(), read_path)
        except ValueError as exc:
            return Err(Refusal(AtlasErrorCode.GIT_ERROR, str(exc)))
        if built_res.is_err:
            return Err(built_res.unwrap_err())
        updated_html, summary = built_res.unwrap()

        write_res = self._fs.write_text(page_path, updated_html, encoding="utf-8")
        if write_res.is_err:
            return Err(write_res.unwrap_err())
        return Ok(summary)


class BuildReconstructionMapUseCase:
    def __init__(self, fs: FileSystemPort, git: GitRepositoryPort, yaml_parser: YamlParserPort) -> None:
        self._fs = fs
        self._git = git
        self._yaml = yaml_parser

    def _read_atlas_blob(self, revision: str, path: str) -> Result[bytes, Refusal]:
        for candidate in atlas_paths_at(path):
            res = self._git.read_blob(revision, candidate)
            if res.is_ok:
                break
        return res

    def execute(self, root: Path, page_path: Path) -> Result[dict[str, int | str], Refusal]:
        files = (
            "dag/derivation_dag.json",
            "dag/codex_spine.json",
            f"{ATLAS_HOME}/atlas_claim_map.yaml",
            f"{ATLAS_HOME}/atlas.md",
            f"{ATLAS_HOME}/atlas_claim_ledger.md",
        )
        contents: dict[str, bytes] = {}
        for name in files:
            res = self._fs.read_bytes(root / name)
            if res.is_err:
                return Err(res.unwrap_err())
            contents[name] = res.unwrap()

        ledger_res = self._yaml.safe_load(contents[files[2]])
        if ledger_res.is_err:
            return Err(ledger_res.unwrap_err())

        def path_exists(rel: str) -> bool:
            candidate = (root / rel).resolve()
            return candidate.is_relative_to(root) and self._fs.is_file(candidate)

        data_res = build_snapshot_crosswalk_data(
            contents=contents,
            ledger=ledger_res.unwrap(),
            read_at_revision=self._read_atlas_blob,
            path_exists=path_exists,
        )
        if data_res.is_err:
            return Err(data_res.unwrap_err())
        data = data_res.unwrap()

        page_res = self._fs.read_text(page_path, encoding="utf-8")
        if page_res.is_err:
            return Err(page_res.unwrap_err())
        html_res = render_snapshot_html(page_res.unwrap(), page_path.name, data)
        if html_res.is_err:
            return Err(html_res.unwrap_err())
        write_res = self._fs.write_text(page_path, html_res.unwrap(), encoding="utf-8", newline="\n")
        if write_res.is_err:
            return Err(write_res.unwrap_err())
        return Ok(
            {
                "page_name": page_path.name,
                "nodes": len(data["nodes"]),
                "claims": len(data["claims"]),
                "edges": len(data["edges"]),
            }
        )


class BuildDagFileIndexUseCase:
    def __init__(self, fs: FileSystemPort, git: GitRepositoryPort) -> None:
        self._fs = fs
        self._git = git

    def execute(
        self,
        atlas_dir: Path,
        template_path: Path,
        revision: str | None = None,
        check: bool = False,
    ) -> Result[tuple[int, int, str], Refusal]:
        ref = revision
        if not ref:
            map_res = self._fs.read_text(atlas_dir / "reconstruction_map.html", encoding="utf-8")
            if map_res.is_err:
                return Err(map_res.unwrap_err())
            ed_res = extract_embedded_payload(map_res.unwrap(), "edition")
            if ed_res.is_err:
                return Err(ed_res.unwrap_err())
            ref = ed_res.unwrap()["revision"]

        rev_res = self._git.resolve_commit(ref + "^{commit}")
        if rev_res.is_err:
            return Err(rev_res.unwrap_err())
        rev = rev_res.unwrap()

        ledger_res = self._git.read_blob(rev, "dag/derivation_layout.tsv")
        if ledger_res.is_err:
            return Err(ledger_res.unwrap_err())
        ledger_tsv = ledger_res.unwrap().decode("utf-8")
        relocations = list(csv.DictReader(io.StringIO(ledger_tsv), delimiter="\t"))
        # The layout names the exact sources incorporated into this edition. Avoid
        # enumerating the unrelated standalone Math collection under fm/lean.
        external = set()
        for row in relocations:
            path = PurePosixPath(row["current_path"])
            if path.parts[:1] == ("lean4",):
                external.add("lean4")
            elif path.parts[:2] == ("fm", "lean"):
                depth = 4 if path.parts[2:3] == ("Math",) else 3
                external.add("/".join(path.parts[:depth]))
            elif path.parts[:1] == ("experiments",):
                external.add(path.as_posix())
        roots = ("dag", *sorted(external))

        tree_res = self._git.list_tree_blobs(rev, paths=roots, include_sizes=True)
        if tree_res.is_err:
            return Err(tree_res.unwrap_err())
        dag_res = self._git.read_blob(rev, "dag/derivation_dag.json")
        if dag_res.is_err:
            return Err(dag_res.unwrap_err())

        rows_res = build_dag_inventory_rows(ledger_tsv, tree_res.unwrap(), json.loads(dag_res.unwrap()))
        if rows_res.is_err:
            return Err(rows_res.unwrap_err())
        rows = rows_res.unwrap()

        tmpl_res = self._fs.read_text(template_path, encoding="utf-8")
        if tmpl_res.is_err:
            return Err(tmpl_res.unwrap_err())
        tsv_bytes, html_bytes = render_file_index_outputs(rev, rows, tmpl_res.unwrap())

        for filename, data in (("derivation_files.tsv", tsv_bytes), ("derivation_files.html", html_bytes)):
            dest = atlas_dir / filename
            if check:
                if not self._fs.exists(dest):
                    return Err(Refusal(AtlasErrorCode.STALE_CROSSWALK, f"Index differs from {rev}: {dest.name}"))
                existing_res = self._fs.read_bytes(dest)
                if existing_res.is_err or existing_res.unwrap() != data:
                    return Err(Refusal(AtlasErrorCode.STALE_CROSSWALK, f"Index differs from {rev}: {dest.name}"))
            else:
                write_res = self._fs.write_bytes(dest, data)
                if write_res.is_err:
                    return Err(write_res.unwrap_err())

        distinct_blobs = len({r.git_blob for r in rows})
        return Ok((len(rows), distinct_blobs, rev))


class ExportReconstructionUseCase:
    def __init__(self, browser: BrowserExportPort) -> None:
        self._browser = browser

    def execute(
        self, atlas_dir: Path, button_to_filename: dict[str, str], check: bool = False
    ) -> Result[list[str], Refusal]:
        return self._browser.export_downloads(
            html_path=atlas_dir / "reconstruction_map.html",
            button_to_filename=button_to_filename,
            check_only=check,
            atlas_dir=atlas_dir,
        )


class BuildWallMapUseCase:
    def __init__(self, fs: FileSystemPort, pdf_renderer: SvgToPdfPort) -> None:
        self._fs = fs
        self._pdf = pdf_renderer

    def execute(self, atlas_dir: Path) -> Result[list[str], Refusal]:
        html_res = self._fs.read_text(atlas_dir / "reconstruction_map.html", encoding="utf-8")
        if html_res.is_err:
            return Err(html_res.unwrap_err())
        steps_res = self._fs.read_text(atlas_dir / "reconstruction_steps.tsv", encoding="utf-8")
        if steps_res.is_err:
            return Err(steps_res.unwrap_err())

        val_res = validate_wall_sources(html_res.unwrap(), steps_res.unwrap())
        if val_res.is_err:
            return Err(val_res.unwrap_err())
        data, steps = val_res.unwrap()

        builders = [
            ("reconstruction_wall.svg", build_overview_svg),
            ("reconstruction_succession_wall.svg", build_succession_svg),
            ("reconstruction_information_wall.svg", build_information_svg),
        ]
        written: list[str] = []
        for filename, builder in builders:
            svg_res = builder(data, steps)
            if svg_res.is_err:
                return Err(svg_res.unwrap_err())
            screen_bytes, print_bytes = serialize_screen_and_print_svg(svg_res.unwrap())
            out = atlas_dir / filename
            w_res = self._fs.write_bytes(out, screen_bytes)
            if w_res.is_err:
                return Err(w_res.unwrap_err())
            p_res = self._pdf.render_pdf(print_bytes, out.with_suffix(".pdf"))
            if p_res.is_err:
                return Err(p_res.unwrap_err())
            written.append(filename)
        return Ok(written)


class PackageWallAtlasUseCase:
    READ_ME = (
        f"Open {ATLAS_HOME}/reconstruction_wall.svg for the 36 × 24 inch overview.\n"
        f"Open {ATLAS_HOME}/reconstruction_map.html for the interactive graph and priced steps.\n"
        f"Open {ATLAS_HOME}/derivation_files.html to search the complete DAG by current or earlier path.\n"
        "The PDF files print at their native page size. Extract the whole ZIP before opening it.\n"
        "Every DAG file is included. GitHub links open the pinned repository sources.\n"
    )

    def __init__(self, fs: FileSystemPort, git: GitRepositoryPort, archiver: ArchiveWriterPort) -> None:
        self._fs = fs
        self._git = git
        self._archiver = archiver

    def execute(self, root: Path, atlas_dir: Path, output_path: Path) -> Result[tuple[int, str], Refusal]:
        from datetime import datetime, timezone

        html_res = self._fs.read_text(atlas_dir / "reconstruction_map.html", encoding="utf-8")
        if html_res.is_err:
            return Err(html_res.unwrap_err())
        ed_res = extract_embedded_payload(html_res.unwrap(), "edition")
        if ed_res.is_err:
            return Err(ed_res.unwrap_err())
        edition = ed_res.unwrap()["revision"]

        epoch_res = self._git.commit_epoch(edition)
        if epoch_res.is_err:
            return Err(epoch_res.unwrap_err())
        date = datetime.fromtimestamp(epoch_res.unwrap(), timezone.utc).timetuple()[:6]

        tsv_res = self._fs.read_text(atlas_dir / "derivation_files.tsv", encoding="utf-8")
        if tsv_res.is_err:
            return Err(tsv_res.unwrap_err())
        files = {r["path"]: (r["git_mode"], r["git_blob"]) for r in csv.DictReader(io.StringIO(tsv_res.unwrap()), delimiter="\t")}

        readme = self.READ_ME
        sources = {"lean-toolchain", "fm/lean/Math/WitnessedDifference/FiniteHostPrinciples.lean"}
        relocated = {path for path in files if path.startswith("lean4/")}
        sources.update(relocated)
        if "dag/derivations/owe_05_occurrence_license/edge_without_nodes/lean.json" in files:
            sources.update(("fm/lean/EdgeWithoutNodes.lean", "fm/lean/IncidenceIdentity.lean"))
        queue = "dag/derivations/integration/grade_one_agent_1/queue.tsv"
        if queue in files:
            q_res = self._git.read_blob(edition, queue)
            if q_res.is_err:
                return Err(q_res.unwrap_err())
            for row in csv.DictReader(io.StringIO(q_res.unwrap().decode("utf-8")), delimiter="\t"):
                if row.get("rust_tests"):
                    sources.add(row["lean_module"])
                    sources.update(spec.split("#", 1)[0] for spec in row["rust_tests"].split(" | "))
        paired_index = "dag/derivations/integration/grade_one_agent_1/paired/README.md"
        if paired_index in files:
            readme += f"Open {paired_index} for the 62 rows, their Lean sources, Rust tests and receipts.\n"

        roots = tuple(sorted({"dag"} | {path.split("/", 1)[0] for path in sources}))
        tree_res = self._git.list_tree_blobs(edition, paths=roots, include_sizes=False)
        if tree_res.is_err:
            return Err(tree_res.unwrap_err())
        entries: dict[str, tuple[str, str]] = {}
        for name, (mode, oid, _) in tree_res.unwrap().items():
            if not name.startswith("dag/") and name not in sources:
                continue
            entries[name] = (mode, oid)

        if {p: entry for p, entry in entries.items() if p.startswith("dag/") or p in relocated} != files:
            return Err(Refusal(AtlasErrorCode.STALE_CROSSWALK, "The file TSV and the pinned DAG tree differ"))
        missing = sources - entries.keys()
        if missing:
            return Err(Refusal(AtlasErrorCode.MISSING_EXPORT_FILE, f"Missing pinned source files: {sorted(missing)}"))

        static_entries: list[tuple[str, bytes, int]] = []
        atlas_files = sorted([*self._fs.glob_files(atlas_dir, "reconstruction_*"), atlas_dir / "derivation_files.html", atlas_dir / "derivation_files.tsv"])
        for file in atlas_files:
            if self._fs.is_file(file) and file.suffix in {".html", ".svg", ".pdf", ".tsv"}:
                b_res = self._fs.read_bytes(file)
                if b_res.is_err:
                    return Err(b_res.unwrap_err())
                static_entries.append((f"{ATLAS_HOME}/{file.name}", b_res.unwrap(), 0o100644))
        static_entries.append(("Open the wall map.txt", readme.encode("utf-8"), 0o100644))

        git_blob_entries = [(path, oid, int(mode, 8)) for path, (mode, oid) in entries.items()]
        zip_res = self._archiver.write_verified_zip(
            output_path=output_path,
            date_tuple=date,
            static_entries=static_entries,
            git_blob_entries=git_blob_entries,
            repo_root=root,
        )
        if zip_res.is_err:
            return Err(zip_res.unwrap_err())
        return Ok((len(files), edition))


class RefreshWallAtlasUseCase:
    def __init__(self, fs: FileSystemPort, git: GitRepositoryPort, runner: ScriptRunnerPort) -> None:
        self._fs = fs
        self._git = git
        self._runner = runner

    def execute(
        self, atlas_dir: Path, revision: str | None = None, zip_path: Path | None = None
    ) -> Result[None, Refusal]:
        rev = revision
        if not rev:
            html_res = self._fs.read_text(atlas_dir / "reconstruction_map.html", encoding="utf-8")
            if html_res.is_err:
                return Err(html_res.unwrap_err())
            ed_res = extract_embedded_payload(html_res.unwrap(), "edition")
            if ed_res.is_err:
                return Err(ed_res.unwrap_err())
            rev = ed_res.unwrap()["revision"]

        epoch_res = self._git.commit_epoch(rev)
        if epoch_res.is_err:
            return Err(epoch_res.unwrap_err())
        epoch = str(epoch_res.unwrap())

        steps = [
            ("build_reconstruction_edition.py", ["--revision", rev], None),
            ("build_dag_file_index.py", [], None),
            ("export_reconstruction.py", [], None),
            ("build_wall_map.py", [], {"SOURCE_DATE_EPOCH": epoch}),
            ("build_dag_file_index.py", ["--check"], None),
            ("export_reconstruction.py", ["--check"], None),
        ]
        if zip_path is not None:
            steps.append(("package_wall_atlas.py", [str(zip_path.resolve())], None))
        for script_name, script_args, env in steps:
            res = self._runner.run_python_script(script_name, script_args, extra_env=env)
            if res.is_err:
                return Err(res.unwrap_err())
        return Ok(None)


class VerifyDerivationSourcesUseCase:
    SOURCE_EDITION = "1ec5acfacd0a67b880f4ed90804824a13fc00eae"
    CAPTURE = "3445e56f5aee43001442e5d3b28a430e3ad57525"
    DAG_PREFIX = "dag/derivations/"

    def __init__(self, fs: FileSystemPort, git: GitRepositoryPort) -> None:
        self._fs = fs
        self._git = git

    def execute(self, root: Path) -> Result[RelocationVerificationReport, Refusal]:
        layout_res = self._fs.read_text(root / "dag/derivation_layout.tsv", encoding="utf-8")
        if layout_res.is_err:
            return Err(layout_res.unwrap_err())
        staged_res = self._git.list_staged_files()
        if staged_res.is_err:
            return Err(staged_res.unwrap_err())
        orig_res = self._git.list_tree_blobs(self.SOURCE_EDITION, paths=(self.DAG_PREFIX,), include_sizes=False)
        if orig_res.is_err:
            return Err(orig_res.unwrap_err())

        recovered_root = root / self.DAG_PREFIX / "integration/recovered_sources"
        manifests: list[tuple[str, str]] = []
        for manifest_path in sorted(self._fs.rglob_files(recovered_root, "SHA256SUMS.txt")):
            rel_dir = PurePosixPath(manifest_path.parent.relative_to(recovered_root).as_posix())
            rel_str = "" if str(rel_dir) == "." else str(rel_dir)
            text_res = self._fs.read_text(manifest_path, encoding="utf-8")
            if text_res.is_err:
                return Err(text_res.unwrap_err())
            manifests.append((rel_str, text_res.unwrap()))

        return validate_relocation_verification(
            layout_tsv=layout_res.unwrap(),
            staged_entries=staged_res.unwrap(),
            original_tree_entries=orig_res.unwrap(),
            read_working_bytes=lambda rel_path: self._fs.read_bytes(root / rel_path),
            manifests=manifests,
            read_captured_bytes=lambda orig_path: self._git.read_blob(self.CAPTURE, orig_path),
            source_edition=self.SOURCE_EDITION,
        )
