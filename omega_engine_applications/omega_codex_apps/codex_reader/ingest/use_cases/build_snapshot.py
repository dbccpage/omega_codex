"""Use case: Build and validate a SnapshotBundle from a single committed Git revision."""

from __future__ import annotations

from dataclasses import dataclass

from ..domain.entities import SnapshotBundle
from ..domain.errors import ErrorCode, ReaderIngestError
from ..domain.ports import GitSourcePort, SnapshotParserPort
from ..domain.result import Err, Result


@dataclass(frozen=True)
class ParityReport:
    revision: str
    claim_count: int
    edge_count: int
    evidence_count: int
    file_count: int
    open_obligation_count: int
    reading_step_count: int
    rung_micro_step_count: int
    claim_map_link_count: int
    atlas_section_count: int
    changelog_count: int
    provenance_count: int
    tfqm_count: int
    wall_asset_count: int
    blobs_uploadable: int
    blobs_omitted: int
    missing_evidence_paths: int


class BuildSnapshotUseCase:
    """Loads one committed Git revision into a pure SnapshotBundle via ports."""

    def __init__(
        self,
        git_source: GitSourcePort,
        parser: SnapshotParserPort,
    ) -> None:
        self._git = git_source
        self._parser = parser

    def execute(
        self,
        ref: str,
        refuse_dirty_paths: tuple[str, ...] = ("dag", "atlas"),
        allow_dirty_worktree: bool = False,
    ) -> Result[SnapshotBundle, ReaderIngestError]:
        if not allow_dirty_worktree:
            for prefix in refuse_dirty_paths:
                dirty_res = self._git.is_path_dirty(prefix)
                if dirty_res.is_err():
                    return Err(dirty_res.error)
                if dirty_res.value:
                    return Err(
                        ReaderIngestError(
                            code=ErrorCode.DIRTY_WORKTREE_REFUSED,
                            message=(
                                f"Working tree has uncommitted changes under '{prefix}/'. "
                                "Commit or pass an explicit committed revision with --allow-dirty-worktree "
                                "(note: reader always reads committed Git objects, never working-tree files)."
                            ),
                            context=prefix,
                        )
                    )

        rev_res = self._git.resolve_revision(ref)
        if rev_res.is_err():
            return Err(rev_res.error)
        return self._parser.build_bundle(rev_res.value, self._git)


def summarize_bundle(bundle: SnapshotBundle) -> ParityReport:
    return ParityReport(
        revision=bundle.revision.sha,
        claim_count=len(bundle.claims),
        edge_count=len(bundle.edges),
        evidence_count=len(bundle.evidence),
        file_count=len(bundle.files),
        open_obligation_count=len(bundle.open_obligations),
        reading_step_count=len(bundle.reading_steps),
        rung_micro_step_count=len(bundle.rung_micro_steps),
        claim_map_link_count=len(bundle.claim_map_links),
        atlas_section_count=len(bundle.atlas_sections),
        changelog_count=len(bundle.changelog_entries),
        provenance_count=len(bundle.provenance_entries),
        tfqm_count=len(bundle.tfqm_records),
        wall_asset_count=len(bundle.wall_assets),
        blobs_uploadable=sum(1 for b in bundle.blobs if not b.body_omitted),
        blobs_omitted=sum(1 for b in bundle.blobs if b.body_omitted),
        missing_evidence_paths=sum(
            1 for ev in bundle.evidence if ev.resolved_path and not ev.path_exists
        ),
    )
