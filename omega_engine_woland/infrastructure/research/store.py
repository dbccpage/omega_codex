"""Filesystem-backed OEARS job store: job.json, auth receipts, snapshots, undo tars.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

from omega_engine_woland.domain.research.authorization import (
    AuthorizationError,
    AuthorizationReceipt,
    proposal_hash_from_text,
)
from omega_engine_woland.domain.research.job import (
    JobState,
    OearsJob,
)
from omega_engine_woland.infrastructure.research.tree_hash import tree_sha256
from omega_engine_woland.infrastructure.research.snapshot import (
    SnapshotRecord,
    restore_undo_tarball,
    write_undo_tarball,
)
from omega_engine_woland.use_cases.research.package_export import (
    ExportReceipt,
    PackageExportError,
    export_package_zip,
)
from omega_engine_woland.use_cases.research.stage_driver import (
    StageDriver,
    StageDriverError,
    StageReceipt,
    get_stage,
)


def _write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")


class JobStoreError(ValueError):
    """Job store failure."""


class JobStore:
    def __init__(self, root: Path | str) -> None:
        self.root = Path(root).resolve()
        self.root.mkdir(parents=True, exist_ok=True)
        (self.root / "jobs").mkdir(exist_ok=True)

    def job_dir(self, job_id: str) -> Path:
        return self.root / "jobs" / job_id

    def create_job(
        self,
        *,
        operator_id: str,
        paper_stem: str,
        paper_root: Path | str,
    ) -> OearsJob:
        job = OearsJob.create(
            operator_id=operator_id,
            paper_stem=paper_stem,
            paper_root=paper_root,
        )
        d = self.job_dir(job.job_id)
        d.mkdir(parents=True, exist_ok=False)
        (d / "auth").mkdir()
        (d / "snapshots").mkdir()
        (d / "undo").mkdir()
        _write_json(d / "job.json", job.to_dict())
        return job

    def load_job(self, job_id: str) -> OearsJob:
        path = self.job_dir(job_id) / "job.json"
        if not path.is_file():
            raise JobStoreError(f"job not found: {job_id}")
        data = json.loads(path.read_text(encoding="utf-8"))
        return OearsJob.from_dict(data)

    def list_jobs(self) -> list[dict]:
        """Return lightweight job summaries for dashboard pickers (newest first)."""
        jobs_root = self.root / "jobs"
        if not jobs_root.is_dir():
            return []
        rows: list[dict] = []
        for d in jobs_root.iterdir():
            if not d.is_dir():
                continue
            path = d / "job.json"
            if not path.is_file():
                continue
            try:
                job = OearsJob.from_dict(json.loads(path.read_text(encoding="utf-8")))
            except (OSError, json.JSONDecodeError, ValueError, KeyError):
                continue
            rows.append(
                {
                    "job_id": job.job_id,
                    "operator_id": job.operator_id,
                    "paper_stem": job.paper_stem,
                    "state": job.state.value,
                    "stage_id": job.stage_id,
                    "updated_at_utc": job.updated_at_utc,
                    "created_at_utc": job.created_at_utc,
                    "authority_effect": job.authority_effect,
                }
            )
        rows.sort(key=lambda r: r.get("updated_at_utc") or "", reverse=True)
        return rows

    def load_proposal_text(self, job_id: str) -> str:
        path = self.job_dir(job_id) / "proposal.txt"
        if not path.is_file():
            return ""
        return path.read_text(encoding="utf-8")

    def latest_export_meta(self, job_id: str) -> dict | None:
        exp_dir = self.job_dir(job_id) / "exports"
        if not exp_dir.is_dir():
            return None
        metas = sorted(exp_dir.glob("*.json"), key=lambda p: p.stat().st_mtime)
        if not metas:
            return None
        try:
            return json.loads(metas[-1].read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return None

    def dashboard_state(self, job_id: str) -> dict:
        """
        Aggregated UI state for authorize + download polish (S7).
        Does not mint authority; only reports allowed actions from FSM.
        """
        job = self.load_job(job_id)
        state = job.state.value
        proposal_text = self.load_proposal_text(job_id)
        export_meta = self.latest_export_meta(job_id)
        zips = (
            sorted(
                (self.job_dir(job_id) / "exports").glob("*.zip"),
                key=lambda p: p.stat().st_mtime,
            )
            if (self.job_dir(job_id) / "exports").is_dir()
            else []
        )
        pipeline = self.stage_driver(job_id).pipeline_status(
            current_stage_id=job.stage_id
        )
        allowed = {
            "propose": state
            in (
                "DRAFT",
                "QUALIFIED",
                "FROZEN",
                "RUNNING",
                "SNAPSHOTTED",
            ),
            "authorize": state == "AWAITING_HUMAN",
            "apply": False,
            "undo": state in ("AWAITING_HUMAN", "SNAPSHOTTED", "COMPLETE"),
            "export_zip": True,  # always allowed if paper_root exists
            "download_zip": bool(zips),
            "pipeline": state not in ("FAILED", "UNDONE"),
        }
        # human gate honesty flags
        gates = {
            "requires_human_accept_for_apply": True,
            "legacy_accept_apply_quarantined": True,
            "agent_operator_refused": True,
            "authority_effect": "None",
            "claims_global_green": False,
            "apply_ready": False,
            "awaiting_human": state == "AWAITING_HUMAN",
            "export_ready": bool(zips),
        }
        return {
            "schema_version": "omega.oears.dashboard_state.v0",
            "sprint": "sprint-ort-oears-v1-s8",
            "job": job.to_dict(),
            "proposal": {
                "text": proposal_text,
                "proposal_hash": job.proposal_hash,
                "present": bool(proposal_text) or bool(job.proposal_hash),
                "char_count": len(proposal_text),
            },
            "pipeline": pipeline,
            "export": {
                "ready": bool(zips),
                "zip_count": len(zips),
                "latest_zip_name": zips[-1].name if zips else "",
                "download_path": f"/api/woland/research/jobs/{job_id}/export/download"
                if zips
                else "",
                "meta": export_meta,
            },
            "allowed_actions": allowed,
            "gates": gates,
            "ui_hints": {
                "primary_next": (
                    "record REJECT/HOLD"
                    if state == "AWAITING_HUMAN"
                    else "legacy authorized state quarantined"
                    if state == "AUTHORIZED_APPLY"
                    else "propose then await human"
                    if state in ("DRAFT", "QUALIFIED", "FROZEN", "RUNNING")
                    else "export/download package"
                    if state in ("SNAPSHOTTED", "COMPLETE")
                    else "inspect residual / create new job"
                ),
                "banner": (
                    "Legacy ACCEPT/apply is quarantined until P3-07D/P3-07A. "
                    "ZIP is snapshot export, not promotion. AuthorityEffect None."
                ),
            },
            "authority_effect": "None",
            "claims_global_green": False,
        }

    def save_job(self, job: OearsJob) -> None:
        d = self.job_dir(job.job_id)
        if not d.is_dir():
            raise JobStoreError(f"job dir missing: {job.job_id}")
        _write_json(d / "job.json", job.to_dict())

    def qualify(self, job_id: str) -> OearsJob:
        job = self.load_job(job_id)
        job.qualify()
        self.save_job(job)
        return job

    def freeze(self, job_id: str, *, freeze_note: str = "") -> OearsJob:
        job = self.load_job(job_id)
        root = Path(job.paper_root)
        if not root.is_dir():
            raise JobStoreError(f"paper_root missing: {root}")
        pre = tree_sha256(root)
        tar = self.job_dir(job_id) / "undo" / f"{job_id}_freeze_undo.tar.gz"
        write_undo_tarball(root, tar)
        job.freeze(pre_tree_hash=pre, freeze_note=freeze_note)
        self.save_job(job)
        return job

    def start_stage(self, job_id: str, stage_id: str) -> OearsJob:
        job = self.load_job(job_id)
        job.start_stage(stage_id)
        tape = self.job_dir(job_id) / "dda_tape.ndjson"
        line = {
            "skill_id": "rip-papers",
            "stage": stage_id,
            "job_id": job_id,
            "authority_effect": "None",
        }
        with tape.open("a", encoding="utf-8") as f:
            f.write(json.dumps(line, sort_keys=True) + "\n")
        job.dda_tape_path = str(tape)
        self.save_job(job)
        return job

    def propose_text(self, job_id: str, proposal_text: str) -> OearsJob:
        job = self.load_job(job_id)
        ph = proposal_hash_from_text(proposal_text)
        job.propose(proposal_hash=ph, result_token="IMPROVER_CANDIDATE_READY")
        job.await_human()
        prop_path = self.job_dir(job_id) / "proposal.txt"
        prop_path.write_text(proposal_text, encoding="utf-8")
        self.save_job(job)
        return job

    def authorize(
        self,
        job_id: str,
        *,
        operator_id: str,
        decision: str,
        note: str = "",
    ) -> tuple[OearsJob, AuthorizationReceipt]:
        job = self.load_job(job_id)
        if job.state != JobState.AWAITING_HUMAN:
            raise JobStoreError(f"job not awaiting human: {job.state.value}")
        if not job.proposal_hash or not job.pre_tree_hash:
            raise JobStoreError("job missing proposal_hash or pre_tree_hash")
        if decision == "ACCEPT":
            raise AuthorizationError(
                "ACCEPT is fenced until the external decision validator P3-07D"
            )
        rec = AuthorizationReceipt.issue(
            job_id=job_id,
            operator_id=operator_id,
            decision=decision,  # type: ignore[arg-type]
            proposal_hash=job.proposal_hash,
            pre_tree_hash=job.pre_tree_hash,
            note=note,
        )
        _write_json(self.job_dir(job_id) / "auth" / f"{rec.receipt_id}.json", rec.to_dict())
        if decision == "REJECT":
            job.fail(note=note or "human rejected proposal")
        else:
            job.updated_at_utc = rec.authorized_at_utc
        self.save_job(job)
        return job, rec

    def apply_authorized_mutation(
        self,
        job_id: str,
        *,
        relative_path: str,
        new_content: str,
    ) -> tuple[OearsJob, SnapshotRecord]:
        job = self.load_job(job_id)
        del relative_path, new_content
        raise JobStoreError(
            "apply refused: legacy mutation rail is quarantined until P3-07D/P3-07A "
            f"(state={job.state.value})"
        )

    def undo(self, job_id: str) -> OearsJob:
        job = self.load_job(job_id)
        snap_dir = self.job_dir(job_id) / "snapshots"
        snaps = sorted(snap_dir.glob("*.json"), key=lambda p: p.stat().st_mtime)
        if not snaps:
            freeze_tar = self.job_dir(job_id) / "undo" / f"{job_id}_freeze_undo.tar.gz"
            if not freeze_tar.is_file():
                raise JobStoreError("no snapshot or freeze undo available")
            restore_undo_tarball(freeze_tar, job.paper_root)
            job.mark_undone(note="restored freeze baseline")
            job.post_tree_hash = ""
            self.save_job(job)
            return job
        last = json.loads(snaps[-1].read_text(encoding="utf-8"))
        tar = last["undo_tarball_path"]
        restore_undo_tarball(tar, job.paper_root)
        cur = tree_sha256(job.paper_root)
        if cur != last["pre_tree_hash"]:
            raise JobStoreError(
                f"undo hash mismatch: got {cur[:12]}… want {last['pre_tree_hash'][:12]}…"
            )
        job.mark_undone(note=f"restored snapshot {last['snapshot_id']}")
        job.post_tree_hash = ""
        self.save_job(job)
        return job

    def complete(self, job_id: str) -> OearsJob:
        job = self.load_job(job_id)
        job.complete()
        self.save_job(job)
        return job

    def stage_driver(self, job_id: str) -> StageDriver:
        return StageDriver(self.job_dir(job_id))

    def pipeline_status(self, job_id: str) -> dict:
        job = self.load_job(job_id)
        return self.stage_driver(job_id).pipeline_status(current_stage_id=job.stage_id)

    def begin_pipeline_stage(
        self,
        job_id: str,
        stage_id: str = "",
        *,
        note: str = "",
    ) -> tuple[OearsJob, StageReceipt, dict]:
        """Start a catalog stage (default: first pending). Records STARTED receipt."""
        job = self.load_job(job_id)
        driver = self.stage_driver(job_id)
        if stage_id.strip():
            spec = get_stage(stage_id)
        else:
            pending = driver.first_pending(current_stage_id=job.stage_id)
            if pending is None:
                raise StageDriverError("all pipeline stages already completed")
            spec = pending
        # Ensure job can enter RUNNING for this stage
        if job.state in (JobState.DRAFT, JobState.UNDONE):
            job.qualify()
            self.save_job(job)
            job = self.freeze(job_id, freeze_note=note or "pipeline freeze")
        elif job.state == JobState.QUALIFIED:
            job = self.freeze(job_id, freeze_note=note or "pipeline freeze")

        job = self.start_stage(job_id, spec.stage_id)
        root_hash = ""
        root = Path(job.paper_root)
        if root.is_dir():
            root_hash = tree_sha256(root)
        receipt = StageReceipt.issue(
            job_id=job_id,
            stage_id=spec.stage_id,
            status="STARTED",
            result_token="STAGE_STARTED",
            note=note or f"begin {spec.stage_id}",
            tree_sha256=root_hash,
        )
        driver.append_receipt(receipt)
        status = driver.pipeline_status(current_stage_id=job.stage_id)
        return job, receipt, status

    def complete_pipeline_stage(
        self,
        job_id: str,
        *,
        stage_id: str = "",
        result_token: str = "STAGE_COMPLETED",
        residual_open_ids: list[str] | None = None,
        note: str = "",
        status: str = "COMPLETED",
    ) -> tuple[OearsJob, StageReceipt, dict]:
        """Record stage completion (does not run skill panels)."""
        job = self.load_job(job_id)
        driver = self.stage_driver(job_id)
        sid = (stage_id or job.stage_id or "").strip()
        if not sid:
            raise StageDriverError("stage_id required when job has no active stage")
        spec = get_stage(sid)
        if status not in ("COMPLETED", "SKIPPED", "FAILED"):
            raise StageDriverError("status must be COMPLETED, SKIPPED, or FAILED")
        root_hash = ""
        root = Path(job.paper_root)
        if root.is_dir():
            root_hash = tree_sha256(root)
        residual = list(residual_open_ids or [])
        # Merge residual ids into job (dedupe, preserve order)
        seen = set(job.residual_open_ids)
        for rid in residual:
            if rid and rid not in seen:
                job.residual_open_ids.append(rid)
                seen.add(rid)
        receipt = StageReceipt.issue(
            job_id=job_id,
            stage_id=spec.stage_id,
            status=status,
            result_token=result_token,
            residual_open_ids=residual,
            note=note,
            tree_sha256=root_hash,
        )
        driver.append_receipt(receipt)
        if status == "FAILED":
            job.fail(note=note or f"stage failed: {spec.stage_id}")
        self.save_job(job)
        status_payload = driver.pipeline_status(current_stage_id=job.stage_id)
        return job, receipt, status_payload

    def advance_pipeline(
        self,
        job_id: str,
        *,
        complete_current: bool = True,
        result_token: str = "STAGE_COMPLETED",
        residual_open_ids: list[str] | None = None,
        note: str = "",
    ) -> tuple[OearsJob, dict]:
        """Optionally complete current stage, then begin the next pending stage."""
        job = self.load_job(job_id)
        driver = self.stage_driver(job_id)
        if complete_current and job.stage_id:
            done = driver.completed_stage_ids()
            if job.stage_id not in done:
                job, _, _ = self.complete_pipeline_stage(
                    job_id,
                    stage_id=job.stage_id,
                    result_token=result_token,
                    residual_open_ids=residual_open_ids,
                    note=note or f"complete {job.stage_id} via advance",
                )
        pending = self.stage_driver(job_id).first_pending()
        if pending is None:
            # Pipeline exhausted — complete job if snapshotted/running
            job = self.load_job(job_id)
            if job.state in (JobState.RUNNING, JobState.SNAPSHOTTED, JobState.FROZEN):
                if job.state == JobState.FROZEN:
                    job = self.start_stage(
                        job_id, job.stage_id or "stage_4_release_preflight"
                    )
                job = self.complete(job_id)
            status = self.stage_driver(job_id).pipeline_status(
                current_stage_id=job.stage_id
            )
            status["pipeline_exhausted"] = True
            return job, status
        job, _rec, status = self.begin_pipeline_stage(
            job_id, pending.stage_id, note=note or f"advance to {pending.stage_id}"
        )
        status["pipeline_exhausted"] = False
        status["advanced_to"] = pending.stage_id
        return job, status

    def export_job_zip(
        self,
        job_id: str,
        *,
        max_total_bytes: int = 50 * 1024 * 1024,
    ) -> tuple[OearsJob, ExportReceipt]:
        job = self.load_job(job_id)
        exp_dir = self.job_dir(job_id) / "exports"
        exp_dir.mkdir(parents=True, exist_ok=True)
        dest = exp_dir / f"{job.paper_stem}_{job.job_id[:8]}_package.zip"
        try:
            receipt = export_package_zip(
                paper_root=job.paper_root,
                dest_zip=dest,
                package_id=job.job_id,
                paper_stem=job.paper_stem,
                job_id=job.job_id,
                max_total_bytes=max_total_bytes,
                extra_manifest={
                    "job_state": job.state.value,
                    "stage_id": job.stage_id,
                    "pre_tree_hash": job.pre_tree_hash,
                    "post_tree_hash": job.post_tree_hash,
                },
            )
        except PackageExportError as e:
            raise JobStoreError(str(e)) from e
        meta = exp_dir / f"{receipt.export_id}.json"
        meta.write_text(
            json.dumps(receipt.to_dict(), indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
        return job, receipt
