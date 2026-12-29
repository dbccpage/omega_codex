from __future__ import annotations

import fnmatch
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path, PurePosixPath
from omega_engine_operations.use_cases.packaging.sync_cross_host_skills import HOST_SKILL_ROOTS
from omega_engine.moscow.operads.domain.autopoiesis.learning import LearningBlocked, artifact_text_digest
from .git_learning_support import command, git_blob, safe_path
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError


class GitLearningWorkspace:
    def __init__(self, repository: Path, workspaces: Path, *, base_ref: str = "origin/main"):
        self.repository = repository.resolve()
        self.workspaces = workspaces.resolve()
        self.base_ref = base_ref

    def catalog(self, episode, *, allowed_paths=()) -> Result[dict[str, str], AutopoiesisError]:
        try:
            return Ok(self._catalog(episode, allowed_paths=allowed_paths))
        except AutopoiesisError as error:
            return Err(error)
        except (OSError, subprocess.SubprocessError, UnicodeError) as error:
            return Err(AutopoiesisError("LEARNING_CATALOG_FAILED", str(error)))

    def _catalog(self, episode, *, allowed_paths=()) -> dict[str, str]:
        command(self.repository, "git", "fetch", "origin", "main")
        self.proposal_base = command(self.repository, "git", "rev-parse", self.base_ref)
        paths = command(
            self.repository,
            "git",
            "ls-tree",
            "-r",
            "--name-only",
            self.proposal_base,
            "--",
            "omega_engine_operads/rules",
            "omega_engine_operads/skills",
            "omega_engine_operads/workflows",
            "omega_engine_operads/agents",
            "omega_engine/moscow/operads/domain/autopoiesis/profiles",
        ).splitlines()
        paths = [
            p
            for p in paths
            if p.endswith("SKILL.md")
            or any((part in p for part in ("/rules/", "/agents/", "/profiles/", "/workflows/")))
        ]
        scoped = {
            p
            for p in command(
                self.repository, "git", "ls-tree", "-r", "--name-only", self.proposal_base
            ).splitlines()
            if any((fnmatch.fnmatchcase(p, pattern) for pattern in allowed_paths))
        }
        paths = sorted(set(paths) | scoped)
        words = set(
            re.findall(
                "[a-z]{4,}",
                " ".join((*episode.corrections, *episode.errors, *episode.successes)).lower(),
            )
        )
        ranked = sorted(
            paths,
            key=lambda p: (
                p not in scoped,
                -len(words.intersection(re.findall("[a-z]{4,}", p.lower()))),
                p,
            ),
        )
        catalog = {"artifact_paths": "\n".join(paths)}
        for path in ranked[:12]:
            catalog[path] = command(self.repository, "git", "show", f"{self.proposal_base}:{path}")
        self.catalog_paths = set(catalog) - {"artifact_paths"}
        return catalog

    def prepare(self, job_id, candidate, suite) -> Result[Path, AutopoiesisError]:
        try:
            return Ok(self._prepare(job_id, candidate, suite))
        except LearningBlocked as error:
            return Err(
                AutopoiesisError(error.message.split(":", 1)[0], error.message, blocked=True)
            )
        except AutopoiesisError as error:
            return Err(error)
        except (OSError, subprocess.SubprocessError) as error:
            return Err(
                AutopoiesisError(
                    "LEARNING_PREPARE_FAILED",
                    str(error),
                    partial={"workspaces": str(self.workspaces), "creation": "UNKNOWN"},
                )
            )

    def _prepare(self, job_id, candidate, suite) -> Path:
        if not getattr(suite, "allowed_paths", ()):
            raise LearningBlocked("EVALUATION_SCOPE_MISSING")
        for change in candidate.changes:
            safe_path(self.repository, change.path)
            if not any((fnmatch.fnmatchcase(change.path, p) for p in suite.allowed_paths)):
                raise AutopoiesisError(
                    "LEARNING_SCOPE_INVALID",
                    f"candidate changes an unevaluated path: {change.path}",
                )
            if change.path.startswith(
                (
                    ".github/",
                    "omega_engine_operads/registry/workflows/",
                    ".agents/registry/workflows/",
                )
            ):
                raise AutopoiesisError(
                    "LEARNING_SCOPE_INVALID",
                    "candidate cannot add remote CI or executable host catalogs",
                )
            if change.path not in self.catalog_paths and command(
                self.repository,
                "git",
                "ls-tree",
                "--name-only",
                self.proposal_base,
                "--",
                change.path,
            ):
                raise LearningBlocked("EXISTING_ARTIFACT_NOT_READ: " + change.path)
        command(self.repository, "git", "fetch", "origin", "main")
        if command(self.repository, "git", "rev-parse", self.base_ref) != self.proposal_base:
            raise LearningBlocked("BASE_MOVED_SINCE_PROPOSAL")
        self.workspaces.mkdir(parents=True, exist_ok=True)
        sizes = command(self.repository, "git", "ls-tree", "-r", "-l", self.base_ref).splitlines()
        tracked_bytes = sum(
            (int(row.split(None, 4)[3]) for row in sizes if row.split(None, 4)[3].isdigit())
        )
        if shutil.disk_usage(self.workspaces).free < tracked_bytes + 512 * 1024 * 1024:
            raise LearningBlocked("INSUFFICIENT_DISK_FOR_CANDIDATE_CHECKOUT")
        from uuid import uuid4

        path = self.workspaces / f"{job_id[:12]}-{uuid4().hex[:8]}"
        command(self.repository, "git", "worktree", "add", "--detach", str(path), self.base_ref)
        return path

    def apply(self, path: Path, candidate, suite) -> Result[str, AutopoiesisError]:
        changed = []
        try:
            return Ok(self._apply(path, candidate, suite, changed))
        except LearningBlocked as error:
            return Err(
                AutopoiesisError(
                    error.message.split(":", 1)[0],
                    error.message,
                    blocked=True,
                    partial={"workspace": str(path), "written_paths": changed},
                )
            )
        except AutopoiesisError as error:
            return Err(
                error.with_partial(workspace=str(path), written_paths=changed, commit="UNKNOWN")
            )
        except (OSError, subprocess.SubprocessError, UnicodeError, json.JSONDecodeError) as error:
            return Err(
                AutopoiesisError(
                    "LEARNING_APPLY_FAILED",
                    str(error),
                    partial={"workspace": str(path), "written_paths": changed, "commit": "UNKNOWN"},
                )
            )

    def _apply(self, path: Path, candidate, suite, changed) -> str:
        if command(path, "git", "status", "--porcelain", "--untracked-files=no"):
            raise AutopoiesisError(
                "LEARNING_BASELINE_CHANGED", "baseline evaluator changed tracked files"
            )
        for change in candidate.changes:
            target = safe_path(path, change.path)
            if target.exists() and target.read_text(encoding="utf-8") == change.content:
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(change.content.encode("utf-8"))
            changed.append(change.path)
            if change.path.startswith(
                (
                    "omega_engine_operads/skills/",
                    "omega_engine_operads/rules/",
                    "omega_engine_operads/agents/",
                )
            ):
                source_prefix = "omega_engine_operads/"
                suffix = change.path[len(source_prefix) :]
                for host_skills in HOST_SKILL_ROOTS:
                    host = host_skills.split("/")[0]
                    if change.path == f"{host}/{suffix}":
                        continue
                    if not command(path, "git", "ls-files", "--", host):
                        raise AutopoiesisError(
                            "LEARNING_HOST_UNTRACKED", f"untracked host roster entry: {host}"
                        )
                    mirrored = safe_path(path, f"{host}/{suffix}")
                    mirrored.parent.mkdir(parents=True, exist_ok=True)
                    mirrored.write_bytes(change.content.encode("utf-8"))
                    changed.append(f"{host}/{suffix}")
        if not changed:
            raise LearningBlocked("CANDIDATE_HAS_NO_CHANGE")
        registry = path / "omega_engine_operads/registry/autop_artifacts.json"
        entries = json.loads(registry.read_text(encoding="utf-8")) if registry.exists() else []
        if type(entries) is not list or any(
            type(entry) is not dict or type(entry.get("artifact_id")) is not str
            for entry in entries
        ):
            raise AutopoiesisError("LEARNING_REGISTRY_INVALID", "Invalid artifact registry")
        entries = [e for e in entries if e["artifact_id"] != candidate.artifact_id]
        entries.append(
            {
                "artifact_id": candidate.artifact_id,
                "kind": candidate.kind,
                "lesson_id": candidate.lesson_id,
                "candidate_id": candidate.candidate_id,
                "trigger_terms": list(candidate.trigger_terms),
                "files": {
                    c.path: artifact_text_digest(c.content.encode("utf-8"))
                    for c in candidate.changes
                },
            }
        )
        registry.parent.mkdir(parents=True, exist_ok=True)
        registry.write_text(
            json.dumps(sorted(entries, key=lambda e: e["artifact_id"]), indent=2) + "\n",
            encoding="utf-8",
        )
        changed.append("omega_engine_operads/registry/autop_artifacts.json")
        for host_skills in HOST_SKILL_ROOTS:
            relative = host_skills.split("/")[0] + "/registry/autop_artifacts.json"
            if not command(path, "git", "ls-files", "--", host_skills):
                raise AutopoiesisError(
                    "LEARNING_HOST_UNTRACKED", f"untracked host roster entry: {host_skills}"
                )
            target = safe_path(path, relative)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(
                json.dumps(sorted(entries, key=lambda e: e["artifact_id"]), indent=2) + "\n",
                encoding="utf-8",
            )
            changed.append(relative)
        packages = sorted(
            {p.split("/")[2] for p in changed if p.startswith("omega_engine_operads/skills/")}
        )
        if packages:
            command(
                path,
                sys.executable,
                "-m",
                "omega_engine_operations.controllers.skill_mirror_cli",
                "--root",
                str(path),
                "--skills",
                ",".join(packages),
            )
            command(
                path,
                sys.executable,
                "omega_engine_operations/use_cases/packaging/sync_cross_host_skills.py",
                "--check",
                "--skills",
                ",".join(packages),
            )
            command(
                path,
                sys.executable,
                "omega_engine/moscow/operads/skill_operad/skill_compiler/budget_gate.py",
                "--skills",
                ",".join(packages),
            )
            roots = [f"{host}/{package}" for host in HOST_SKILL_ROOTS for package in packages]
            changed.extend(command(path, "git", "diff", "--name-only", "--", *roots).splitlines())
            changed.extend(
                command(
                    path, "git", "ls-files", "--others", "--exclude-standard", "--", *roots
                ).splitlines()
            )
        command(path, "git", "add", "--", *sorted(set(changed)))
        command(path, "git", "diff", "--cached", "--check")
        command(path, "git", "commit", "-m", f"AutoP: {candidate.lesson[:100]}")
        return command(path, "git", "rev-parse", "HEAD")

    def verify(self, path: Path, revision: str) -> Result[None, AutopoiesisError]:
        try:
            self._verify(path, revision)
            return Ok(None)
        except AutopoiesisError as error:
            return Err(error)
        except (OSError, subprocess.SubprocessError) as error:
            return Err(AutopoiesisError("LEARNING_VERIFY_FAILED", str(error)))

    def _verify(self, path: Path, revision: str) -> None:
        if command(path, "git", "rev-parse", "HEAD") != revision:
            raise AutopoiesisError(
                "LEARNING_COMMIT_MOVED", "candidate commit moved during evaluation"
            )
        if command(path, "git", "status", "--porcelain", "--untracked-files=no"):
            raise AutopoiesisError(
                "LEARNING_EVALUATION_MUTATED", "evaluation mutated candidate files"
            )
