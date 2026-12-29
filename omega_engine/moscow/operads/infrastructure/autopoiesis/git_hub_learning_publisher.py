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
from omega_engine.moscow.operads.domain.autopoiesis.learning_command_error import LearningCommandError


class GitHubLearningPublisher:
    def __init__(self, repository: str, command_runner=command):
        if not re.fullmatch("[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
            raise ValueError("expected owner/repository")
        self.repository = repository
        self.command = command_runner

    def publish(self, workspace: str, candidate, validation: dict) -> Result[str, AutopoiesisError]:
        try:
            return Ok(self._publish(workspace, candidate, validation))
        except LearningBlocked as error:
            return Err(
                AutopoiesisError(error.message.split(":", 1)[0], error.message, blocked=True)
            )
        except AutopoiesisError as error:
            return Err(error.with_partial(workspace=workspace, publication="UNKNOWN"))
        except (OSError, subprocess.SubprocessError, UnicodeError, json.JSONDecodeError) as error:
            return Err(
                AutopoiesisError(
                    "LEARNING_PUBLICATION_FAILED",
                    str(error),
                    partial={"workspace": workspace, "publication": "UNKNOWN"},
                )
            )

    def _publish(self, workspace: str, candidate, validation: dict) -> str:
        command = self.command
        root = Path(workspace)
        head = command(root, "git", "rev-parse", "HEAD")
        if head != validation["commit"] or command(root, "git", "status", "--porcelain", "-uno"):
            raise AutopoiesisError(
                "LEARNING_PUBLICATION_UNEVALUATED",
                "publication requires the clean evaluated commit",
            )
        remote_url = command(root, "git", "remote", "get-url", "origin")
        expected_urls = {
            f"https://github.com/{self.repository}",
            f"https://github.com/{self.repository}.git",
            f"git@github.com:{self.repository}.git",
        }
        if remote_url not in expected_urls:
            raise LearningBlocked("GITHUB_DESTINATION_DIFFERS_FROM_ORIGIN")
        command(root, "git", "fetch", "origin", "main")
        if command(root, "git", "rev-parse", "HEAD^") != command(
            root, "git", "rev-parse", "origin/main"
        ):
            raise LearningBlocked("BASE_MOVED_REVALIDATION_REQUIRED")
        branch = f"codex/autop-{candidate.lesson_id[:20]}"
        found = json.loads(
            command(
                root,
                "gh",
                "pr",
                "list",
                "--repo",
                self.repository,
                "--head",
                branch,
                "--state",
                "all",
                "--json",
                "url,state,headRefOid,body",
            )
        )
        if found and found[0]["state"] == "MERGED":
            if f"<!-- autop-lesson:{candidate.lesson_id} -->" not in found[0]["body"]:
                raise LearningBlocked("PR_OWNERSHIP_NOT_ESTABLISHED")
            branch += "-" + candidate.candidate_id[:12]
            found = json.loads(
                command(
                    root,
                    "gh",
                    "pr",
                    "list",
                    "--repo",
                    self.repository,
                    "--head",
                    branch,
                    "--state",
                    "all",
                    "--json",
                    "url,state,headRefOid,body",
                )
            )
        remote = command(root, "git", "ls-remote", "origin", f"refs/heads/{branch}")
        remote_head = remote.split()[0] if remote else ""
        if found:
            pr = found[0]
            if pr["state"] != "OPEN":
                raise LearningBlocked("PREVIOUS_PR_CLOSED_REVIEW_REQUIRED")
            if f"<!-- autop-lesson:{candidate.lesson_id} -->" not in pr["body"]:
                raise LearningBlocked("PR_OWNERSHIP_NOT_ESTABLISHED")
            if remote_head != pr["headRefOid"]:
                raise LearningBlocked("PR_HEAD_CHANGED")
            if pr["headRefOid"] == head:
                return pr["url"]
        elif remote_head:
            command(root, "git", "fetch", "origin", f"refs/heads/{branch}")
            registry = json.loads(
                command(
                    root,
                    "git",
                    "show",
                    "FETCH_HEAD:omega_engine_operads/registry/autop_artifacts.json",
                )
            )
            if not any(
                (
                    e.get("lesson_id") == candidate.lesson_id
                    and e.get("candidate_id") == candidate.candidate_id
                    for e in registry
                )
            ):
                raise LearningBlocked("EXISTING_BRANCH_OWNERSHIP_NOT_ESTABLISHED")
        command(
            root,
            "git",
            "push",
            f"--force-with-lease=refs/heads/{branch}:{remote_head}",
            "origin",
            f"HEAD:refs/heads/{branch}",
        )
        body = f"<!-- autop-lesson:{candidate.lesson_id} -->\n{candidate.lesson}\n\n{candidate.rationale}\n\nKind: {candidate.kind}; artifact: {candidate.artifact_id}.\n\nLocally validated commit: `{head}`. Fixed oracle: `{validation['oracle_sha256']}`. Trials per case: {validation['trials']}.\n\nMotivating, held-out applicable, and non-applicable cases passed. This is scoped replay evidence; subsequent production benefit is not yet observed.\n\nCandidate: `{candidate.candidate_id}`. AuthorityEffect: None.\n"
        body_path = (
            Path(command(root, "git", "rev-parse", "--absolute-git-dir")) / "autop-pr-body.md"
        )
        body_path.write_text(body, encoding="utf-8")
        if found:
            command(root, "gh", "pr", "edit", found[0]["url"], "--body-file", str(body_path))
            return found[0]["url"]
        try:
            return command(
                root,
                "gh",
                "pr",
                "create",
                "--repo",
                self.repository,
                "--base",
                "main",
                "--head",
                branch,
                "--title",
                f"AutoP: {candidate.lesson[:100]}",
                "--body-file",
                str(body_path),
            )
        except LearningCommandError:
            recovered = json.loads(
                command(
                    root,
                    "gh",
                    "pr",
                    "list",
                    "--repo",
                    self.repository,
                    "--head",
                    branch,
                    "--state",
                    "open",
                    "--json",
                    "url,headRefOid,body",
                )
            )
            if (
                len(recovered) == 1
                and recovered[0]["headRefOid"] == head
                and (f"<!-- autop-lesson:{candidate.lesson_id} -->" in recovered[0]["body"])
            ):
                return recovered[0]["url"]
            raise
