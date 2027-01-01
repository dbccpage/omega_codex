"""GitHub pull-request metadata observation adapter."""

from __future__ import annotations

import json
import time
from dataclasses import dataclass
from pathlib import Path

from .review_contracts import (
    CONTROL_COMMAND_TIMEOUT_SECONDS,
    EXPECTED_GITHUB_REPOSITORY,
    MAX_CAPTURE_BYTES,
    ReviewRefusal,
)
from .review_environment import github_environment
from .review_process import BoundedProcessRequest, run_bounded_process
from .review_runtime import _require_commit_oid, _resolve_host_executable


@dataclass(frozen=True, slots=True)
class PrMetadata:
    number: str
    title: str
    head_ref_name: str
    head_oid: str
    base_ref_name: str
    base_oid: str
    url: str


def validate_pr_metadata(value: object, *, requested_number: str) -> PrMetadata:
    if not isinstance(value, dict):
        raise ReviewRefusal("INVALID_GITHUB_METADATA", "gh response is not an object")
    _require_metadata_fields(value)
    number = str(value["number"])
    if number != requested_number:
        raise ReviewRefusal(
            "GITHUB_PR_MISMATCH", f"observed PR {number} != requested {requested_number}"
        )
    if value["baseRefName"] != "main":
        raise ReviewRefusal(
            "GITHUB_BASE_REF_MISMATCH",
            f"baseRefName must be 'main', got {value['baseRefName']!r}",
        )
    for field in ("title", "headRefName", "url"):
        if not isinstance(value[field], str):
            raise ReviewRefusal("INVALID_GITHUB_METADATA", f"{field} must be a string")
    expected_url = (
        f"https://github.com/{EXPECTED_GITHUB_REPOSITORY}/pull/{requested_number}"
    )
    if value["url"] != expected_url:
        raise ReviewRefusal(
            "GITHUB_REPOSITORY_MISMATCH",
            f"observed PR URL {value['url']!r} != expected {expected_url!r}",
        )
    return PrMetadata(
        number=number,
        title=value["title"],
        head_ref_name=value["headRefName"],
        head_oid=_require_commit_oid(value["headRefOid"], field="headRefOid"),
        base_ref_name="main",
        base_oid=_require_commit_oid(value["baseRefOid"], field="baseRefOid"),
        url=value["url"],
    )


def _require_metadata_fields(value: dict[object, object]) -> None:
    required = (
        "number", "title", "headRefName", "headRefOid",
        "baseRefName", "baseRefOid", "url",
    )
    missing = [key for key in required if value.get(key) is None or value.get(key) == ""]
    if missing:
        raise ReviewRefusal(
            "MISSING_GITHUB_METADATA", "missing fields: " + ", ".join(missing)
        )


def fetch_pr_metadata(repository: Path, pr_number: str) -> PrMetadata:
    gh = _resolve_host_executable(
        "gh", repository=repository, search_path=True, label="gh"
    )
    result = run_bounded_process(
        BoundedProcessRequest(
            command=(
                str(gh), "pr", "view", pr_number, "--repo",
                EXPECTED_GITHUB_REPOSITORY, "--json",
                "number,title,headRefName,headRefOid,url,baseRefName,baseRefOid",
            ),
            cwd=repository,
            env=github_environment(),
            deadline=time.monotonic() + CONTROL_COMMAND_TIMEOUT_SECONDS,
        )
    )
    if result.timed_out:
        raise ReviewRefusal(
            "GITHUB_OBSERVATION_TIMEOUT", "gh pr view exceeded its bounded deadline"
        )
    if result.overflow_stream:
        raise ReviewRefusal(
            "GITHUB_OBSERVATION_OVERFLOW",
            f"gh pr view exceeded {MAX_CAPTURE_BYTES} bytes on {result.overflow_stream}",
        )
    if result.returncode != 0:
        raise ReviewRefusal(
            "GITHUB_OBSERVATION_FAILED",
            f"gh pr view exited {result.returncode}: {result.stderr[:400]}",
        )
    try:
        payload = json.loads(result.stdout)
    except json.JSONDecodeError as error:
        raise ReviewRefusal("INVALID_GITHUB_METADATA", str(error)) from error
    return validate_pr_metadata(payload, requested_number=pr_number)
