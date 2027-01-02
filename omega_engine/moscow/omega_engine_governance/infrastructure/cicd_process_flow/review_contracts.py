"""Typed contracts and immutable policy for exact-head PR review."""

from __future__ import annotations

import os
import re
import tempfile
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Final

from omega_engine_operations.domain import cicd as protocol

PREFLIGHT_ACTOR = "LocalPreflightRunner"
EXPECTED_GITHUB_REPOSITORY: Final = "dbccpage/anomalon"
REQUIRED_CHECKS: Final = ("locus", "local_ci")
MAX_CAPTURE_BYTES: Final = 1_048_576
LOCAL_CI_REVIEW_TIMEOUT_SECONDS: Final = 2760.0
LOCAL_CI_VERIFICATION_TIMEOUT_SECONDS: Final = 1200.0
CONTROL_COMMAND_TIMEOUT_SECONDS: Final = 120.0
WORKTREE_COMMAND_TIMEOUT_SECONDS: Final = 600.0
COMMENT_TIMEOUT_SECONDS: Final = 120.0
DEFAULT_RETAINED_AUDIT_ROOT: Path = (
    Path(tempfile.gettempdir()) / "omega-engine-pr-review" / "reports"
)

_LOWER_COMMIT_OID: Final = re.compile(r"^[0-9a-f]{40}$")
_LOWER_SHA256: Final = re.compile(r"^[0-9a-f]{64}$")
_RESULTS_DIGEST_LINE: Final = re.compile(
    r"^OMEGA_LOCAL_CI_RESULTS_SHA256=([0-9a-f]{64})$"
)
_RECEIPT_DIGEST_LINE: Final = re.compile(
    r"^OMEGA_LOCAL_CI_RECEIPT_SHA256=([0-9a-f]{64})$"
)
_PASS_VERDICTS: Final = frozenset(
    {
        protocol.LocalCiVerdict.PREFLIGHT_PASS.value,
        protocol.LocalCiVerdict.PREFLIGHT_PASS_WITH_ADVISORY_FINDINGS.value,
    }
)
_FORBIDDEN_GIT_ENV_EXACT: Final = frozenset(
    {
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_ATTR_SOURCE",
        "GIT_CEILING_DIRECTORIES",
        "GIT_COMMON_DIR",
        "GIT_CONFIG",
        "GIT_CONFIG_COUNT",
        "GIT_CONFIG_GLOBAL",
        "GIT_CONFIG_NOSYSTEM",
        "GIT_CONFIG_PARAMETERS",
        "GIT_CONFIG_SYSTEM",
        "GIT_DIR",
        "GIT_DISCOVERY_ACROSS_FILESYSTEM",
        "GIT_EXTERNAL_DIFF",
        "GIT_INDEX_FILE",
        "GIT_NAMESPACE",
        "GIT_OBJECT_DIRECTORY",
        "GIT_REPLACE_REF_BASE",
        "GIT_SHALLOW_FILE",
        "GIT_WORK_TREE",
    }
)
_FORBIDDEN_GIT_ENV_PREFIXES: Final = (
    "GIT_CONFIG_KEY_",
    "GIT_CONFIG_VALUE_",
)

LOCAL_CI_BYPASS_ENV_PREFIXES = ("OMEGA_SKIP_",)
LOCAL_CI_BYPASS_ENV_EXACT = (
    "OMEGA_STRICT_INDEX_GATE",
    "OMEGA_DUAL_HOME_ALLOW_BOOTSTRAP",
    "OMEGA_IMPACTED_GATE",
)
_PYTHON_INJECTION_ENV_EXACT: Final = frozenset(
    {
        "PYTHONBREAKPOINT",
        "PYTHONCASEOK",
        "PYTHONEXECUTABLE",
        "PYTHONHOME",
        "PYTHONINSPECT",
        "PYTHONPATH",
        "PYTHONPLATLIBDIR",
        "PYTHONPROFILEIMPORTTIME",
        "PYTHONSTARTUP",
        "PYTHONUSERBASE",
        "PYTHONWARNINGS",
        "PYTEST_ADDOPTS",
        "PYTEST_CURRENT_TEST",
        "PYTEST_PLUGINS",
    }
)
LOCAL_CI_AUDIT_ENV_FORCE: Final = {
    "PYTHONDONTWRITEBYTECODE": "1",
    "PYTHONHASHSEED": "0",
    **({} if os.name == "nt" else {"PYTHONNOUSERSITE": "1"}),
    "PYTHONUTF8": "1",
    "PYTEST_DISABLE_PLUGIN_AUTOLOAD": "1",
}


class ReviewRefusal(RuntimeError):
    """Typed fail-closed reviewer refusal."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


class CommentDeliveryStatus(str, Enum):
    NOT_REQUESTED = "NOT_REQUESTED"
    SUCCEEDED = "SUCCEEDED"
    FAILED = "FAILED"
    AMBIGUOUS = "AMBIGUOUS"


class CleanupStatus(str, Enum):
    SUCCEEDED = "SUCCEEDED"
    FAILED = "FAILED"


@dataclass(frozen=True, slots=True)
class CommentDeliveryResult:
    status: CommentDeliveryStatus
    attempts: int
    detail: str
    url: str | None = None


@dataclass(frozen=True, slots=True)
class CleanupResult:
    status: CleanupStatus
    path: str
    detail: str


@dataclass(frozen=True, slots=True)
class BoundedProcessResult:
    returncode: int
    stdout: str
    stderr: str
    timed_out: bool = False
    overflow_stream: str | None = None
    termination_attempted: bool = False


@dataclass(frozen=True, slots=True)
class LocalCiReviewerInvocation:
    repository: Path
    trusted_repository: Path
    trusted_head: str
    runner: Path
    interpreter: Path
    expected_head: str
    expected_main: str
    nonce: str
    temporary_directory: Path
    receipt_file: Path
    command: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class ReviewerWorktree:
    root: Path
    path: Path
    repository: Path
    head_oid: str


@dataclass(frozen=True, slots=True)
class TrustedVerifierContext:
    repository: Path
    head_oid: str
    review_module: Path
    protocol_module: Path
    host_module: Path
    evaluator_baseline: tuple[protocol.TrustedEvaluatorAnchorV1, ...]


@dataclass(frozen=True, slots=True)
class LocalCiReviewRequest:
    repository: str | os.PathLike[str]
    trusted_repository: str | os.PathLike[str]
    trusted_head: str
    expected_head: str
    expected_main: str
    timeout_seconds: float = LOCAL_CI_REVIEW_TIMEOUT_SECONDS
