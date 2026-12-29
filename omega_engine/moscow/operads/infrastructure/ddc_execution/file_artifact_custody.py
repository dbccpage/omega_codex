"""Verify evaluator output through a confined, regular-file handle."""

import hashlib
import os
import stat
from pathlib import Path
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.ddc_execution.operad_domain_error import OperadDomainError
from omega_engine.moscow.operads.domain.ddc_execution.refusal import Refusal
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from .trace_files import guard_path


class FileArtifactCustody:
    def __init__(self, repo_root: Path) -> None:
        self.repo_root = repo_root.absolute()

    def verify(self, path: str, sha256: str) -> Result[None, OperadDomainError]:
        if type(path) is not str or type(sha256) is not str:
            return Err(
                Refusal("MORPHISM_ARTIFACT_UNAVAILABLE", "Output path and digest must be text")
            )
        artifact = Path(path)
        if not artifact.is_absolute():
            artifact = self.repo_root / artifact
        try:
            guard_path(self.repo_root, artifact)
            fd = os.open(
                artifact, os.O_RDONLY | getattr(os, "O_BINARY", 0) | getattr(os, "O_NOFOLLOW", 0)
            )
            digest = hashlib.sha256()
            with os.fdopen(fd, "rb") as handle:
                info = os.fstat(handle.fileno())
                if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
                    return Err(
                        Refusal(
                            "MORPHISM_ARTIFACT_UNAVAILABLE", "Opened artifact has unsafe identity"
                        )
                    )
                while chunk := handle.read(65536):
                    digest.update(chunk)
            if digest.hexdigest() != sha256:
                return Err(
                    Refusal(
                        "MORPHISM_ARTIFACT_UNAVAILABLE",
                        "Artifact digest differs from evaluator observation",
                    )
                )
            return Ok(None)
        except (OSError, TraceError) as exc:
            return Err(Refusal("MORPHISM_ARTIFACT_UNAVAILABLE", f"{path}: {exc}"))
