"""Paper verifier subprocess adapter.

AuthorityEffect: None.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path
from typing import Optional

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Err, Ok, Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.boundary import VerifierExecution


def run_verifier(
    paper_dir: Path,
    command: Optional[tuple[str, ...]],
    timeout: float,
) -> Result[VerifierExecution, Refusal]:
    """Execute a paper verifier with its working directory set to the paper folder."""

    argv = command
    if argv is None:
        if (paper_dir / "verify_deposit.py").is_file():
            argv = (sys.executable, "verify_deposit.py")
        elif (paper_dir / "verify.py").is_file():
            argv = (sys.executable, "verify.py")
        else:
            return Err(
                Refusal(
                    code="VERIFIER_SCRIPT_MISSING",
                    message="No verifier script found in {0}".format(paper_dir),
                    locus=str(paper_dir),
                )
            )
    completed = subprocess.run(
        list(argv),
        cwd=paper_dir,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    stdout = completed.stdout if type(completed.stdout) is str else ""
    stderr = completed.stderr if type(completed.stderr) is str else ""
    return Ok(
        VerifierExecution(
            argv=tuple(str(part) for part in argv),
            returncode=completed.returncode,
            stdout=stdout,
            stderr=stderr,
        )
    )


__all__ = ["run_verifier"]
