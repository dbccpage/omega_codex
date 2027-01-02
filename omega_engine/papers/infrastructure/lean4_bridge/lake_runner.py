"""Hermetic Lean 4 Lake Runner and Axiom Auditor.

Enforces fail-closed verification receipts, distinct outcome statuses,
and eliminates non-falsifiable text-search fallbacks.
"""

from __future__ import annotations

import re
import subprocess
import tempfile
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any, Dict, Optional, Set

from ...domain.ports.lean4_verifier_port import Lean4VerifierPort

STANDARD_LEAN4_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
_LEAN_SORRY_TOKEN_RE = re.compile(r"\b(?:sorry|sorryAx|admit)\b")


def _strip_lean_comments(source: str) -> str:
    """Strip nested Lean block comments (/- ... -/) and line comments (-- ...)."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_string:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_string = False
                i += 1
                continue
            if ch == '"':
                in_string = True
                i += 1
                continue
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
                continue
            if ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    i += 1
                continue
            out.append(ch)
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def _contains_lean_sorry_token(source: str) -> bool:
    """Return True if uncommented Lean source contains sorry, sorryAx, or admit tokens."""
    return bool(_LEAN_SORRY_TOKEN_RE.search(_strip_lean_comments(source)))


class LeanVerificationStatus(str, Enum):
    """Explicit typed outcomes for Lean 4 execution."""
    UNAVAILABLE_TOOLCHAIN = "UNAVAILABLE_TOOLCHAIN"
    TIMEOUT = "TIMEOUT"
    MODULE_NOT_FOUND = "MODULE_NOT_FOUND"
    COMPILATION_FAILED = "COMPILATION_FAILED"
    VERIFIED_WITH_EVIDENCE = "VERIFIED_WITH_EVIDENCE"


@dataclass(frozen=True)
class LeanVerificationReceipt:
    """Proof-carrying machine receipt for Lean 4 module elaboration."""
    status: LeanVerificationStatus
    module_path: str
    return_code: Optional[int]
    stdout: str
    stderr: str
    text_lint_contains_sorry: bool
    is_verified: bool

    def as_dict(self) -> Dict[str, Any]:
        return {
            "status": self.status.value,
            "module_path": self.module_path,
            "return_code": self.return_code,
            "stdout": self.stdout,
            "stderr": self.stderr,
            "text_lint_contains_sorry": self.text_lint_contains_sorry,
            "is_verified": self.is_verified,
        }


class LakeProofRunner(Lean4VerifierPort):
    """Executes Lake env lean checks and audits theorem axiom dependencies.
    
    Fail-closed gate: if Lake is missing or elaboration fails, verification
    strictly returns False (or an explicit UNAVAILABLE_TOOLCHAIN receipt).
    Source-text substring matching is treated purely as an advisory static lint
    and NEVER as proof of theorem compilation or axiom totality.
    """

    def __init__(self, workspace_root: Optional[Path] = None, timeout_seconds: int = 30) -> None:
        if workspace_root is None:
            self.workspace_root = Path(__file__).resolve().parents[3]
        else:
            self.workspace_root = workspace_root
        self.lean_dir = self.workspace_root / "lean4"
        self.timeout_seconds = timeout_seconds

    def text_lint_module(self, module_path: str) -> Dict[str, Any]:
        """Performs a purely static text scan of the module.
        
        This is an advisory preflight lint; it carries AuthorityEffect: None
        and is NOT a substitute for formal Lake compiler elaboration.
        """
        p = Path(module_path)
        if not p.is_absolute():
            p = self.workspace_root / p
        if not p.exists():
            return {
                "exists": False,
                "contains_sorry": False,
                "line_count": 0,
                "authority_effect": "None",
                "lint_only": True,
            }
        content = p.read_text(encoding="utf-8", errors="replace")
        has_sorry = _contains_lean_sorry_token(content)
        return {
            "exists": True,
            "contains_sorry": has_sorry,
            "line_count": len(content.splitlines()),
            "authority_effect": "None",
            "lint_only": True,
            "compilation_verified": False,
        }

    def verify_module_detailed(self, module_path: str) -> LeanVerificationReceipt:
        """Executes lake env lean and returns an exhaustive, typed verification receipt."""
        p = Path(module_path)
        if not p.is_absolute():
            p = self.workspace_root / p
        if not p.exists():
            return LeanVerificationReceipt(
                status=LeanVerificationStatus.MODULE_NOT_FOUND,
                module_path=str(module_path),
                return_code=None,
                stdout="",
                stderr=f"Module file not found: {p}",
                text_lint_contains_sorry=False,
                is_verified=False,
            )

        lint = self.text_lint_module(module_path)
        contains_sorry = lint["contains_sorry"]

        cwd = self.lean_dir if self.lean_dir.exists() else self.workspace_root
        try:
            res = subprocess.run(
                ["lake", "env", "lean", str(p)],
                cwd=str(cwd),
                capture_output=True,
                text=True,
                timeout=self.timeout_seconds,
            )
            passed = (res.returncode == 0) and not contains_sorry
            status = (
                LeanVerificationStatus.VERIFIED_WITH_EVIDENCE
                if passed
                else LeanVerificationStatus.COMPILATION_FAILED
            )
            return LeanVerificationReceipt(
                status=status,
                module_path=str(module_path),
                return_code=res.returncode,
                stdout=res.stdout,
                stderr=res.stderr,
                text_lint_contains_sorry=contains_sorry,
                is_verified=passed,
            )
        except FileNotFoundError:
            # Lake toolchain is absent on this host: strictly fail-closed!
            return LeanVerificationReceipt(
                status=LeanVerificationStatus.UNAVAILABLE_TOOLCHAIN,
                module_path=str(module_path),
                return_code=None,
                stdout="",
                stderr="Lean 4 / Lake executable was not found on system PATH. Compilation unverified.",
                text_lint_contains_sorry=contains_sorry,
                is_verified=False,
            )
        except subprocess.TimeoutExpired:
            return LeanVerificationReceipt(
                status=LeanVerificationStatus.TIMEOUT,
                module_path=str(module_path),
                return_code=None,
                stdout="",
                stderr=f"Lean 4 compilation timed out after {self.timeout_seconds} seconds.",
                text_lint_contains_sorry=contains_sorry,
                is_verified=False,
            )

    def verify_module(self, module_path: str) -> bool:
        """Fail-closed: Returns True ONLY IF Lake compiles with returncode 0 without sorry."""
        receipt = self.verify_module_detailed(module_path)
        return receipt.is_verified

    def audit_axioms(self, module_path: str, theorem_name: str) -> Set[str]:
        """Audits the exact axiom dependencies of theorem_name via Lean 4 environment.
        
        Fail-closed rules:
        - Missing file -> {"UNRESOLVED_MODULE"}
        - Theorem absent from file -> {"THEOREM_NOT_FOUND"}
        - File contains sorry -> returns {"sorry"}
        - Lake missing on host -> returns {"UNAVAILABLE_TOOLCHAIN"} (NEVER returns assumed standard axioms)
        - Compilation failure or timeout -> returns {"COMPILATION_FAILED"} or {"TIMEOUT"}
        - Successful execution -> parses exact `#print axioms` dependency output
        """
        p = Path(module_path)
        if not p.is_absolute():
            p = self.workspace_root / p
        if not p.exists():
            return {"UNRESOLVED_MODULE"}

        if not self.check_theorem_exists(module_path, theorem_name):
            return {"THEOREM_NOT_FOUND"}

        content = p.read_text(encoding="utf-8", errors="replace")
        if _contains_lean_sorry_token(content):
            return {"sorry"}

        cwd = self.lean_dir if self.lean_dir.exists() else self.workspace_root
        query_code = f"import {p.stem}\n#print axioms {theorem_name}\n"
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".lean", delete=False, dir=str(cwd), encoding="utf-8"
        ) as tmp:
            tmp.write(query_code)
            tmp_path = Path(tmp.name)

        try:
            res = subprocess.run(
                ["lake", "env", "lean", str(tmp_path)],
                cwd=str(cwd),
                capture_output=True,
                text=True,
                timeout=self.timeout_seconds,
            )
            if res.returncode != 0:
                res2 = subprocess.run(
                    ["lake", "env", "lean", "--run", str(p)],
                    cwd=str(cwd),
                    capture_output=True,
                    text=True,
                    timeout=self.timeout_seconds,
                )
                if res2.returncode != 0:
                    return {"COMPILATION_FAILED"}
                combined_out = res2.stdout + "\n" + res2.stderr
            else:
                combined_out = res.stdout + "\n" + res.stderr

            if _LEAN_SORRY_TOKEN_RE.search(combined_out):
                return {"sorryAx"}

            match = re.search(r"depends on axioms:\s*\[(.*?)\]", combined_out)
            if match:
                raw_axioms = match.group(1).strip()
                if not raw_axioms:
                    return set()
                return {ax.strip() for ax in raw_axioms.split(",") if ax.strip()}

            if "does not depend on any axioms" in combined_out:
                return set()

            return {"UNPARSED_AXIOMS_OUTPUT"}
        except FileNotFoundError:
            return {"UNAVAILABLE_TOOLCHAIN"}
        except subprocess.TimeoutExpired:
            return {"TIMEOUT"}
        finally:
            if tmp_path.exists():
                try:
                    tmp_path.unlink()
                except OSError:
                    pass

    def check_theorem_exists(self, module_path: str, theorem_name: str) -> bool:
        p = Path(module_path)
        if not p.is_absolute():
            p = self.workspace_root / p
        if not p.exists():
            return False

        content = p.read_text(encoding="utf-8", errors="replace")
        pattern = rf"\b(theorem|lemma|def)\s+{re.escape(theorem_name)}\b"
        return bool(re.search(pattern, content))
