"""Sandboxed Lake 4 Verification Adapter (U17).

Executes sandboxed Lean 4 builds, statement elaboration harnesses, and axiom audits.
AuthorityEffect: None.
"""

from __future__ import annotations

import os
import hashlib
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
from collections.abc import Callable
from typing import Any

from omega_engine_operating_system.adapters.rust_host.ffi import (
    Err,
    Ok,
    Refusal,
    Result,
)
from omega_engine_pfp.domain.lean_bridge.models import (
    LeanVerificationRequest,
    LeanVerificationReceipt,
)
from omega_engine_pfp.domain.ports.lean_port import LeanVerifierPort
from omega_engine_pfp.ffi import RustSymbolGameHost, get_default_host


def _build_kernel_census_script(check_names: list[str]) -> str:
    checks_literal = "[" + ", ".join(f"`{name}" for name in check_names) + "]"
    return (
        "import Lean\n"
        "open Lean\n\n"
        "partial def collectAxioms (env : Environment) (root : Name) : List Name :=\n"
        "  let rec visit (todo : List Name) (visited : NameSet) (acc : List Name) : List Name :=\n"
        "    match todo with\n"
        "    | [] => acc.reverse\n"
        "    | n :: rest =>\n"
        "      if visited.contains n then\n"
        "        visit rest visited acc\n"
        "      else\n"
        "        let visited := visited.insert n\n"
        "        match env.find? n with\n"
        "        | none => visit rest visited acc\n"
        "        | some (.axiomInfo _) => visit rest visited (n :: acc)\n"
        "        | some ci =>\n"
        "          let used := ci.getUsedConstantsAsSet.toList\n"
        "          visit (used ++ rest) visited acc\n"
        "  visit [root] {} []\n\n"
        "def main : IO Unit := do\n"
        '  initSearchPath (← findSysroot) [System.FilePath.mk ".lake/build/lib/lean", System.FilePath.mk "."]\n'
        "  let envVerify ← importModules #[{ module := `Verify }] {}\n"
        f"  for checkName in ({checks_literal} : List Name) do\n"
        "    let axioms := collectAxioms envVerify checkName\n"
        '    IO.println s!"AXIOMS:{checkName}:{String.intercalate "," (axioms.map toString)}"\n'
    )


def _build_type_eq_script(check_names: list[str]) -> str:
    checks_literal = "[" + ", ".join(f"`{name}" for name in check_names) + "]"
    return (
        "import Lean\n"
        "open Lean\n\n"
        "partial def checkConstantsMatch (envV envC : Environment) (todo : List Name) (visited : NameSet) : Bool :=\n"
        "  match todo with\n"
        "  | [] => true\n"
        "  | n :: rest =>\n"
        "    if visited.contains n then\n"
        "      checkConstantsMatch envV envC rest visited\n"
        "    else\n"
        "      let visited := visited.insert n\n"
        "      match envV.find? n, envC.find? n with\n"
        "      | some ciV, some ciC =>\n"
        "        if ciV.type != ciC.type || ciV.value? != ciC.value? then\n"
        "          false\n"
        "        else\n"
        "          let used := ciC.getUsedConstantsAsSet.toList\n"
        "          checkConstantsMatch envV envC (used ++ rest) visited\n"
        "      | _, _ => false\n\n"
        "def main : IO Unit := do\n"
        '  initSearchPath (← findSysroot) [System.FilePath.mk ".lake/build/lib/lean", System.FilePath.mk "."]\n'
        "  let envVerify ← importModules #[{ module := `Verify }] {}\n"
        "  let envClean ← importModules #[{ module := `_CleanObligation }] {}\n"
        f"  for checkName in ({checks_literal} : List Name) do\n"
        "    let eq := match envVerify.find? checkName, envClean.find? checkName with\n"
        "      | some ciV, some ciC =>\n"
        "        ciV.type == ciC.type && checkConstantsMatch envVerify envClean ciC.type.getUsedConstants.toList {}\n"
        "      | _, _ => false\n"
        '    IO.println s!"TYPE_EQ:{checkName}:{eq}"\n'
    )


def default_kernel_census_extractor(
    *,
    lake: Path,
    pkg: Path,
    check_names: list[str],
    timeout_seconds: int = 60,
    **_kwargs: Any,
) -> Result[dict[str, list[str]], Refusal]:
    """Replay compiled Verify.olean with leanchecker and extract kernel axioms directly from Environment."""
    olean_dir = pkg / ".lake" / "build" / "lib" / "lean"
    olean_dir.mkdir(parents=True, exist_ok=True)
    verify_olean = olean_dir / "Verify.olean"
    census_script = pkg / "_JudgeKernelCensus.lean"
    try:
        compile_proc = subprocess.run(
            [str(lake), "env", "lean", "-o", ".lake/build/lib/lean/Verify.olean", "Verify.lean"],
            cwd=pkg,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            shell=False,
        )
        if compile_proc.returncode != 0:
            return Err(
                Refusal(
                    "KERNEL_CENSUS_BUILD_FAILED",
                    "Failed to compile Verify.olean for kernel axiom census",
                )
            )
        replay_proc = subprocess.run(
            [str(lake), "env", "leanchecker", "Verify"],
            cwd=pkg,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            shell=False,
        )
        if replay_proc.returncode != 0:
            return Err(
                Refusal(
                    "KERNEL_REPLAY_FAILED",
                    "leanchecker failed to replay compiled Verify.olean",
                )
            )
        census_script.write_text(_build_kernel_census_script(check_names), encoding="utf-8")
        census_proc = subprocess.run(
            [str(lake), "env", "lean", "--run", "_JudgeKernelCensus.lean"],
            cwd=pkg,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            shell=False,
        )
        if census_proc.returncode != 0:
            return Err(
                Refusal(
                    "KERNEL_CENSUS_EXTRACTION_FAILED",
                    "Independent kernel axiom census script failed",
                )
            )
        stdout = (
            census_proc.stdout.decode("utf-8", errors="replace")
            if isinstance(census_proc.stdout, bytes)
            else (census_proc.stdout or "")
        )
        census: dict[str, list[str]] = {}
        for raw_line in stdout.splitlines():
            line = raw_line.strip()
            if line.startswith("AXIOMS:"):
                parts = line.split(":", 2)
                if len(parts) == 3:
                    decl_name = parts[1].strip()
                    axioms_raw = parts[2].strip()
                    census[decl_name] = (
                        [a.strip() for a in axioms_raw.split(",") if a.strip()]
                        if axioms_raw
                        else []
                    )
        return Ok(census)
    except subprocess.TimeoutExpired:
        return Err(Refusal("TIMEOUT", f"Kernel axiom census timed out after {timeout_seconds}s"))
    except OSError as exc:
        return Err(Refusal("LEAN_TOOLCHAIN_UNAVAILABLE", str(exc)))
    finally:
        census_script.unlink(missing_ok=True)
        verify_olean.unlink(missing_ok=True)


def default_type_equality_checker(
    *,
    lake: Path,
    pkg: Path,
    required_declarations: tuple[tuple[str, str], ...] | list[tuple[str, str]],
    check_names: list[str],
    trusted_prelude: str = "",
    timeout_seconds: int = 60,
    **_kwargs: Any,
) -> Result[dict[str, bool], Refusal]:
    """Re-elaborate each obligation in a clean file without candidate imports and compare kernel types."""
    olean_dir = pkg / ".lake" / "build" / "lib" / "lean"
    olean_dir.mkdir(parents=True, exist_ok=True)
    verify_olean = olean_dir / "Verify.olean"
    clean_lean = pkg / "_CleanObligation.lean"
    clean_olean = olean_dir / "_CleanObligation.olean"
    type_script = pkg / "_JudgeTypeEqCheck.lean"
    try:
        compile_verify = subprocess.run(
            [str(lake), "env", "lean", "-o", ".lake/build/lib/lean/Verify.olean", "Verify.lean"],
            cwd=pkg,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            shell=False,
        )
        if compile_verify.returncode != 0:
            return Ok({name: False for name in check_names})

        clean_lines = ["-- Auto-generated Judge Clean Obligation Harness (no candidate import)"]
        if trusted_prelude.strip():
            clean_lines.append(trusted_prelude.strip())
        for check_name, (_claimed_name, statement) in zip(check_names, required_declarations):
            clean_lines.append(f"axiom {check_name} : {statement}")
        clean_lean.write_text("\n".join(clean_lines) + "\n", encoding="utf-8")

        compile_clean = subprocess.run(
            [
                str(lake),
                "env",
                "lean",
                "-o",
                ".lake/build/lib/lean/_CleanObligation.olean",
                "_CleanObligation.lean",
            ],
            cwd=pkg,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            shell=False,
        )
        if compile_clean.returncode != 0:
            return Ok({name: False for name in check_names})

        type_script.write_text(_build_type_eq_script(check_names), encoding="utf-8")
        type_proc = subprocess.run(
            [str(lake), "env", "lean", "--run", "_JudgeTypeEqCheck.lean"],
            cwd=pkg,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            shell=False,
        )
        if type_proc.returncode != 0:
            return Ok({name: False for name in check_names})

        stdout = (
            type_proc.stdout.decode("utf-8", errors="replace")
            if isinstance(type_proc.stdout, bytes)
            else (type_proc.stdout or "")
        )
        verdicts: dict[str, bool] = {}
        for raw_line in stdout.splitlines():
            line = raw_line.strip()
            if line.startswith("TYPE_EQ:"):
                parts = line.split(":", 2)
                if len(parts) == 3:
                    verdicts[parts[1].strip()] = parts[2].strip().lower() == "true"
        return Ok(verdicts)
    except subprocess.TimeoutExpired:
        return Err(Refusal("TIMEOUT", f"Clean-type equality check timed out after {timeout_seconds}s"))
    except OSError as exc:
        return Err(Refusal("LEAN_TOOLCHAIN_UNAVAILABLE", str(exc)))
    finally:
        clean_lean.unlink(missing_ok=True)
        clean_olean.unlink(missing_ok=True)
        type_script.unlink(missing_ok=True)
        verify_olean.unlink(missing_ok=True)


_ELABORATION_EXECUTION_SURFACES = frozenset({"run_tac", "run_elab", "run_meta"})


def _refuse_elaboration_surfaces(
    findings: Any,
) -> Result[LeanVerificationReceipt, Refusal] | None:
    """Refuse tactic and metaprogram execution before this process starts Lake."""
    if not isinstance(findings, list):
        return None
    surfaced = tuple(
        finding
        for finding in findings
        if isinstance(finding, dict)
        and finding.get("construct") in _ELABORATION_EXECUTION_SURFACES
    )
    if not surfaced:
        return None
    return Ok(
        LeanVerificationReceipt(
            status="FAIL",
            build_success=False,
            harness_elaborated=False,
            axioms_by_declaration=(),
            forbidden_findings=surfaced,
            refusal_code="FORBIDDEN_CONSTRUCT_DETECTED",
            details="Elaboration execution surface refused before Lean starts",
        )
    )


class LakeSandboxAdapter(LeanVerifierPort):
    """Sandboxed execution harness for checking submitted Lean 4 packages."""

    def __init__(
        self,
        host: RustSymbolGameHost | None = None,
        lake_binary: str | Path | None = None,
        timeout_seconds: int = 60,
        *,
        process_observer: Callable[[dict[str, Any]], None] | None = None,
        verify_toolchain: bool = False,
        kernel_census_extractor: Callable[..., Result[dict[str, list[str]], Refusal]]
        | None = default_kernel_census_extractor,
        type_equality_checker: Callable[..., Result[dict[str, bool], Refusal]]
        | None = default_type_equality_checker,
    ) -> None:
        self._host = host if host is not None else get_default_host()
        self._lake_binary = str(lake_binary) if lake_binary is not None else None
        self._timeout_seconds = timeout_seconds
        self._process_observer = process_observer
        self._verify_toolchain = verify_toolchain
        # Independent second checker (c041): the kernel axiom census replays the compiled
        # environment with lean4checker so the gate no longer trusts re-parsed `#print axioms`
        # stdout (confirmed B1 forgery); the type-equality checker re-elaborates each obligation
        # in a clean file with no candidate import and compares the submission constant's type
        # (Attack A). Both are injected so the mechanics live with a different author; the gate
        # enforces their verdicts fail-closed. When a `require_*` flag is set and no matching
        # checker is wired, the native auditor refuses rather than silently weakening.
        self._kernel_census_extractor = kernel_census_extractor
        self._type_equality_checker = type_equality_checker

    def verify(
        self,
        request: LeanVerificationRequest,
        package_path: Path,
    ) -> Result[LeanVerificationReceipt, Refusal]:
        """Verify a Lean 4 submission package against required declarations and axiom policy."""
        if self._process_observer is not None or self._verify_toolchain:
            return self._verify_observed(request, package_path)
        return self._verify_legacy(request, package_path)

    def _verify_observed(
        self,
        request: LeanVerificationRequest,
        package_path: Path,
    ) -> Result[LeanVerificationReceipt, Refusal]:
        """Capture actual processes and reject changes to the selected package."""
        resolved = self._lake_binary if self._lake_binary is not None else shutil.which("lake")
        if resolved is None or not Path(resolved).is_file():
            return Err(
                Refusal("LEAN_TOOLCHAIN_UNAVAILABLE", "Selected Lake executable is unavailable")
            )
        lake = Path(resolved).resolve()
        if not package_path.is_dir():
            return Err(
                Refusal("PACKAGE_PATH_NOT_FOUND", "Selected package directory is unavailable")
            )

        def digest(raw: bytes) -> str:
            return "sha256:" + hashlib.sha256(raw).hexdigest()

        def emit(event: dict[str, Any]) -> None:
            if self._process_observer is not None:
                self._process_observer(event)

        with tempfile.TemporaryDirectory(prefix="lean_verify_") as tmpdir:
            pkg = Path(tmpdir) / "pkg"
            shutil.copytree(package_path, pkg)
            sources = []
            try:
                for path in sorted(pkg.rglob("*.lean")):
                    if ".lake" not in path.relative_to(pkg).parts:
                        sources.append(
                            {
                                "file": path.relative_to(pkg).as_posix(),
                                "content": path.read_bytes().decode("utf-8"),
                            }
                        )
            except (OSError, UnicodeError) as exc:
                return Err(Refusal("SOURCE_READ_ERROR", str(exc)))
            modules = [
                Path(entry["file"]).with_suffix("").as_posix().replace("/", ".")
                for entry in sources
                if entry["file"] not in ("lakefile.lean", "Verify.lean")
            ]
            if not modules:
                return Err(
                    Refusal(
                        "LEAN_SOURCE_MODULES_UNAVAILABLE", "No submitted Lean modules to verify"
                    )
                )
            scan = self._host.lean_scan_sources(
                sources=sources,
                forbidden_constructs=request.forbidden_set,
                reserved_identifiers=request.reserved_identifiers,
            )
            if scan.is_err:
                return Err(scan.unwrap_err())
            raw_scan = scan.unwrap()
            findings = raw_scan.get("result", raw_scan).get("findings", [])
            refused = _refuse_elaboration_surfaces(findings)
            if refused is not None:
                return refused
            lines = ["-- Auto-generated Judge Verification Harness", "import " + " ".join(modules)]
            check_names = []
            for index, (name, statement) in enumerate(request.required_declarations, 1):
                check_name = f"judge_check_{index}"
                check_names.append(check_name)
                lines.extend(
                    (f"theorem {check_name} : {statement} := {name}", f"#print axioms {check_name}")
                )
            harness = ("\n".join(lines) + "\n").encode("utf-8")
            (pkg / "Verify.lean").write_bytes(harness)
            protected = sorted(
                {entry["file"] for entry in sources} | {"Verify.lean", "lean-toolchain"}
            )

            def manifest() -> list[list[str]]:
                return [[name, digest((pkg / name).read_bytes())] for name in protected]

            try:
                original_manifest = manifest()
                original_lake = digest(lake.read_bytes())
            except OSError as exc:
                return Err(Refusal("SOURCE_READ_ERROR", str(exc)))
            emit(
                {
                    "kind": "verification_context",
                    "package_manifest": original_manifest,
                    "harness_source_hex": harness.hex(),
                    "harness_source_sha256": digest(harness),
                }
            )

            def unchanged() -> bool:
                try:
                    return (
                        manifest() == original_manifest
                        and digest(lake.read_bytes()) == original_lake
                    )
                except OSError:
                    return False

            def run(
                label: str, argv: list[str]
            ) -> Result[subprocess.CompletedProcess[bytes], Refusal]:
                if not unchanged():
                    return Err(
                        Refusal(
                            "LEAN_SOURCE_CHANGED", "Selected package or Lake executable changed"
                        )
                    )
                started = time.time_ns() // 1_000_000
                try:
                    proc = subprocess.run(
                        argv,
                        cwd=pkg,
                        capture_output=True,
                        text=False,
                        timeout=self._timeout_seconds,
                        shell=False,
                    )
                except subprocess.TimeoutExpired as exc:
                    out, err = exc.stdout, exc.stderr
                    emit(
                        {
                            "kind": "process",
                            "process": {
                                "label": label,
                                "argv": argv,
                                "cwd": str(pkg),
                                "exit_code": None,
                                "stdout_hex": out.hex() if out is not None else None,
                                "stdout_sha256": digest(out) if out is not None else None,
                                "stderr_hex": err.hex() if err is not None else None,
                                "stderr_sha256": digest(err) if err is not None else None,
                                "started_at_ms": started,
                                "completed_at_ms": None,
                                "direct_child_completed": False,
                                "shell": False,
                            },
                        }
                    )
                    return Err(
                        Refusal("TIMEOUT", f"{label} timed out after {self._timeout_seconds}s")
                    )
                except OSError as exc:
                    return Err(Refusal("LEAN_TOOLCHAIN_UNAVAILABLE", str(exc)))
                completed = time.time_ns() // 1_000_000
                emit(
                    {
                        "kind": "process",
                        "process": {
                            "label": label,
                            "argv": argv,
                            "cwd": str(pkg),
                            "exit_code": proc.returncode,
                            "stdout_hex": proc.stdout.hex(),
                            "stdout_sha256": digest(proc.stdout),
                            "stderr_hex": proc.stderr.hex(),
                            "stderr_sha256": digest(proc.stderr),
                            "started_at_ms": started,
                            "completed_at_ms": completed,
                            "direct_child_completed": True,
                            "shell": False,
                        },
                    }
                )
                if not unchanged():
                    return Err(
                        Refusal(
                            "LEAN_SOURCE_CHANGED",
                            "Selected package or Lake executable changed after execution",
                        )
                    )
                return Ok(proc)

            if self._verify_toolchain:
                version_result = run("toolchain", [str(lake), "env", "lean", "--version"])
                if version_result.is_err:
                    return Err(version_result.unwrap_err())
                version_proc = version_result.unwrap()
                try:
                    version = re.search(
                        r"Lean \(version ([^,\s]+)", version_proc.stdout.decode("utf-8")
                    )
                except UnicodeError as exc:
                    return Err(Refusal("LEAN_TOOLCHAIN_VERSION_INVALID", str(exc)))
                expected = request.toolchain_pin.removeprefix("leanprover/lean4:v")
                if (
                    version_proc.returncode != 0
                    or version is None
                    or not request.toolchain_pin.startswith("leanprover/lean4:v")
                    or version[1] != expected
                ):
                    return Err(
                        Refusal(
                            "LEAN_TOOLCHAIN_VERSION_MISMATCH",
                            "Measured Lean version differs from selected toolchain",
                        )
                    )
            build_result = run(
                "build", [str(lake), "build", *(f"+{module}:olean" for module in modules)]
            )
            if build_result.is_err:
                return Err(build_result.unwrap_err())
            build_success = build_result.unwrap().returncode == 0
            harness_elaborated = False
            axioms_output = ""
            if build_success:
                elaborate = run("elaborate", [str(lake), "env", "lean", "Verify.lean"])
                if elaborate.is_err:
                    return Err(elaborate.unwrap_err())
                proc = elaborate.unwrap()
                harness_elaborated = proc.returncode == 0
                try:
                    axioms_output = proc.stdout.decode("utf-8") + "\n" + proc.stderr.decode("utf-8")
                except UnicodeError as exc:
                    return Err(Refusal("LEAN_OUTPUT_ENCODING_INVALID", str(exc)))
            # Independent second checker (c041): kernel axiom census and clean-type equality.
            # Run only once the build and harness elaborated, so the compiled environment exists;
            # a checker that errors fails closed. The native auditor enforces the `require_*`
            # pins even when a checker is absent, so an operator cannot be silently downgraded.
            kernel_axiom_census: dict[str, list[str]] | None = None
            type_equality: dict[str, bool] | None = None
            if build_success and harness_elaborated:
                if self._kernel_census_extractor is not None and (
                    request.require_kernel_census
                    or self._kernel_census_extractor is not default_kernel_census_extractor
                ):
                    census_kwargs: dict[str, Any] = {
                        "lake": lake,
                        "pkg": pkg,
                        "modules": modules,
                        "check_names": check_names,
                        "run": run,
                    }
                    if self._kernel_census_extractor is default_kernel_census_extractor:
                        census_kwargs["timeout_seconds"] = self._timeout_seconds
                    census_result = self._kernel_census_extractor(**census_kwargs)
                    if census_result.is_err:
                        return Err(census_result.unwrap_err())
                    kernel_axiom_census = census_result.unwrap()
                if self._type_equality_checker is not None and (
                    request.require_type_equality
                    or self._type_equality_checker is not default_type_equality_checker
                ):
                    type_kwargs: dict[str, Any] = {
                        "lake": lake,
                        "pkg": pkg,
                        "required_declarations": request.required_declarations,
                        "check_names": check_names,
                        "run": run,
                    }
                    if self._type_equality_checker is default_type_equality_checker:
                        type_kwargs["trusted_prelude"] = request.trusted_prelude
                        type_kwargs["timeout_seconds"] = self._timeout_seconds
                    type_result = self._type_equality_checker(**type_kwargs)
                    if type_result.is_err:
                        return Err(type_result.unwrap_err())
                    type_equality = type_result.unwrap()
            audit = self._host.lean_audit_report(
                axioms_output=axioms_output,
                policy=request.axiom_policy,
                required_declarations=check_names,
                build_success=build_success,
                harness_elaborated=harness_elaborated,
                forbidden_findings=findings,
                kernel_axiom_census=kernel_axiom_census,
                require_kernel_census=request.require_kernel_census,
                type_equality_by_declaration=type_equality,
                require_type_equality=request.require_type_equality,
            )
            if audit.is_err:
                return Err(audit.unwrap_err())
            raw_audit = audit.unwrap()
            report = raw_audit.get("result", raw_audit)
            axioms = report.get("axioms_by_declaration", {})
            status, refusal = report.get("status", "FAIL"), report.get("refusal_code")
            if refusal is None and build_success and harness_elaborated:
                if any(name not in axioms for name in check_names):
                    status, refusal = "FAIL", "AXIOM_CENSUS_INCOMPLETE"
                elif any(set(axioms[name]) - set(request.axiom_policy) for name in check_names):
                    status, refusal = "FAIL", "AXIOM_POLICY_VIOLATION"
            return Ok(
                LeanVerificationReceipt(
                    status=status,
                    build_success=build_success,
                    harness_elaborated=harness_elaborated,
                    axioms_by_declaration=tuple(
                        (name, tuple(values)) for name, values in axioms.items()
                    ),
                    forbidden_findings=tuple(report.get("forbidden_findings", ())),
                    refusal_code=refusal,
                    details=report.get("details"),
                    authority_effect="None",
                )
            )

    def _verify_legacy(
        self, request: LeanVerificationRequest, package_path: Path,
    ) -> Result[LeanVerificationReceipt, Refusal]:
        resolved_lake = self._lake_binary or shutil.which("lake")
        if not resolved_lake or not os.path.exists(resolved_lake):
            return Err(
                Refusal(
                    code="LEAN_TOOLCHAIN_UNAVAILABLE",
                    message="Lake executable not found on host or sandbox environment",
                )
            )

        if not package_path.exists():
            return Err(
                Refusal(
                    code="PACKAGE_PATH_NOT_FOUND",
                    message=f"Package directory does not exist: {package_path}",
                )
            )

        # 1. Collect all .lean sources and scan with host action
        source_entries = []
        for p in sorted(package_path.rglob("*.lean")):
            if ".lake" in p.relative_to(package_path).parts:
                continue
            try:
                content = p.read_text(encoding="utf-8")
                rel_path = p.relative_to(package_path).as_posix()
                source_entries.append({"file": rel_path, "content": content})
            except Exception as e:
                return Err(
                    Refusal(
                        code="SOURCE_READ_ERROR",
                        message=f"Failed to read source {p}: {e}",
                    )
                )

        modules = [
            Path(entry["file"]).with_suffix("").as_posix().replace("/", ".")
            for entry in source_entries
            if entry["file"] not in ("lakefile.lean", "Verify.lean")
        ]
        if not modules:
            return Err(Refusal(code="LEAN_SOURCE_MODULES_UNAVAILABLE", message="No submitted Lean modules to verify"))

        scan_outcome = self._host.lean_scan_sources(
            sources=source_entries,
            forbidden_constructs=request.forbidden_set,
            reserved_identifiers=request.reserved_identifiers,
        )
        if scan_outcome.is_err:
            return Err(scan_outcome.unwrap_err())

        raw_scan = scan_outcome.unwrap()
        scan_report = raw_scan.get("result", raw_scan)
        findings = scan_report.get("findings", [])
        refused = _refuse_elaboration_surfaces(findings)
        if refused is not None:
            return refused

        # 2. Build in sandboxed temp directory
        with tempfile.TemporaryDirectory(prefix="lean_verify_") as tmpdir:
            work_dir = Path(tmpdir)
            shutil.copytree(package_path, work_dir / "pkg", dirs_exist_ok=True)
            pkg_dir = work_dir / "pkg"

            # 3. Write judge harness Verify.lean
            harness_lines = [
                "-- Auto-generated Judge Verification Harness",
            ]
            # A Lake package may have no default target. Build and import every
            # submitted module explicitly; lakefile.lean is configuration and
            # Verify.lean is reserved for this judge-owned harness.
            harness_lines.append("import " + " ".join(modules))

            check_names = []
            for idx, (claimed_name, hidden_statement) in enumerate(request.required_declarations, start=1):
                check_name = f"judge_check_{idx}"
                check_names.append(check_name)
                harness_lines.append(f"theorem {check_name} : {hidden_statement} := {claimed_name}")
                harness_lines.append(f"#print axioms {check_name}")

            harness_path = pkg_dir / "Verify.lean"
            harness_path.write_text("\n".join(harness_lines) + "\n", encoding="utf-8")

            # 4. Run lake build
            try:
                build_proc = subprocess.run(
                    [resolved_lake, "build", *(f"+{module}:olean" for module in modules)],
                    cwd=pkg_dir,
                    capture_output=True,
                    text=True,
                    timeout=self._timeout_seconds,
                )
                build_success = build_proc.returncode == 0
            except subprocess.TimeoutExpired:
                return Err(
                    Refusal(
                        code="TIMEOUT",
                        message=f"Lake build timed out after {self._timeout_seconds}s",
                    )
                )
            except Exception:
                build_success = False

            # 5. Run lake env lean Verify.lean
            axioms_output = ""
            harness_elaborated = False
            if build_success:
                try:
                    lean_proc = subprocess.run(
                        [resolved_lake, "env", "lean", "Verify.lean"],
                        cwd=pkg_dir,
                        capture_output=True,
                        text=True,
                        timeout=self._timeout_seconds,
                    )
                    harness_elaborated = lean_proc.returncode == 0
                    axioms_output = (lean_proc.stdout or "") + "\n" + (lean_proc.stderr or "")
                except subprocess.TimeoutExpired:
                    return Err(
                        Refusal(
                            code="TIMEOUT",
                            message=f"Lean elaboration timed out after {self._timeout_seconds}s",
                        )
                    )
                except Exception:
                    harness_elaborated = False

            # 5b. Independent second checker (c041): kernel axiom census and clean-type equality.
            kernel_axiom_census: dict[str, list[str]] | None = None
            type_equality: dict[str, bool] | None = None
            if build_success and harness_elaborated:
                lake_path = Path(resolved_lake).resolve()
                if self._kernel_census_extractor is not None and (
                    request.require_kernel_census
                    or self._kernel_census_extractor is not default_kernel_census_extractor
                ):
                    census_kwargs: dict[str, Any] = {
                        "lake": lake_path,
                        "pkg": pkg_dir,
                        "modules": modules,
                        "check_names": check_names,
                        "run": None,
                    }
                    if self._kernel_census_extractor is default_kernel_census_extractor:
                        census_kwargs["timeout_seconds"] = self._timeout_seconds
                    census_result = self._kernel_census_extractor(**census_kwargs)
                    if census_result.is_err:
                        return Err(census_result.unwrap_err())
                    kernel_axiom_census = census_result.unwrap()
                if self._type_equality_checker is not None and (
                    request.require_type_equality
                    or self._type_equality_checker is not default_type_equality_checker
                ):
                    type_kwargs: dict[str, Any] = {
                        "lake": lake_path,
                        "pkg": pkg_dir,
                        "required_declarations": request.required_declarations,
                        "check_names": check_names,
                        "run": None,
                    }
                    if self._type_equality_checker is default_type_equality_checker:
                        type_kwargs["trusted_prelude"] = request.trusted_prelude
                        type_kwargs["timeout_seconds"] = self._timeout_seconds
                    type_result = self._type_equality_checker(**type_kwargs)
                    if type_result.is_err:
                        return Err(type_result.unwrap_err())
                    type_equality = type_result.unwrap()

            # 6. Dispatch to native Rust auditor
            audit_outcome = self._host.lean_audit_report(
                axioms_output=axioms_output,
                policy=request.axiom_policy,
                required_declarations=check_names,
                build_success=build_success,
                harness_elaborated=harness_elaborated,
                forbidden_findings=findings,
                kernel_axiom_census=kernel_axiom_census,
                require_kernel_census=request.require_kernel_census,
                type_equality_by_declaration=type_equality,
                require_type_equality=request.require_type_equality,
            )
            if audit_outcome.is_err:
                return Err(audit_outcome.unwrap_err())

            raw_audit = audit_outcome.unwrap()
            audit_report = raw_audit.get("result", raw_audit)

            axioms_map = tuple(
                (k, tuple(v))
                for k, v in audit_report.get("axioms_by_declaration", {}).items()
            )

            receipt = LeanVerificationReceipt(
                status=audit_report.get("status", "FAIL"),
                build_success=audit_report.get("build_success", False),
                harness_elaborated=audit_report.get("harness_elaborated", False),
                axioms_by_declaration=axioms_map,
                forbidden_findings=tuple(audit_report.get("forbidden_findings", ())),
                refusal_code=audit_report.get("refusal_code"),
                details=audit_report.get("details"),
                authority_effect="None",
            )
            return Ok(receipt)
