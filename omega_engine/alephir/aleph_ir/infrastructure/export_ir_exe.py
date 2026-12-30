"""Locate and invoke the ExportIR exporter (infrastructure).

AuthorityEffect: None.

Production extraction uses the compiled Lake executable `aleph-export-ir`
(`lake build aleph-export-ir` in `fm/lean`).  The interpreted form
(`lean --run fm/lean/AlephIR/ExportIR.lean`) runs the *same source*; it is
used only when a caller asks for it explicitly (parity tests, or a foreign
`lean` binary whose toolchain the compiled executable cannot read).

Discovery order for the native executable:

1. `ALEPH_EXPORT_IR_BIN` (must name an existing file, else refused);
2. `fm/lean/.lake/build/bin/aleph-export-ir` (`.exe` on Windows).

No silent fallback: when the executable is missing, `exporter_command`
raises `ExporterUnavailable` unless the caller asked for the interpreted
form.
"""
from __future__ import annotations

import hashlib
import os
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
FM_LEAN = REPO_ROOT / "fm" / "lean"
EXPORT_IR_LEAN = FM_LEAN / "AlephIR" / "ExportIR.lean"
ENV_BIN = "ALEPH_EXPORT_IR_BIN"
EXE_NAME = "aleph-export-ir"


class ExporterUnavailable(RuntimeError):
    """The requested exporter form cannot be run here."""


def exe_filename(platform_name: str | None = None) -> str:
    name = os.name if platform_name is None else platform_name
    return EXE_NAME + (".exe" if name == "nt" else "")


def default_exe_path(fm_lean: Path = FM_LEAN, platform_name: str | None = None) -> Path:
    return fm_lean / ".lake" / "build" / "bin" / exe_filename(platform_name)


def locate_native_exporter(environ=None, fm_lean: Path = FM_LEAN,
                           platform_name: str | None = None) -> Path:
    environ = os.environ if environ is None else environ
    override = environ.get(ENV_BIN)
    if override:
        path = Path(override)
        if not path.is_file():
            raise ExporterUnavailable(f"{ENV_BIN}={override} is not a file")
        return path
    path = default_exe_path(fm_lean, platform_name)
    if not path.is_file():
        raise ExporterUnavailable(
            f"native exporter not built: {path} (run `lake build {EXE_NAME}` in {fm_lean})")
    return path


def native_toolchain(fm_lean: Path = FM_LEAN) -> str:
    """Toolchain the native executable is built with (`fm/lean/lean-toolchain`)."""
    return (fm_lean / "lean-toolchain").read_text(encoding="utf-8").strip()


def _toolchain_tag(toolchain: str) -> str:
    return toolchain.strip().rsplit(":", 1)[-1]


def exporter_command(*, interpreted: bool = False, lean_bin: str | os.PathLike | None = None,
                     toolchain: str | None = None, environ=None) -> list[str]:
    """Command prefix for the exporter.

    * `interpreted=True`: `<lean_bin or lean> --run ExportIR.lean` (parity,
      compatibility).
    * `toolchain` naming a toolchain other than the native executable's:
      `elan run <toolchain> lean --run ExportIR.lean`, because an `.olean`
      is readable only by its own toolchain.  The receipt then records
      `exporter_mode: interpreted`; nothing is hidden.
    * otherwise the native executable, or `ExporterUnavailable`.
    """
    if interpreted:
        return [str(lean_bin or "lean"), "--run", str(EXPORT_IR_LEAN)]
    if toolchain and _toolchain_tag(toolchain) != _toolchain_tag(native_toolchain()):
        return ["elan", "run", toolchain, "lean", "--run", str(EXPORT_IR_LEAN)]
    return [str(locate_native_exporter(environ))]


def is_interpreted(cmd: list[str]) -> bool:
    return "--run" in cmd


def exporter_identity(cmd: list[str]) -> dict:
    """SHA-256 of what actually runs: the executable, or the interpreted source."""
    interp = is_interpreted(cmd)
    target = Path(cmd[cmd.index("--run") + 1]) if interp else Path(cmd[0])
    mode = "interpreted" if interp else "native"
    digest = None
    if target.is_file():
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
    return {"mode": mode, "path": str(target), "sha256": digest}


def sha256_file(path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def provenance_problems(receipt, module=None, artifact=None, **checks) -> list:
    """Problems with `receipt` for `module` (and the `.olean` at `artifact`).

    Delegates to `export_provenance.validate_receipt`, the one receipt
    validator every consumer uses (ALEPHIR_REFACTOR_002 F02).
    """
    from .export_provenance import validate_receipt
    return validate_receipt(receipt, module=module, artifact=artifact, **checks).problems
