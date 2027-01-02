"""Host side of the typed check gate (Woland review B8 and B10; VQCC E2, E3, E10).

The Rust binary ``woland_check_gate`` (``omega_woland``) runs the host-selected
verifier under a check-output contract and exits 0 only when the verifier's
stdout receipt holds every declared field. This module does three small
things and nothing else:

- ``gated_operation`` wraps the operator's verifier argv in the gate and returns
  the gate binary and the contract as checker sources, so both are bound by
  SHA-256 at start and re-verified before every recheck.
- ``gated_contract`` recognises a bound gate invocation in an action's command.
- ``resolve_check_allowance`` sizes the host's own allowance for one recheck.
  A gated check gets the contract's declared ``timeout_ms`` plus a grace
  period, so the gate (which kills the verifier's whole process group) always
  fires before the host's own timeout could orphan a generator. An explicit
  allowance below that is refused. An ungated check keeps the old default 60 s.

The decision about the receipt is made in Rust. Python neither parses the
contract's rules nor reads the verifier's receipt. AuthorityEffect: None.
"""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

GATE_ENV = "OMEGA_WOLAND_CHECK_GATE"
GATE_NAMES = frozenset({"woland_check_gate", "woland_check_gate.exe"})
DEFAULT_CHECK_SECONDS = 60
# The gate admits a declared allowance of at most one hour (check_output_gate.rs).
MAX_DECLARED_MS = 3_600_000
GRACE_SECONDS = 30
MAX_HOST_CHECK_SECONDS = MAX_DECLARED_MS // 1000 + GRACE_SECONDS
_DESCRIBE_SECONDS = 30


def gate_binary(explicit: Path | None) -> Path:
    """The gate binary the operator named, or the one ``OMEGA_WOLAND_CHECK_GATE`` names."""
    selected = explicit or (Path(os.environ[GATE_ENV]) if os.environ.get(GATE_ENV) else None)
    if selected is None:
        raise ValueError("CHECK_GATE_BINARY_REQUIRED: pass --check-gate or set " + GATE_ENV)
    path = selected.absolute()
    if path.name not in GATE_NAMES or not path.is_file():
        raise ValueError(f"CHECK_GATE_BINARY_REQUIRED: {path} is not a woland_check_gate binary")
    return path


def gated_operation(gate: Path, contract: Path, operation: tuple[str, ...]):
    """Wrap ``operation`` in the gate; return the command and the files to bind."""
    if not operation or any(type(part) is not str or not part.strip() for part in operation):
        raise ValueError("ACCEPTANCE_BINDING_REQUIRED: the gated verifier needs --check-command")
    contract = contract.absolute()
    if not contract.is_file():
        raise ValueError(f"CHECK_OUTPUT_CONTRACT_UNREADABLE: {contract}")
    describe(str(gate), str(contract))  # refuse an invalid contract before anything is bound
    command = (str(gate), "--contract", str(contract), "--", *operation)
    return command, (gate, contract)


def gated_contract(command) -> tuple[str, str] | None:
    """``(gate, contract)`` when ``command`` is a gate invocation, else None."""
    command = tuple(command)
    if len(command) < 5 or Path(command[0]).name not in GATE_NAMES:
        return None
    if command[1] != "--contract" or command[3] != "--":
        raise ValueError("CHECK_GATE_COMMAND_INVALID: expected GATE --contract PATH -- VERIFIER...")
    return command[0], command[2]


def describe(gate: str, contract: str) -> dict:
    """Ask the gate for the contract's declared allowance; Python parses no rule."""
    completed = subprocess.run([gate, "--contract", contract, "--describe"], capture_output=True,
                               timeout=_DESCRIBE_SECONDS, shell=False, check=False)
    if completed.returncode != 0:
        detail = completed.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError("CHECK_OUTPUT_CONTRACT_INVALID: " + detail)
    described = json.loads(completed.stdout)
    timeout_ms = described.get("timeout_ms") if type(described) is dict else None
    if type(timeout_ms) is not int or not 0 < timeout_ms <= MAX_DECLARED_MS:
        raise ValueError("CHECK_OUTPUT_CONTRACT_INVALID: the gate described no allowance")
    return described


def _require_bound(action, gate: str, contract: str) -> None:
    bound = action.check_source_paths or {}
    missing = sorted(path for path in (gate, contract) if path not in bound)
    if missing:
        raise ValueError("CHECK_GATE_UNBOUND: bind the gate and its contract as checker sources; "
                         "missing: " + ", ".join(missing))


def resolve_check_allowance(action, requested: int | None) -> int:
    """Seconds the host allows one recheck of ``action``; see the module docstring."""
    if requested is not None and (type(requested) is not int
                                  or not 0 < requested <= MAX_HOST_CHECK_SECONDS):
        raise ValueError(f"CHECK_ALLOWANCE_INVALID: give 1..{MAX_HOST_CHECK_SECONDS} seconds")
    gated = gated_contract(action.check_command)
    if gated is None:
        return DEFAULT_CHECK_SECONDS if requested is None else requested
    _require_bound(action, *gated)
    declared_ms = describe(*gated)["timeout_ms"]
    needed = -(-declared_ms // 1000) + GRACE_SECONDS
    if requested is None:
        return needed
    if requested < needed:
        raise ValueError(f"CHECK_ALLOWANCE_BELOW_DECLARED: the bound contract declares {declared_ms} ms; "
                         f"give at least {needed} s so the gate stops its verifier first")
    return requested
