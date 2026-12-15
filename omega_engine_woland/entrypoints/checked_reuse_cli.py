"""Explicit operator checker invocation for the registered DDC reuse command."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from collections.abc import Callable
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.checked_reuse import (
    CheckedReuseResult,
    FreshReuseCheck,
    TriangleReuseRegistry,
    TriangleTransportResult,
)
from omega_engine_woland.domain.native_gate_check import decode_native_json
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.checked_ddc_reuse import (
    _holds_published_bytes,
    _read,
    apply_checked_ddc_recipe,
    load_checked_reuse_registry,
    registered_reuse_roundtrip_witness,
)
from omega_engine_woland.use_cases.intelligence_digestion.archive_custody import checked_path


def _run_checker(argv: list[str]) -> subprocess.CompletedProcess[bytes]:
    """Run the operator-selected checker directly with captured output and a deadline."""
    return subprocess.run(argv, shell=False, check=False, capture_output=True, timeout=60)


def run_triangle_check(candidate: Path, source: Path, policy: Path, checker: Path) -> subprocess.CompletedProcess[bytes]:
    """Use the maintained checker executable on the actual source or staged target."""
    try:
        return _run_checker([sys.executable, "-B", str(checker), str(candidate), str(source), str(policy)])
    except subprocess.TimeoutExpired as error:
        raise ValueError("TRIANGLE_CHECK_TIMEOUT") from error


def _triangle_reuse(parsed, registry: TriangleReuseRegistry) -> int:
    recipe = next((row for row in registry.recipes if row.recipe_id == parsed.recipe_id), None)
    if recipe is None:
        raise ValueError("UNREGISTERED_RECIPE")
    command: tuple[str, ...] = tuple(parsed.check_command)
    if (len(command) != 6 or Path(command[0]).resolve() != Path(sys.executable).resolve()
            or command[1] != "-B" or Path(command[2]).resolve() != Path(recipe.checker.path).resolve()
            or command[3:] != ("{candidate}", "{source}", "{policy}")):
        raise ValueError("TRIANGLE_CHECK_COMMAND_BINDING_REQUIRED")
    premises = decode_native_json(_read(parsed.premises, max_bytes=65_536))
    captures = []

    def check(candidate, source, policy, checker):
        process = run_triangle_check(candidate, source, policy, checker)
        capture = {"argv": process.args, "exit_status": process.returncode,
                   "stdout_hex": process.stdout.hex(), "stderr_hex": process.stderr.hex(),
                   "stdout_sha256": sha256(process.stdout).hexdigest()}
        captures.append(capture)
        if process.returncode == 0:
            capture["certificate"] = decode_native_json(process.stdout)
        return process

    receipt = {"schema_version": "omega.woland.checked-triangle-reuse-receipt.v2",
               "registry_path": str(parsed.registry.absolute()), "registry_sha256": parsed.registry_sha256,
               "provider_calls": 0, "authority_effect": "None", "checker_captures": captures}
    path = parsed.receipt.absolute()
    checked_path(Path(path.anchor), path)
    if path.resolve() == parsed.output.resolve():
        raise ValueError("REUSE_OUTPUT_RECEIPT_ALIAS")
    with TemporaryDirectory(dir=path.parent, prefix=".checked-receipt-") as directory:
        marker = Path(directory) / "pending"
        reservation = _stage_receipt(marker, {**receipt, "ok": False, "status": "PENDING"})
        os.link(marker, path)

        def publish(staged: Path) -> None:
            if not _holds_published_bytes(marker, path, reservation):
                raise ValueError("REUSE_RECEIPT_RESERVATION_CHANGED")
            os.replace(staged, path)

        def prepare(value: TriangleTransportResult) -> Callable[[], None]:
            ready = Path(directory) / "checked"
            _stage_receipt(ready, {**receipt, "ok": True, "result": value.model_dump(mode="json")})
            return lambda: publish(ready)

        result = apply_checked_ddc_recipe(
            registry_path=parsed.registry, expected_registry_sha256=parsed.registry_sha256,
            recipe_id=parsed.recipe_id, target_seed=parsed.seed, target_premises=premises,
            target_contract_sha256=parsed.contract_sha256, output_path=parsed.output,
            source_check=None, target_check=None, native_support=None, triangle_check=check,
            prepare_triangle_publication=prepare,
        )
        if isinstance(result, Err):
            rejected = Path(directory) / "refused"
            _stage_receipt(rejected, {**receipt, "ok": False,
                           "refusal": {"code": result.error.code, "message": result.error.message}})
            publish(rejected)
        elif not isinstance(result.value, TriangleTransportResult):
            raise ValueError("REUSE_RESULT_PROFILE_MISMATCH")
    ok = isinstance(result, Ok)
    print(json.dumps({"ok": ok, "provider_calls": 0, "receipt": str(path)}))
    return 0 if ok else 1


def _stage_receipt(path: Path, value: dict) -> bytes:
    """Write complete bytes privately so readers see only whole receipt states."""
    raw = (json.dumps(value, sort_keys=True, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return raw


def _write_receipt(path: Path, receipt: dict) -> int:
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(receipt, stream, sort_keys=True, ensure_ascii=False, indent=2)
        stream.write("\n")
    print(json.dumps({"ok": receipt["ok"], "provider_calls": 0, "receipt": str(path.absolute())}))
    return 0 if receipt["ok"] else 1


def execute_reuse(parsed) -> int:
    """A registry supplies data; only the CLI operator supplies checker argv."""
    if parsed.receipt.exists() or parsed.output.exists():
        raise ValueError("REUSE_OUTPUT_EXISTS")
    registry = load_checked_reuse_registry(parsed.registry, parsed.registry_sha256)
    if isinstance(registry, TriangleReuseRegistry):
        return _triangle_reuse(parsed, registry)
    command: tuple[str, ...] = tuple(parsed.check_command)
    if not command or not all(marker in "\n".join(command) for marker in (
            "{candidate}", "{seed}", "{premises_json}")):
        raise ValueError("REUSE_CHECK_COMMAND_BINDING_REQUIRED")
    recipe = next((row for row in registry.recipes if row.recipe_id == parsed.recipe_id), None)
    if recipe is None:
        raise ValueError("UNREGISTERED_RECIPE")
    raw_premises = parsed.premises.read_bytes()
    if len(raw_premises) > 65_536:
        raise ValueError("REUSE_PREMISES_TOO_LARGE")
    premises = decode_native_json(raw_premises)
    captures = []

    def check(path: Path, seed: str, current_premises: dict):
        substitutions = {"{candidate}": str(path), "{seed}": seed,
            "{premises_json}": json.dumps(current_premises, sort_keys=True, ensure_ascii=False),
            "{contract}": recipe.source_task.contract.path if seed == recipe.source_task.seed
                          else recipe.target_task.contract.path}
        argv = []
        for argument in command:
            argv.append(re.sub(r"\{(?:candidate|seed|premises_json|contract)\}",
                lambda matched: substitutions[matched.group()], argument))
        completed = _run_checker(argv)
        captures.append({"argv": argv, "exit_status": completed.returncode,
            "stdout_hex": completed.stdout.hex(), "stderr_hex": completed.stderr.hex(),
            "stdout_sha256": sha256(completed.stdout).hexdigest(),
            "stderr_sha256": sha256(completed.stderr).hexdigest(),
            "authority_effect": "None", "authenticated": False})
        if completed.returncode != 0:
            raise ValueError("REUSE_CHECKER_REFUSED")
        observed = decode_native_json(completed.stdout)
        if type(observed) is not dict or "output_sha256" in observed:
            raise ValueError("REUSE_CHECKER_OUTPUT_SHAPE")
        # The host binds actual captured bytes; the child cannot hash a reply
        # containing its own output digest or attest to its own transport.
        return FreshReuseCheck.model_validate_json(json.dumps({**observed,
            "output_sha256": sha256(completed.stdout).hexdigest()}))

    result = apply_checked_ddc_recipe(registry_path=parsed.registry,
        expected_registry_sha256=parsed.registry_sha256, recipe_id=parsed.recipe_id,
        target_seed=parsed.seed, target_premises=premises,
        target_contract_sha256=parsed.contract_sha256, output_path=parsed.output,
        source_check=check, target_check=check, native_support=DefaultNativeOperationPort())
    receipt = {"provider_calls": 0, "checker_captures": captures,
        "registry_path": str(parsed.registry.absolute()), "registry_sha256": parsed.registry_sha256,
        "authority_effect": "None"}
    if isinstance(result, Err):
        receipt.update(ok=False, refusal={"code": result.error.code, "message": result.error.message})
    elif isinstance(result, Ok) and isinstance(result.value, CheckedReuseResult):
        receipt.update(ok=True, result=result.value.model_dump(mode="json"),
            roundtrip=registered_reuse_roundtrip_witness(registry_path=parsed.registry,
                expected_registry_sha256=parsed.registry_sha256, recipe_id=parsed.recipe_id,
                result=result.value, native_support=DefaultNativeOperationPort()))
    else:
        raise ValueError("REUSE_RESULT_PROFILE_MISMATCH")
    return _write_receipt(parsed.receipt, receipt)
