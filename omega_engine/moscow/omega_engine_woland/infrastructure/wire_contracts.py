"""Source-bound replay of nine individually versioned producer/consumer contracts.

The native targets execute their real typed and JSON readers against retained
producer vectors. This tool records current consumer execution. It does not
describe an old upstream executable as a fresh upstream build.
AuthorityEffect: None.
"""

from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path
from typing import Any

from omega_engine_governance.infrastructure.cicd_process_flow.review_process import (
    BoundedProcessRequest,
    run_bounded_process,
)

BASE_REVISION = "ca4f799c44d96df8cd5d6f7efd96f00783821597"
MANIFEST_SCHEMA = "woland.wire-pair-contracts.v1"
REPORT_SCHEMA = "woland.wire-pair-report.v1"
MANIFEST_PATH = "omega_engine_woland/documentation/wire_pair_contracts.v1.json"
_NATIVE_ROOT = "omega_engine/crates_rs"
_PAIR_SPECS: tuple[tuple[str, str, tuple[str, ...], str, tuple[str, ...], dict[str, str]], ...] = (
    ("runtime", "omega_symbol_game_runtime", ("pfp_task_turn",),
     "tests/omega_symbol_game_runtime/fixtures/pfp_task_turn_v1.json",
     ("PreparedTaskTurn::prepare", "PreparedTaskTurn::check", "PreparedTaskTurn::replay"),
     {"woland-seat-string-v1": "woland-seat-string-v1", "adversary-seat-string-v1": "adversary-seat-string-v1"}),
    ("symbol-game", "omega_symbol_game", ("public-native-invoke",),
     "tests/omega_symbol_game/invoke_contract.rs",
     ("RustSymbolGameHost.invoke_runtime", "RuntimeRequestV1::from_value",
      "dispatch_runtime_request", "native invoke"), {}),
    ("intergates", "omega_woland", ("source_contract_intergates", "exact_wire"),
     "tests/omega_woland/source_contract_intergates.rs",
     ("intergates::evaluate", "Rational::deserialize", "rational"),
     {"AUTHORIZED": "CHECK_PASSED", "CHECK_PASSED": "CHECK_PASSED", "CHECK_FAILED": "CHECK_FAILED"}),
    ("eis", "omega_epistemic_immune_system", ("signal_gate_parity",),
     "tests/omega_epistemic_immune_system/fixtures/python_signal_gate_v1.json",
     ("CategorizedDangerEvidence::new", "CategorizedDangerEvidence::from_bytes", "CategorizedDangerEvidence::from_json"), {}),
    ("pciv", "omega_prompt_civilization", ("prompt_family_parity",),
     "tests/omega_prompt_civilization/fixtures/python_prompt_family_v1.json",
     ("decode_family", "validate_family", "Shape::from_text"),
     {"Repaired": "Repaired", "saved_unevidenced_Repaired": "FAMILY_REPAIRED_UNEVIDENCED"}),
    ("operads", "omega_operads", ("planar_parity",),
     "tests/omega_operads/fixtures/python_planar_v1.json",
     ("OperadOperation::new", "OperadOperation::from_json", "OperadOperation::deserialize"), {}),
    ("canon", "omega_operad_canon", ("wire_reader",),
     "omega_operad_canon/src/lib.rs",
     ("OperadColour::from_name", "OperadColour::deserialize", "OperadColour::as_str"), {}),
    ("pfp-operads", "pfp_operads", ("host", "wire_reader"),
     "pfp_operads/tests/host.rs",
     ("host::check", "host::respond", "Datum::parse", "Datum::canonical"), {}),
    ("pfp-immune", "pfp_immune", ("wire_reader",),
     "pfp_immune/src/main.rs",
     ("decide", "handle_decide", "pfp_immune decide --input"), {}),
)
_PRODUCERS = ("pfp_runtime", "pfp", "core_adversary", "core_epistemic_immune_system",
              "core_prompt_civilization", "core_operads", "core_operad_canon",
              "pfp_operads", "pfp_immune")


def _git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "--no-replace-objects", *args],
                                   cwd=root, timeout=60)


def _unique_object(items: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in items:
        if key in result:
            raise ValueError("WIRE_PAIR_CONTRACT_MISMATCH: duplicate key")
        result[key] = value
    return result


def expected_wire_pair_contracts(root: Path) -> dict[str, Any]:
    pairs = []
    for spec, upstream in zip(_PAIR_SPECS, _PRODUCERS, strict=True):
        pair, crate, targets, producer_path, readers, normalization = spec
        path = f"{_NATIVE_ROOT}/{producer_path}"
        producer_bytes = _git(root, "show", f"{BASE_REVISION}:{path}")
        pairs.append({
            "pair": pair, "consumer_crate": crate, "producer_crate": upstream,
            "owner": "anomalon:" + crate,
            "reader_profile": f"woland.wire-pair.{pair}.v1",
            "producer_revision": BASE_REVISION, "producer_path": path,
            "producer_sha256": hashlib.sha256(producer_bytes).hexdigest(),
            "producer_evidence": ("SOURCE_PINNED_SAVED_VECTORS" if path.endswith(".json")
                                  else "SOURCE_PINNED_CONTRACT_CASES"),
            "targets": list(targets), "consumers": list(readers),
            "normalization": dict(normalization),
        })
    return {"schema_version": MANIFEST_SCHEMA, "authority_effect": "None", "pairs": pairs}


def load_wire_pair_contracts(
    root: Path, *, manifest_path: Path | None = None,
) -> dict[str, Any]:
    root = root.resolve(strict=True)
    raw = (manifest_path or root / MANIFEST_PATH).read_bytes()
    manifest = json.loads(raw, object_pairs_hook=_unique_object)
    if manifest != expected_wire_pair_contracts(root):
        raise ValueError("WIRE_PAIR_CONTRACT_MISMATCH: version, source, dialect or row set")
    for row in manifest["pairs"]:
        if row["producer_path"].endswith(".json"):
            observed = hashlib.sha256((root / row["producer_path"]).read_bytes()).hexdigest()
            if observed != row["producer_sha256"]:
                raise ValueError("WIRE_PAIR_PRODUCER_CHANGED: " + row["pair"])
    return manifest


def _consumer_sources(root: Path) -> dict[str, str]:
    paths: set[Path] = {
        root / "omega_engine_operating_system/adapters/rust_host/ffi.py",
        root / "omega_engine_woland/infrastructure/wire_contracts.py",
    }
    for _, crate, _, _, _, _ in _PAIR_SPECS:
        owner = root / _NATIVE_ROOT / crate
        paths.update(owner.rglob("*.rs"))
        paths.add(owner / "Cargo.toml")
        paths.update((root / _NATIVE_ROOT / "tests" / crate).rglob("*.rs"))
    return {path.relative_to(root).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(paths)}


def _run_native_command(
    command: list[str], *, cwd: Path, seconds: int, log: Path,
) -> tuple[Any, bytes]:
    result = run_bounded_process(BoundedProcessRequest(
        command=tuple(command), cwd=cwd, env=os.environ.copy(),
        deadline=time.monotonic() + seconds,
    ))
    raw = (result.stdout + result.stderr).encode("utf-8")
    log.write_bytes(raw)
    if result.timed_out or result.overflow_stream:
        raise ValueError("WIRE_PAIR_CONSUMER_BOUNDED_REFUSAL: " + log.name)
    if result.returncode != 0:
        raise ValueError("WIRE_PAIR_CONSUMER_FAILED: " + raw[-2000:].decode(errors="replace"))
    return result, raw


def _test_executable(stdout: str, target: str) -> Path:
    artifacts = []
    for line in stdout.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if (row.get("reason") == "compiler-artifact"
                and row.get("executable") is not None
                and row["target"]["name"] == target
                and "test" in row["target"]["kind"]):
            artifacts.append(Path(row["executable"]))
    if len(artifacts) != 1 or not artifacts[0].is_file():
        raise ValueError("WIRE_PAIR_TEST_ARTIFACT_UNBOUND: " + target)
    return artifacts[0].resolve()


def _public_symbol_game_cases(output_dir: Path) -> list[dict[str, Any]]:
    from omega_engine_operating_system.adapters.rust_host.ffi import (
        RustSymbolGameHost,
        locate_host_binary,
    )
    from omega_engine_operations.domain.rop.result import Err

    location = locate_host_binary(None, RustSymbolGameHost.BINARY_NAME)
    if isinstance(location, Err):
        raise ValueError("WIRE_PAIR_NATIVE_HOST_UNAVAILABLE")
    binary = location.value.binary.resolve(strict=True)
    with binary.open("rb") as stream:
        binary_sha256 = hashlib.file_digest(stream, "sha256").hexdigest()
    path = output_dir / "symbol-game-public-native-invoke.log"
    records: list[dict[str, Any]] = []

    def retain(label: str, raw_in: bytes, raw_out: bytes, raw_error: bytes, exit_code: int) -> Any:
        records.append({
            "case": label, "exit": exit_code,
            "stdin_base64": base64.b64encode(raw_in).decode("ascii"),
            "stdout_base64": base64.b64encode(raw_out).decode("ascii"),
            "stderr_base64": base64.b64encode(raw_error).decode("ascii"),
        })
        path.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
        if exit_code != 0:
            raise ValueError("WIRE_PAIR_NATIVE_HOST_EXIT: " + label)
        decoded = json.loads(raw_out, object_pairs_hook=_unique_object)
        if (decoded["schema_version"] != "omega.symbol-game.runtime-outcome.v1"
                or decoded["authority_effect"] != "None"):
            raise ValueError("WIRE_PAIR_NATIVE_OUTCOME_MISMATCH: " + label)
        return decoded

    observed: list[Any] = []
    with RustSymbolGameHost(binary=binary, timeout_seconds=60, use_daemon=False,
                            process_observer=observed.append) as host:
        checked = host.invoke_runtime("canonical_wire", 9007199254740993)
    if isinstance(checked, Err) or len(observed) != 1:
        raise ValueError("WIRE_PAIR_NATIVE_FFI_REFUSED")
    capture = observed[0]
    decoded = retain("ffi-current", capture["stdin_bytes"], capture["stdout_bytes"],
                     capture["stderr_bytes"], capture["exit_code"])
    expected_wire = ["omega-canonical-v1", "int", "9007199254740993"]
    if (decoded["success"] is not True or decoded["action"] != "canonical_wire"
            or decoded["error"] is not None or decoded["result"] != expected_wire
            or checked.value != decoded):
        raise ValueError("WIRE_PAIR_NATIVE_POSITIVE_MISMATCH")
    cases: tuple[tuple[str, str, str, int | dict[str, Any], str | None], ...] = (
        ("binary-current", "omega.symbol-game.runtime-request.v1", "canonical_wire",
         9007199254740993, None),
        ("unknown-operation", "omega.symbol-game.runtime-request.v1", "w03_unknown_operation",
         {}, "unsupported runtime action: w03_unknown_operation"),
        ("unsupported-version", "omega.symbol-game.runtime-request.v999", "provider_http",
         {}, "RUNTIME_REQUEST_SCHEMA_MISMATCH: expected omega.symbol-game.runtime-request.v1, got omega.symbol-game.runtime-request.v999"),
    )
    for label, schema, action, payload, expected_error in cases:
        request = {"schema_version": schema, "action": action, "payload": payload}
        raw = json.dumps(request).encode("utf-8")
        process = subprocess.run([str(binary), "invoke"], input=raw, capture_output=True,
                                 timeout=60, check=False)
        result = retain(label, raw, process.stdout, process.stderr, process.returncode)
        if result["action"] != action or result["error"] != expected_error:
            raise ValueError("WIRE_PAIR_NATIVE_CASE_MISMATCH: " + label)
        if expected_error is None:
            if result["success"] is not True or result["result"] != expected_wire:
                raise ValueError("WIRE_PAIR_NATIVE_POSITIVE_MISMATCH")
        elif result["success"] is not False or result["result"] is not None:
            raise ValueError("WIRE_PAIR_NATIVE_REFUSAL_MISSING: " + label)
    return [{
        "target": "public-native-invoke", "runner": "EXISTING_PUBLIC_NATIVE_HOST",
        "exit": 0, "passed": len(records), "failed": 0, "ignored": 0,
        "log": path.name, "output_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "executable": str(binary), "executable_sha256": binary_sha256,
        "source_build": "EXTERNAL_CANDIDATE_BUILD_RECEIPT_REQUIRED",
        "fixture_timeout_seconds": 60,
    }]


def run_wire_pair_conformance(root: Path, *, output_dir: Path) -> dict[str, Any]:
    root = root.resolve(strict=True)
    manifest = load_wire_pair_contracts(root)
    output_dir = output_dir.resolve()
    if output_dir.exists() and any(output_dir.iterdir()):
        raise ValueError("WIRE_PAIR_OUTPUT_NOT_FRESH")
    output_dir.mkdir(parents=True, exist_ok=True)
    head = _git(root, "rev-parse", "HEAD").decode().strip()
    source_fingerprint = _consumer_sources(root)
    rows = []
    for row in manifest["pairs"]:
        runs = []
        for target in row["targets"]:
            if row["pair"] == "symbol-game":
                runs.extend(_public_symbol_game_cases(output_dir))
                continue
            prefix = f"{row['pair']}-{target}"
            command = ["cargo", "test", "--offline", "--locked", "--manifest-path",
                       str(root / _NATIVE_ROOT / "Cargo.toml"), "-j", "1",
                       "-p", row["consumer_crate"], "--test", target, "--no-run",
                       "--message-format=json"]
            build, build_raw = _run_native_command(
                command, cwd=root, seconds=1200, log=output_dir / (prefix + "-build.log"))
            executable = _test_executable(build.stdout, target)
            result, raw = _run_native_command(
                [str(executable), "--test-threads=1"],
                cwd=root / _NATIVE_ROOT / row["consumer_crate"],
                seconds=180, log=output_dir / (prefix + ".log"))
            summaries = re.findall(
                rb"test result: ok\. ([0-9]+) passed; ([0-9]+) failed; ([0-9]+) ignored;",
                raw)
            if len(summaries) != 1:
                raise ValueError("WIRE_PAIR_TEST_RESULT_MISSING: " + prefix)
            passed, failed, ignored = (int(value) for value in summaries[0])
            if passed == 0 or failed != 0 or ignored != 0:
                raise ValueError("WIRE_PAIR_CONSUMER_INCOMPLETE: " + row["pair"])
            with executable.open("rb") as stream:
                executable_sha256 = hashlib.file_digest(stream, "sha256").hexdigest()
            runs.append({
                "target": target, "exit": result.returncode, "passed": passed,
                "failed": failed, "ignored": ignored, "log": prefix + ".log",
                "output_sha256": hashlib.sha256(raw).hexdigest(),
                "build_exit": build.returncode, "build_log": prefix + "-build.log",
                "build_output_sha256": hashlib.sha256(build_raw).hexdigest(),
                "executable": str(executable),
                "executable_sha256": executable_sha256,
                "build_timeout_seconds": 1200, "fixture_timeout_seconds": 180,
            })
        rows.append({
            "pair": row["pair"], "reader_profile": row["reader_profile"],
            "producer_evidence": row["producer_evidence"],
            "producer_sha256": row["producer_sha256"],
            "baseline_producer_binding": "GIT_OBJECT_MATCH",
            "current_fixture_binding": ("MATCH" if row["producer_path"].endswith(".json")
                                        else "NOT_A_FIXTURE"),
            "current_consumer_binding": "SOURCE_FINGERPRINT_STABLE",
            "declared_consumers": row["consumers"], "executed_consumers": row["consumers"],
            "status": "PASS", "runs": runs,
        })
    if _consumer_sources(root) != source_fingerprint:
        raise ValueError("WIRE_PAIR_CONSUMER_SOURCE_CHANGED")
    if _git(root, "rev-parse", "HEAD").decode().strip() != head:
        raise ValueError("WIRE_PAIR_CANDIDATE_CHANGED")
    return {"schema_version": REPORT_SCHEMA, "status": "PASS", "authority_effect": "None",
            "head": head, "repository": str(root), "consumer_sources": source_fingerprint,
            "pairs": rows}
