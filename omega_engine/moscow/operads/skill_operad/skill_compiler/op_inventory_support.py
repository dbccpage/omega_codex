"""Validate typed operation inventory wiring, refinements, and source bindings."""

from __future__ import annotations
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .finding import Finding

import argparse
import ast
import json
import sys
from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Literal, Union
import yaml
from pydantic import BaseModel, ConfigDict, Field, ValidationError
from omega_engine.moscow.operads.domain.ddc_execution.constants import ADMITTED_FINITE_COLOURS
from omega_engine.moscow.operads.skill_operad.domain.planar import (
    ArityMismatch,
    ColoredOp,
    ColorMismatch,
    Term,
    formal_compose,
    nullary,
)

SCHEMA_VERSION = "omega.oewas.op_inventory.v3"
INVENTORY_PATH = Path("omega_engine_operads/skill_operad/yaml/op_inventory.yaml")
PRIMARY_SIGNATURE_PATH = Path("omega_engine_operads/skill_operad/json/operad_signature.json")
LEGACY_SIGNATURE_PATH = Path(".agents/skill_operads/operad_signature.json")
SIGNATURE_PATH = PRIMARY_SIGNATURE_PATH


def load_inventory(path: Path) -> OpInventory:
    from .op_inventory_op_inventory import OpInventory

    return OpInventory.model_validate(yaml.safe_load(path.read_text(encoding="utf-8")))


def _colored_op(spec: OpSpec) -> ColoredOp:

    def body(*_: object) -> tuple[object, object]:
        raise NotImplementedError(f"{spec.op_id} is typed here, not executed")

    return ColoredOp(
        name=spec.op_id, source_colors=spec.inputs, target_color=spec.output, body=body
    )


def wire_term(wire: Wire | str, ops: Mapping[str, OpSpec]) -> Term:
    """Build a wiring as a planar term; raises on an unknown op or a mistyped wire."""
    if isinstance(wire, str):
        return Term(nullary(wire, None, name=f"input:{wire}"))
    if wire.op not in ops:
        raise KeyError(f"wiring names undeclared op {wire.op!r}")
    return formal_compose(_colored_op(ops[wire.op]), *(wire_term(arg, ops) for arg in wire.args))


def skill_term(skill: SkillDecomposition) -> Term:
    """Build the skill's wiring as a planar term; raises on an unknown op or a mistyped wire."""
    return wire_term(skill.wiring, {op.op_id: op for op in skill.ops})


def _symbol_defined(source: str, symbol: str) -> bool:
    scope: list[ast.stmt] = ast.parse(source).body
    for part in symbol.split("."):
        found = next(
            (
                node
                for node in scope
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
                and node.name == part
            ),
            None,
        )
        if found is None:
            return False
        scope = found.body
    return True


def _binding_error(repo_root: Path, binding: str) -> str | None:
    path, sep, symbol = binding.partition("::")
    if not sep or not symbol:
        return f"{binding!r} is not path::symbol"
    file = repo_root / path
    if not file.is_file():
        return f"{path} does not exist"
    if not _symbol_defined(file.read_text(encoding="utf-8"), symbol):
        return f"{symbol} is not defined in {path}"
    return None


def _coarse_ops(repo_root: Path) -> dict[str, dict]:
    sig_path = repo_root / PRIMARY_SIGNATURE_PATH
    if not sig_path.exists() and (
        not (sig_path.parent.is_dir() or (repo_root / "omega_engine_operads/skills").is_dir())
    ):
        sig_path = repo_root / LEGACY_SIGNATURE_PATH
    data = json.loads(sig_path.read_text(encoding="utf-8"))
    return {op["skill_id"]: op for op in data["operations"]}


CHECK_ACTION = "op_inventory_check"


def _native_findings(inventory: OpInventory, coarse: dict[str, dict], host=None) -> dict:
    """OI2 to OI7 from the Rust host (``omega_operads::op_inventory``); OI0 if it cannot answer."""
    payload = {
        "inventory_json": json.dumps(
            inventory.model_dump(mode="json"), sort_keys=True, separators=(",", ":"),
            ensure_ascii=False,
        ),
        "subcolour_order": list(inventory.subcolours),
        "coarse": {
            skill_id: {"source_colours": op.get("source_colours"),
                       "target_colour": op.get("target_colour")}
            for skill_id, op in coarse.items()
        },
    }
    try:
        if host is None:
            from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost

            host = RustSymbolGameHost()
        response = host.invoke_runtime(CHECK_ACTION, payload)
    except Exception as exc:  # the host could not be started at all
        return {"error": type(exc).__name__}
    envelope = getattr(response, "value", None)
    if not isinstance(envelope, dict):
        return {"error": str(getattr(response, "error", response))}
    result = envelope.get("result")
    if not envelope.get("success") or not isinstance(result, dict):
        return {"error": str(envelope.get("error"))}
    if len(result.get("skills", ())) != len(inventory.skills):
        return {"error": "native answer does not cover every skill"}
    return result


def check_inventory(repo_root: Path, inventory: OpInventory, host=None) -> list[Finding]:
    from .finding import Finding
    from .host_binding import HostBinding
    from .pfp_turn_binding import PfpTurnBinding

    native = _native_findings(inventory, _coarse_ops(repo_root), host)
    if "error" in native:
        return [Finding("OI0_NATIVE_UNAVAILABLE", "op_inventory_check", native["error"])]
    findings = [Finding(f["code"], f["where"], f["message"]) for f in native["global"]]
    for skill, decided in zip(inventory.skills, native["skills"]):
        findings += [Finding(f["code"], f["where"], f["message"]) for f in decided]
        for spec in (*skill.ops, *skill.anti_ops):
            if spec.binding:
                binding = spec.binding
                if isinstance(binding, PfpTurnBinding):
                    continue
                error = _binding_error(
                    repo_root, binding.target if isinstance(binding, HostBinding) else binding
                )
                if error:
                    findings.append(Finding("OI8_BINDING", spec.op_id, error))
    return findings


def summary(inventory: OpInventory) -> str:
    specs = [s for skill in inventory.skills for s in (*skill.ops, *skill.anti_ops)]
    bound = sum((1 for s in specs if s.binding))
    anti = sum((len(skill.anti_ops) for skill in inventory.skills))
    from ..resolver.executors import HOST_EXECUTORS, HOST_DETECTORS, executable_coverage

    coverage = executable_coverage(inventory)
    executable_ops = sum(
        (o.op_id in HOST_EXECUTORS for skill in inventory.skills for o in skill.ops)
    )
    executable_guards = sum(
        (a.op_id in HOST_DETECTORS for skill in inventory.skills for a in skill.anti_ops)
    )
    return f"{len(inventory.skills)} skills, {len(specs) - anti} ops, {anti} anti-ops; {bound} declared BOUND, {len(specs) - bound} PROSE; registered EXECUTABLE: {executable_ops}/{len(specs) - anti} ops, {executable_guards}/{anti} guards, {sum(coverage.values())}/{len(coverage)} skills (bounded host adapters; declared PFP bindings require injected executors)"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    args = parser.parse_args(argv)
    path = args.repo_root / INVENTORY_PATH
    try:
        inventory = load_inventory(path)
    except (OSError, yaml.YAMLError, ValidationError) as exc:
        print(f"FAIL: OI1_SCHEMA {path}: {exc}")
        return 1
    findings = check_inventory(args.repo_root, inventory)
    for finding in findings:
        print(f"FAIL: {finding}")
    print(("FAIL: " if findings else "PASS: ") + summary(inventory))
    return 1 if findings else 0


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .op_inventory_op_inventory import OpInventory
    from .op_spec import OpSpec
    from .skill_decomposition import SkillDecomposition
    from .wire import Wire
