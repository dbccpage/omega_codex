"""Refresh generated canonical packages against explicit previous-byte pins.

This is a maintenance command for generated sources. Host synchronization stays
with Operations; historical receipts are never output destinations.
"""

from __future__ import annotations
import argparse
import hashlib
import json
import os
import stat
from pathlib import Path
import tempfile

from .typed_contract_compiler import compile_typed_contracts
from .file_implementation_sources import FileImplementationSources
from .confined_source_reader import read_confined
from ..application.anti_skill.anti_skill_v2 import evaluate_antiskill_fixture_bank
from ..domain.anti_skills.anti_skill_v2 import canonical_json_bytes
from omega_engine_operations.use_cases.packaging.project_typed_contracts import (
    _check_ancestors,
    _identity,
    _safe_stat,
)


def refresh(root: Path, expected_previous: dict[str, str], *, expected_binding: str | None) -> dict:
    """Preflight the complete scope; refresh only digest-pinned generated sources."""
    bundle = compile_typed_contracts(root)
    custody = FileImplementationSources()
    bound = custody.digest("antiskill").unwrap()
    replay = evaluate_antiskill_fixture_bank(
        (bundle.anti_spec,), bundle.fixture_bank, implementation_digest=bound
    )
    if replay.is_err or replay.value[0].outcome != "COMPUTED_PASS":
        raise ValueError("Active fixture verification refused")
    if type(expected_previous) is not dict or set(expected_previous) != {
        name for name, _ in bundle.packages
    }:
        raise ValueError("Previous digest pins must name exactly the generated package set")
    planned = []
    binding_path = root / "omega_engine_operads/contracts/implementation_binding_v1.json"
    _check_ancestors(binding_path)
    binding_before = _safe_stat(binding_path)
    if expected_binding is None:
        if binding_before is not None:
            raise ValueError("Expected an absent active implementation binding")
        binding_identity = None
    else:
        if (
            binding_before is None
            or not stat.S_ISREG(binding_before.st_mode)
            or binding_before.st_nlink != 1
        ):
            raise ValueError("Active implementation binding is missing or aliased")
        previous_binding = read_confined(
            root, binding_path.relative_to(root).as_posix(), 2 * 1024 * 1024
        )
        if hashlib.sha256(previous_binding).hexdigest() != expected_binding:
            raise ValueError("Active implementation binding custody conflict")
        binding_identity = _identity(binding_before)
    for name, content in bundle.packages:
        path = root / "omega_engine_operads/skills" / name / "SKILL.md"
        _check_ancestors(path)
        before = _safe_stat(path)
        if before is None or not stat.S_ISREG(before.st_mode) or before.st_nlink != 1:
            raise ValueError(f"Generated source is missing or aliased: {name}")
        raw = read_confined(root, path.relative_to(root).as_posix(), 2 * 1024 * 1024)
        if (
            hashlib.sha256(raw).hexdigest() != expected_previous[name]
            or b'omega-generated: "oewas.typed-capability.v1"' not in raw
        ):
            raise ValueError(f"Generated source custody conflict: {name}")
        planned.append((path, content, _identity(before), expected_previous[name]))
    binding = {
        "schema_version": "oeop.implementation.binding.v1",
        "source_policy": "oeop.implementation.sources.v1",
        "contracts_digest": bundle.contracts_digest,
        "implementation_digest": bound,
        "spec": bundle.anti_spec.to_dict(),
        "evaluation": replay.value[0].to_dict(),
        "packages": {name: hashlib.sha256(raw).hexdigest() for name, raw in bundle.packages},
        "authority_effect": "None",
    }
    planned.append(
        (binding_path, canonical_json_bytes(binding), binding_identity, expected_binding)
    )
    staged = []
    try:
        # Stage every destination before the first replacement, including the binding.
        for path, content, identity, previous in planned:
            with tempfile.NamedTemporaryFile(
                dir=path.parent, prefix=".oeop-binding-", delete=False
            ) as stream:
                temporary = Path(stream.name)
                staged.append((path, temporary, identity, previous))
                stream.write(content)
                stream.flush()
                os.fsync(stream.fileno())
        for path, temporary, identity, previous in staged:
            _check_ancestors(path)
            now = _safe_stat(path)
            if identity is None:
                if now is not None:
                    raise ValueError(f"Previously absent binding appeared: {path}")
            elif (
                now is None
                or _identity(now) != identity
                or hashlib.sha256(
                    read_confined(root, path.relative_to(root).as_posix(), 2 * 1024 * 1024)
                ).hexdigest()
                != previous
            ):
                raise ValueError(f"Generated source changed during refresh: {path}")
            os.replace(temporary, path)
    finally:
        for _, temporary, _, _ in staged:
            temporary.unlink(missing_ok=True)
    return binding


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, required=True)
    parser.add_argument("--previous-digests", type=Path, required=True)
    args = parser.parse_args()
    pins = json.loads(args.previous_digests.read_bytes())
    if type(pins) is not dict or set(pins) != {"packages", "binding"}:
        raise ValueError("Pin document requires packages and binding fields")
    binding = refresh(args.repo_root.absolute(), pins["packages"], expected_binding=pins["binding"])
    print(
        f"Refreshed {len(binding['packages'])} canonical packages after fixture verification: {binding['contracts_digest']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
