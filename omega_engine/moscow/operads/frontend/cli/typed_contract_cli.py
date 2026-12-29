"""Inbound CLI driving adapter for typed contract compilation and audit."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from ...contracts.typed_capabilities_v1 import (
    canonical_bytes,
    contract_json_schema,
)
from ...domain.anti_skills.anti_skill_v2 import AntiSkillSubjectV1
from ...infrastructure.parser.json_wire import loads_strict_json
from ...infrastructure.typed_contract_compiler import (
    compile_typed_contracts,
)
from omega_engine_operations.domain.rop.result import Err


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--audit-subject", type=Path)
    mode.add_argument("--show-schema", action="store_true")
    args = parser.parse_args(argv)
    try:
        root = args.repo_root.absolute()
        if args.show_schema:
            sys.stdout.buffer.write(canonical_bytes(contract_json_schema()))
        elif args.audit_subject:
            from ...application.typed_contract_audit import audit_typed_contracts

            subject = AntiSkillSubjectV1.from_dict(
                loads_strict_json(args.audit_subject.read_text(encoding="utf-8"))
            )
            result = audit_typed_contracts(
                subject, compile_current=lambda: compile_typed_contracts(root)
            )
            if isinstance(result, Err):
                print(result.error.code, file=sys.stderr)
                return 1
            sys.stdout.buffer.write(canonical_bytes(result.value.to_dict()))
        else:
            from omega_engine_operations.use_cases.packaging.project_typed_contracts import (
                project_typed_packages,
            )

            bundle = compile_typed_contracts(root)
            paths = project_typed_packages(root, bundle.packages, check=args.check)
            print(
                f"TYPED_PACKAGES_OK packages={len(bundle.packages)} files={len(paths)} "
                f"contracts={bundle.contracts_digest}"
            )
    except (ValueError, TypeError, OSError) as exc:
        print(f"TYPED_CONTRACT_REFUSED: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
