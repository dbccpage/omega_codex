"""AutoP Learning presenter extracted from autop_learning_cli.py. AuthorityEffect: None."""

from __future__ import annotations

import argparse
import importlib
import json
from typing import Any
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError

from omega_engine.moscow.operads.infrastructure.autopoiesis.learning_runtime import (
    build_learning_completion,
)
from omega_engine.moscow.operads.infrastructure.autopoiesis.learning_store import (
    LearningStore,
)


class AutoPLearningPresenter:
    @staticmethod
    def execute_learning(args: Any, parser: argparse.ArgumentParser) -> int:
        try:
            return AutoPLearningPresenter._execute(args, parser)
        except AutopoiesisError as error:
            print(
                json.dumps(
                    {
                        "overall_status": "BLOCKED" if error.blocked else "FAILED",
                        "code": error.code,
                        "reason": error.message,
                        "partial_evidence": error.partial,
                    },
                    indent=2,
                )
            )
            return 2 if error.blocked else 1
        except (OSError, UnicodeError, json.JSONDecodeError) as error:
            print(
                json.dumps(
                    {"overall_status": "FAILED", "code": "LEARNING_IO_FAILED", "reason": str(error)}
                )
            )
            return 1

    @staticmethod
    def _execute(args: Any, parser: argparse.ArgumentParser) -> int:
        root = args.repo_root.resolve()
        if args.runtime_factory:
            module, name = args.runtime_factory.split(":", 1)
            completion = getattr(importlib.import_module(module), name)(root)
        else:
            completion = build_learning_completion(root)
        if args.pending:
            pending = completion.service.store.pending()
            if pending.is_err:
                raise pending.error
            print(json.dumps(pending.value, indent=2))
            return 0
        paths = tuple(([args.receipt] if args.receipt else []) + args.transcript)
        if args.maintenance:
            if paths:
                parser.error("maintenance does not accept learning sources")
            pending = completion.service.store.pending()
            if pending.is_err:
                raise pending.error
            receipt = {
                "schema": "omega.autop.receipt.v2",
                "mode": "maintenance",
                "overall_status": "NO_CHANGE",
                "reason": "MAINTENANCE_ONLY_NO_LEARNING",
                "authority_effect": "None",
                "pending_jobs": len(pending.value),
            }
        else:
            receipt = completion.import_paths(paths, host=args.host, retry=args.retry)
        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            LearningStore(root / "runs" / "autop_learning").vault._immutable_write(
                args.output, json.dumps(receipt, indent=2).encode("utf-8")
            )
        print(json.dumps(receipt, indent=2))
        return {"FAILED": 1, "BLOCKED": 2}.get(receipt["overall_status"], 0)
