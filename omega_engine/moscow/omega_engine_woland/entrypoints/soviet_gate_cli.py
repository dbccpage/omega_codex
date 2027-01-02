"""Composition root for the Soviet QA gate.

omega_engine_woland already imports omega_engine_operations, so this entrypoint
can bind QaReceiptFactory to SovietGateRunner. The operations module must not
import woland.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import Sequence

from omega_engine_operations.infrastructure.concurrency import AdvisoryFileLockFactory
from omega_engine_operations.use_cases.verification.soviet_gate_runner import SovietGateRunner
from omega_engine_woland.domain.qa_evidence import QaReceiptFactory


def main(argv: Sequence[str] | None = None) -> int:
    """Run the Soviet gate and write the caller-selected receipt paths."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--json-output",
        type=Path,
        required=True,
        metavar="PATH",
        help="Caller-selected path for the JSON receipt",
    )
    parser.add_argument(
        "--markdown-output",
        type=Path,
        required=True,
        metavar="PATH",
        help="Caller-selected path for the Markdown receipt",
    )
    args = parser.parse_args(argv)
    repo_root = Path(__file__).resolve().parents[2]
    receipts = QaReceiptFactory()
    runner = SovietGateRunner(
        repo_root=repo_root,
        receipts=receipts,
        lock_factory=AdvisoryFileLockFactory(),
    )
    print("Executing Soviet Gate Runner and Mutation Evidence Custody...")
    receipt = runner.execute_and_emit_receipt(args.json_output, args.markdown_output)
    print(f"Gate Verdict: {receipt.status.value}")
    print(f"Soviet Veto Status: {receipt.soviet_audit.soviet_veto_status.value}")
    print(f"Emitted JSON: {args.json_output}")
    print(f"Emitted MD: {args.markdown_output}")
    return 0 if receipt.status == receipts.receipt_status_passed() else 1


if __name__ == "__main__":
    sys.exit(main())
