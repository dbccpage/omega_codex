"""Freeze prompt family design and validation vectors without native execution.

AuthorityEffect: None. The source design and its existing tests are the oracles.
"""

from __future__ import annotations

import dataclasses
import json
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err
from omega_engine_woland.domain.prompt_family import (
    DomainLabelV1,
    ShapeV1,
    TerminalV1,
    validate_family,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.tests import test_prompt_family as oracle


def main():
    rows = []
    root, child, call = oracle.ROOT, oracle._child(), oracle._call()
    base = oracle._family()
    families = [base]
    for nodes in (
        (root, dataclasses.replace(child, relation="weird")),
        (root, child, child),
        (dataclasses.replace(root, parent_id="x"), child),
        (child,),
        (root, dataclasses.replace(child, parent_id="missing")),
    ):
        families.append(dataclasses.replace(base, nodes=nodes))
    families.append(dataclasses.replace(base, readers=()))
    for updates in (
        {"output_node_id": "missing"},
        {"call_ids": ("missing",)},
        {"ddc_letter": "Z"},
        {"residual_after": "Teal"},
    ):
        families.append(
            dataclasses.replace(base, steps=(dataclasses.replace(base.steps[0], **updates),))
        )
    families.append(dataclasses.replace(base, calls=(call, call)))
    for cost in (-1, True, 0.5, 10**60):
        families.append(
            dataclasses.replace(base, calls=(dataclasses.replace(call, cost_microusd=cost),))
        )
    for label in (
        DomainLabelV1("physics", oracle.READER_A.digest(), "checked"),
        DomainLabelV1("physics", oracle.READER_A.digest(), "proposed", "receipt"),
        DomainLabelV1("physics", oracle.READER_A.digest(), "weird"),
        DomainLabelV1("physics", "sha256:ghost"),
        DomainLabelV1("physics", oracle.READER_A.digest(), "checked", "receipt"),
    ):
        families.append(
            dataclasses.replace(
                base, nodes=(root, dataclasses.replace(child, domain_labels=(label,)))
            )
        )
    for fit in (
        {"checker_verdict": "ACCEPT"},
        {"checker_verdict": "ACCEPT", "checker_id": oracle.READER_A.digest()},
        {"checker_verdict": "ACCEPT", "checker_id": "host:checker"},
        {"checker_verdict": "MAYBE"},
        {"checker_id": "host:checker"},
        {"obstruction_removed": False},
    ):
        families.append(
            dataclasses.replace(
                base,
                steps=(
                    dataclasses.replace(
                        base.steps[0], fitness=dataclasses.replace(base.steps[0].fitness, **fit)
                    ),
                ),
            )
        )
    for terminal in (
        None,
        TerminalV1("Repaired", "claimed"),
        TerminalV1("Won", "x"),
        TerminalV1("TypedResidual", "\u001c "),
        TerminalV1("BudgetExhausted", "money"),
        TerminalV1("BudgetExhausted", "BUDGET_BOUT_EXCEEDED"),
    ):
        families.append(dataclasses.replace(base, terminal=terminal))
    accepted = dataclasses.replace(
        base,
        terminal=TerminalV1("Repaired", "host:receipt"),
        steps=(oracle._step(child, call, checker_verdict="ACCEPT", checker_id="host:checker"),),
    )
    families.append(accepted)
    families.append(dataclasses.replace(accepted, steps=()))
    families.append(
        dataclasses.replace(base, calls=(dataclasses.replace(call, reader_digest="unknown"),))
    )
    for family in families:
        result = validate_family(family, native_support=DefaultNativeOperationPort())
        expected = (
            {"error": result.error.to_dict()}
            if isinstance(result, Err)
            else {"ok": dataclasses.asdict(result.value)}
        )
        rows.append({"op": "validate", "family": dataclasses.asdict(family), "expected": expected})
    for text in ("", "é e\u0301?\r\n```λ```", "a" * 1000):
        shape = ShapeV1.from_text(text, native_support=DefaultNativeOperationPort())
        rows.append(
            {
                "op": "shape",
                "text": text,
                "expected": {"shape": dataclasses.asdict(shape), "digest": shape.digest()},
            }
        )
    for reader in (oracle.READER_A, oracle.READER_B):
        node = oracle._child(reader)
        rows.append(
            {
                "op": "identity",
                "reader": dataclasses.asdict(reader),
                "node": dataclasses.asdict(node),
                "call": dataclasses.asdict(oracle._call(reader)),
                "expected": {
                    "reader_digest": reader.digest(),
                    "node_id": node.node_id,
                    "call_id": oracle._call(reader).call_id,
                },
            }
        )
    path = (
        Path(__file__).resolve().parents[2]
        / "omega_engine/crates_rs/tests/omega_prompt_civilization/fixtures/python_prompt_family_v1.json"
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(rows, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
    print(f"Frozen {len(rows)} prompt-family vectors from the unchanged Python design.")


if __name__ == "__main__":
    main()
