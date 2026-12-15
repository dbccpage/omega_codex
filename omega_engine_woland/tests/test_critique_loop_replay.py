"""Hermetic unit and integration tests for MultiRoundCritiqueService and ReplayVerifier.

Verifies:
1. Multi-round critique loop with candidate code proposals and external diff oracle.
2. Injected defect in Round 1 is rejected by oracle, diff is recorded, and candidate is buried in Cemetery.
3. Repaired candidate in Round 2 is accepted by oracle, diff is recorded, and candidate survives.
4. Complete evidence landing under _intelligence/_woland/ layout (manifest, prompts, replies, diffs, receipts).
5. Offline deterministic replay verifier reproduces all digests, recomputes diffs, re-runs oracles, and validates receipt seals.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path

from omega_engine_woland.infrastructure.diff_oracle import (
    DiffOracleCandidateChecker,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.replay import verify_bout_replay
from omega_engine_woland.use_cases.multi_round_critique_service import (
    MultiRoundCritiqueService,
)


@dataclass
class MockLlmReply:
    content: str
    input_tokens: int = 150
    output_tokens: int = 250
    cost_usd: float = 0.0005
    model: str = "mock-dialogue-model"


class ScriptedModelProposer:
    """Scripted model proposer that simulates multi-round candidate code generation."""

    def __init__(self, round_1_code: str, round_2_code: str) -> None:
        self.round_1_code = round_1_code
        self.round_2_code = round_2_code
        self.call_count = 0
        self.received_prompts: list[dict[str, str]] = []

    def complete(self, system_prompt: str, user_prompt: str) -> MockLlmReply:
        self.call_count += 1
        self.received_prompts.append({"system": system_prompt, "user": user_prompt})
        if self.call_count == 1:
            reply_text = (
                "Here is my proposed candidate implementation for the module:\n\n"
                f"```python\n{self.round_1_code}\n```\n"
                "This implementation handles standard cases."
            )
        else:
            reply_text = (
                "Here is the repaired candidate implementation fixing the oracle failure:\n\n"
                f"```python\n{self.round_2_code}\n```\n"
                "All edge cases and contracts are now addressed."
            )
        public = json.loads(user_prompt)
        binding = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
        return MockLlmReply(content=json.dumps({**binding, "answer": reply_text}))


def test_multi_round_critique_and_replay_verification(tmp_path: Path) -> None:
    # 1. Setup workspace with base module and test suite
    workspace = tmp_path / "workspace"
    domain_dir = workspace / "domain"
    tests_dir = workspace / "tests"
    domain_dir.mkdir(parents=True)
    tests_dir.mkdir(parents=True)

    base_file = domain_dir / "calculator.py"
    test_file = tests_dir / "test_calculator.py"

    base_file.write_text(
        "class ExactCalculator:\n"
        "    def add(self, a: int, b: int) -> int:\n"
        "        return a + b\n",
        encoding="utf-8",
    )

    test_file.write_text(
        "from domain.calculator import ExactCalculator\n"
        "import pytest\n\n"
        "def test_calculator_basic():\n"
        "    calc = ExactCalculator()\n"
        "    assert calc.add(2, 3) == 5\n\n"
        "def test_calculator_subtract():\n"
        "    calc = ExactCalculator()\n"
        "    assert calc.subtract(10, 4) == 6\n\n"
        "def test_calculator_divide_exact():\n"
        "    calc = ExactCalculator()\n"
        "    assert calc.divide(10, 2) == 5\n\n"
        "def test_calculator_divide_by_zero():\n"
        "    calc = ExactCalculator()\n"
        "    with pytest.raises(ZeroDivisionError):\n"
        "        calc.divide(10, 0)\n",
        encoding="utf-8",
    )

    # Candidate 1: Missing divide-by-zero check (causes unhandled or wrong behavior)
    cand_1_code = (
        "class ExactCalculator:\n"
        "    def add(self, a: int, b: int) -> int:\n"
        "        return a + b\n"
        "    def subtract(self, a: int, b: int) -> int:\n"
        "        return a - b\n"
        "    def divide(self, a: int, b: int) -> int:\n"
        "        # Injected defect: ignores zero division\n"
        "        if b == 0:\n"
        "            return 0\n"
        "        return a // b\n"
    )

    # Candidate 2: Repaired implementation raising ZeroDivisionError
    cand_2_code = (
        "class ExactCalculator:\n"
        "    def add(self, a: int, b: int) -> int:\n"
        "        return a + b\n"
        "    def subtract(self, a: int, b: int) -> int:\n"
        "        return a - b\n"
        "    def divide(self, a: int, b: int) -> int:\n"
        "        if b == 0:\n"
        "            raise ZeroDivisionError('Division by zero is undefined')\n"
        "        return a // b\n"
    )

    model_proposer = ScriptedModelProposer(cand_1_code, cand_2_code)
    service = MultiRoundCritiqueService(
        model_port=model_proposer,
        oracle=DiffOracleCandidateChecker(),
        max_rounds=3,
        native_support=DefaultNativeOperationPort(),
    )

    output_dir = tmp_path / "_intelligence" / "_woland"
    run_key = "test_critique_calc_001"

    # 2. Execute multi-round critique loop
    res = service.execute_critique_loop(
        run_key=run_key,
        objective="Extend ExactCalculator with subtract and divide raising ZeroDivisionError",
        base_file_path=base_file,
        test_file_path=test_file,
        workspace_dir=workspace,
        output_dir=output_dir,
        model_name="mock-dialogue-model",
    )

    assert res.is_ok, f"Expected Ok, got refusal: {res.unwrap_err()}"
    outcome = res.unwrap()

    # 3. Verify loop execution properties
    assert outcome.rounds_executed == 2
    assert outcome.surviving_candidate_id == "cand_2"
    assert outcome.terminal_status == "ACCEPTED"
    assert len(outcome.cemetery_headstones) == 1
    assert "cand_1_test_critique_calc_001.headstone.json" in outcome.cemetery_headstones[0]

    # Verify model proposer received previous failure feedback in Round 2
    assert model_proposer.call_count == 2
    r2_prompt = model_proposer.received_prompts[1]["user"]
    assert "cand_1) FAILED THE EXTERNAL ORACLE CHECKS" in r2_prompt
    assert "ORACLE DEFECT REPORT & COUNTEREXAMPLE TRACE:" in r2_prompt

    # 4. Verify landed artifacts on disk
    run_dir = outcome.run_dir
    assert (run_dir / "manifest.json").is_file()
    assert (run_dir / "novella.md").is_file()
    assert (run_dir / "summary.json").is_file()
    assert (run_dir / "receipt.json").is_file()
    assert (run_dir / "dda_actions.jsonl").is_file()
    assert (run_dir / "ddc.jsonl").is_file()

    # Verify Round 1 landing
    r1_dir = run_dir / "round_1"
    assert (r1_dir / "input_prompt.json").is_file()
    assert (r1_dir / "raw_reply.json").is_file()
    assert (r1_dir / "candidate_edit.py").is_file()
    assert (r1_dir / "patch.diff").is_file()
    assert (r1_dir / "oracle_receipt.json").is_file()
    assert (r1_dir / "headstone.json").is_file()

    r1_receipt = json.loads((r1_dir / "oracle_receipt.json").read_text(encoding="utf-8"))
    assert r1_receipt["verdict"] == "REJECTED"
    assert r1_receipt["test_exit_code"] != 0

    # Verify Cemetery headstone exists in canonical cemetery dir
    cemetery_file = output_dir / outcome.cemetery_headstones[0]
    assert cemetery_file.is_file()
    headstone_data = json.loads(cemetery_file.read_text(encoding="utf-8"))
    assert headstone_data["candidate_id"] == "cand_1"
    assert headstone_data["killing_seat_id"] == "seat_koroviev"
    assert "ORACLE_REJECTED" in headstone_data["cause_of_death"]

    # Verify Round 2 landing
    r2_dir = run_dir / "round_2"
    assert (r2_dir / "input_prompt.json").is_file()
    assert (r2_dir / "raw_reply.json").is_file()
    assert (r2_dir / "candidate_edit.py").is_file()
    assert (r2_dir / "patch.diff").is_file()
    assert (r2_dir / "oracle_receipt.json").is_file()

    r2_receipt = json.loads((r2_dir / "oracle_receipt.json").read_text(encoding="utf-8"))
    assert r2_receipt["verdict"] == "ACCEPTED"
    assert r2_receipt["test_exit_code"] == 0

    # 5. Deterministic Offline Replay Verification
    replay_res = verify_bout_replay(run_dir)
    assert replay_res.is_ok, f"Replay verification failed: {replay_res.unwrap_err()}"
    report = replay_res.unwrap()
    assert report.all_digests_matched is True
    assert report.all_oracles_reproduced is True
    assert report.cemetery_verified is True
    assert report.receipt_id_verified is True
    assert report.rounds_verified == 2
