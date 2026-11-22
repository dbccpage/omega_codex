"""Offline regression checks for packet acceptance and run custody."""

import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from fugu import ask_fugu, symbol_game


class RunnerTests(unittest.TestCase):
    def test_only_complete_schema_valid_answers_are_published(self):
        packet = Path(symbol_game.FUGU_DIR, "packets/owe200_seed_01_fork_defeq_soundness.yaml")
        example = Path(symbol_game.FUGU_DIR, "runs/owe200_s1_openai_gpt62_sol/response.json").read_text()
        cases = (
            ("ok", example, "completed", True),
            ("invalid-json", "{", "completed", False),
            ("wrong-schema", "{}", "completed", False),
            ("truncated", example, "incomplete", False),
        )
        with tempfile.TemporaryDirectory() as tmp, patch.object(symbol_game, "RUNS_DIR", Path(tmp)):
            for name, raw, status, accepted in cases:
                with self.subTest(name=name), patch.object(symbol_game, "dispatch_packet", return_value=(raw, {"status": status}, 0)):
                    args = ["--packet", str(packet), "--name", name, "--provider", "openai"]
                    self.assertEqual(symbol_game.main(args) == 0, accepted)
                    output = Path(tmp, name)
                    self.assertEqual((output / "response.json").exists(), accepted)
                    self.assertEqual((output / "raw_output.txt").read_text(), raw)
                    self.assertEqual(json.loads((output / "receipt.json").read_text())["response_accepted"], accepted)
                    with self.assertRaises(FileExistsError):
                        symbol_game.main(args)

    def test_direct_runner_preserves_existing_evidence_before_dispatch(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(ask_fugu, "RESPONSES_DIR", Path(tmp)), patch.object(ask_fugu, "call_fugu") as dispatch:
            for suffix in ("_response.md", "_receipt.json"):
                name = "prior" + suffix[-2:]
                stored = Path(tmp, name + suffix)
                stored.write_text("original")
                with self.assertRaises(FileExistsError):
                    ask_fugu.main(["--name", name, "--prompt", "fixture"])
                self.assertEqual(stored.read_text(), "original")
            with self.assertRaises(ValueError):
                ask_fugu.main(["--name", "../escape", "--prompt", "fixture"])
            dispatch.assert_not_called()
