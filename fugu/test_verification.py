"""Offline regression checks for packet acceptance and run custody."""

import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import yaml

from fugu import ask_fugu, pfp_record_builder, symbol_game


class RunnerTests(unittest.TestCase):
    def test_only_complete_schema_valid_answers_are_published(self):
        packet = pfp_record_builder.DEFAULT_PFP_DATA_DIR / "owe200_seed_01_fork_defeq_soundness.yaml"
        example_rec = pfp_record_builder.extract_record_json(
            (pfp_record_builder.DEFAULT_PFP_DATA_DIR / "owe200_s1_openai_gpt62_sol.md").read_text(encoding="utf-8")
        )
        example = json.dumps(example_rec["response"]["parsed"], indent=2, ensure_ascii=False) + "\n"
        cases = (
            ("ok", example, "completed", True),
            ("invalid-json", "{", "completed", False),
            ("wrong-schema", "{}", "completed", False),
            ("truncated", example, "incomplete", False),
        )
        with tempfile.TemporaryDirectory() as tmp, patch.object(symbol_game, "RUNS_DIR", Path(tmp)), patch.object(
            symbol_game, "PFP_DATA_DIR", Path(tmp) / "pfp_data"
        ):
            for name, raw, status, accepted in cases:
                with self.subTest(name=name), patch.object(symbol_game, "dispatch_packet", return_value=(raw, {"status": status}, 0)):
                    args = ["--packet", str(packet), "--name", name, "--provider", "openai"]
                    self.assertEqual(symbol_game.main(args) == 0, accepted)
                    output = Path(tmp, name)
                    self.assertEqual((output / "response.json").exists(), accepted)
                    self.assertEqual((output / "raw_output.txt").read_text(encoding="utf-8"), raw)
                    self.assertEqual(json.loads((output / "receipt.json").read_text(encoding="utf-8"))["response_accepted"], accepted)
                    md_path = Path(tmp, "pfp_data", f"{name}.md")
                    self.assertTrue(md_path.is_file())
                    embedded = pfp_record_builder.extract_record_json(md_path.read_text(encoding="utf-8"))
                    self.assertEqual(embedded["prompt_id"], "OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS")
                    self.assertEqual(embedded["generation_id"], 0)
                    self.assertEqual(embedded["operads"]["mode"], "operad_packet")
                    self.assertEqual(len(embedded["operads"]["licensed_operators"]), 4)
                    with self.assertRaises(FileExistsError):
                        symbol_game.main(args)

    def test_direct_runner_preserves_existing_evidence_before_dispatch(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(ask_fugu, "RESPONSES_DIR", Path(tmp)), patch.object(
            ask_fugu, "PFP_DATA_DIR", Path(tmp) / "pfp_data"
        ), patch.object(ask_fugu, "call_fugu") as dispatch:
            for suffix in ("_response.md", "_receipt.json"):
                name = "prior" + suffix[-2:]
                stored = Path(tmp, name + suffix)
                stored.write_text("original", encoding="utf-8")
                with self.assertRaises(FileExistsError):
                    ask_fugu.main(["--name", name, "--prompt", "fixture"])
                self.assertEqual(stored.read_text(encoding="utf-8"), "original")
            with self.assertRaises(ValueError):
                ask_fugu.main(["--name", "../escape", "--prompt", "fixture"])
            dispatch.assert_not_called()

    def test_direct_runner_writes_combined_pfp_markdown(self):
        fake_resp = SimpleNamespace(id="resp-test", model="gpt-6.2-sol", status="completed", output_text="Answer body", usage=None)
        with tempfile.TemporaryDirectory() as tmp, patch.object(ask_fugu, "RESPONSES_DIR", Path(tmp)), patch.object(
            ask_fugu, "PFP_DATA_DIR", Path(tmp) / "pfp_data"
        ), patch.object(ask_fugu, "call_fugu", return_value=(fake_resp, 0.5, 1024)):
            rc = ask_fugu.main(
                [
                    "--name",
                    "direct_smoke",
                    "--prompt",
                    "Prompt body",
                    "--prompt-id",
                    "PROMPT_SMOKE",
                    "--generation-id",
                    "3",
                    "--family-name",
                    "smoke_family",
                ]
            )
            self.assertEqual(rc, 0)
            md_path = Path(tmp, "pfp_data", "direct_smoke.md")
            self.assertTrue(md_path.is_file())
            embedded = pfp_record_builder.extract_record_json(md_path.read_text(encoding="utf-8"))
            self.assertEqual(embedded["prompt_id"], "PROMPT_SMOKE")
            self.assertEqual(embedded["generation_id"], 3)
            self.assertEqual(embedded["lineage"]["family_name"], "smoke_family")
            self.assertEqual(embedded["prompt"]["user_prompt"], "Prompt body")
            self.assertEqual(embedded["response"]["markdown"], "Answer body")

    def test_pfp_data_export_completeness_and_json_roundtrip(self):
        pfp_dir = pfp_record_builder.DEFAULT_PFP_DATA_DIR
        self.assertTrue(pfp_dir.is_dir())
        all_entries = sorted(pfp_dir.iterdir())
        self.assertTrue(all(p.is_file() and p.suffix in {".md", ".yaml"} for p in all_entries))
        entries = sorted(pfp_dir.glob("*.md"))
        yaml_entries = sorted(pfp_dir.glob("*.yaml"))
        self.assertEqual(len(entries), 28)
        self.assertEqual(len(yaml_entries), 5)

        for md_path in entries:
            text = md_path.read_text(encoding="utf-8")
            self.assertTrue(text.startswith("---\n"))
            parts = text.split("\n---\n", 1)
            self.assertEqual(len(parts), 2, f"Missing YAML frontmatter closing delimiter in {md_path}")
            fm = yaml.safe_load(parts[0][4:])
            self.assertIsInstance(fm["generation_id"], int)
            self.assertTrue(isinstance(fm["prompt_id"], str) and fm["prompt_id"])

            embedded = pfp_record_builder.extract_record_json(text)
            self.assertEqual(embedded["generation_id"], fm["generation_id"])
            self.assertEqual(embedded["prompt_id"], fm["prompt_id"])
            for key in ("operads", "prompt", "response", "receipt"):
                self.assertIn(key, embedded)

        seed03 = pfp_record_builder.extract_record_json((pfp_dir / "seed_03_openai_gpt62_sol.md").read_text(encoding="utf-8"))
        self.assertEqual(seed03["generation_id"], 2)
        self.assertEqual(seed03["prompt_id"], "SEED_03_OPERAD_ALL_SEVEN_SECTORS")
        self.assertEqual(len(seed03["operads"]["licensed_operators"]), 5)
        self.assertEqual(
            set(seed03["operads"]["operad_layers"].keys()),
            {"layer_0_environment", "layer_1_tree_skeleton", "layer_2_congruence_ideals"},
        )
        self.assertIn("host_exact_qsqrt2i_receipt.json", seed03["host_verifications"])

        owe200_s2 = pfp_record_builder.extract_record_json((pfp_dir / "owe200_s2_openai_gpt62_sol.md").read_text(encoding="utf-8"))
        self.assertEqual(owe200_s2["generation_id"], 1)
        self.assertEqual(owe200_s2["prompt_id"], "OWE200_SEED_02_DIACONESCU_FORK_SOUNDNESS")
        self.assertIn("host_lean4331_receipt.json", owe200_s2["host_verifications"])

        owe200 = pfp_record_builder.extract_record_json((pfp_dir / "owe_200.md").read_text(encoding="utf-8"))
        self.assertEqual(owe200["generation_id"], 0)
        self.assertEqual(owe200["prompt_id"], "OWE_200")
        self.assertIn("OWE-200 asks", owe200["prompt"]["user_prompt"])
        self.assertIn("choice-free reductions", owe200["response"]["markdown"])

        synthetic = {
            "schema_version": pfp_record_builder.SCHEMA_VERSION,
            "authority_effect": "None",
            "record_id": "fence_test",
            "record_kind": "symbol_game_run",
            "generation_id": 9,
            "prompt_id": "FENCE_TEST",
            "lineage": {"family_name": "fence", "generation_id": 9, "parents": []},
            "source_files": [],
            "operads": {"mode": "operad_packet", "licensed_operators": [], "operad_layers": None},
            "prompt": {"packet_id": "FENCE_TEST", "system_prompt": "````sys````", "user_prompt": "`````usr`````"},
            "response": {
                "status": "completed",
                "parsed": {"lean_code": "``````lean\n-- nested 6 backticks\n``````"},
                "raw_output": None,
                "candidate_lean": "``````\nraw backticks\n``````",
            },
            "receipt": {"provider": "openai", "model": "gpt-6.2-sol", "status": "completed"},
            "host_verifications": {},
        }
        rendered = pfp_record_builder.render_combined_markdown(synthetic)
        self.assertEqual(pfp_record_builder.extract_record_json(rendered), synthetic)
