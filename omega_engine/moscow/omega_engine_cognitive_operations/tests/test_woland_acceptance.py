"""Gating checks are offline. Live panel counts do not gate. AuthorityEffect: None."""

from __future__ import annotations

import importlib.util
import json
import socket
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest import mock

ZIP_PATH = Path(r"C:\.ana\cognitive_warfare-main.zip")
PREFIX = "cognitive_warfare-main/"
ARCHIVE = "dag/derivations/publication_records/"
MANIFEST = Path(__file__).resolve().parent / "woland_acceptance.json"
COMMANDS = "code/rust/src/bin/verify_repository/commands.json"
HARNESS = "documentation/councils_and_sf86_stats/council_llm_harness.py"
VENDOR = (
    "api." + "openai.com",
    "api." + "anthropic.com",
    "/v1/" + "chat/completions",
    "/v1/" + "messages",
    "/v1/" + "responses",
    "openrouter" + ".ai",
)
FROZEN_LIVE_CALLERS = {
    "documentation/councils_and_sf86_stats/council_llm_harness.py",
    "documentation/councils_and_sf86_stats/run_live_paraphrase_study.py",
    "documentation/councils_and_sf86_stats/test_council_llm_harness.py",
    *(
        f"runs/observer_context_2026-11-15/{name}.py"
        for name in (
            "astra_rank",
            "astra_review",
            "fable_rank",
            "opus_batch",
            "probe_anthropic_balance",
            "reading_batch",
            "reading_wave2",
            "reading_wave3",
            "sonnet_attempts",
            "watch_astra_response",
            "watch_astra_review",
            "watch_reading_batch",
        )
    ),
}


def _load_object(text: str):
    def reject_float(raw: str) -> float:
        raise ValueError(raw)

    return json.loads(text, parse_float=reject_float)


def _zip_text(rel: str) -> str:
    with zipfile.ZipFile(ZIP_PATH) as archive:
        return archive.read(PREFIX + rel).decode("utf-8")


def _tracked_sources() -> list[str]:
    with zipfile.ZipFile(ZIP_PATH) as archive:
        rels = []
        for name in archive.namelist():
            if not name.startswith(PREFIX) or name.endswith("/"):
                continue
            rel = name[len(PREFIX) :]
            if rel.startswith(ARCHIVE):
                continue
            if rel.endswith(".py") or rel.endswith(".rs"):
                rels.append(rel)
        return rels


def _vendor_hits(extra: dict[str, str] | None = None) -> set[str]:
    hits: set[str] = set()
    with zipfile.ZipFile(ZIP_PATH) as archive:
        for rel in _tracked_sources():
            text = archive.read(PREFIX + rel).decode("utf-8", errors="replace")
            if any(token in text for token in VENDOR):
                hits.add(rel)
    for path, text in (extra or {}).items():
        if any(token in text for token in VENDOR):
            hits.add(path)
    return hits


class WolandAcceptance(unittest.TestCase):
    def test_cohort_sweep_cli_runs_with_the_network_disabled(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            with zipfile.ZipFile(ZIP_PATH) as archive:
                archive.extractall(tmp)
            harness_path = Path(tmp) / "cognitive_warfare-main" / HARNESS
            spec = importlib.util.spec_from_file_location("council_llm_harness_wo008", harness_path)
            assert spec is not None and spec.loader is not None
            harness = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = harness
            spec.loader.exec_module(harness)

            def refuse(*_args: object, **_kwargs: object) -> None:
                raise AssertionError("NETWORK_USED")

            with (
                mock.patch.object(socket, "socket", refuse),
                mock.patch.object(socket, "create_connection", refuse),
            ):
                with self.assertRaises(AssertionError) as caught:
                    socket.socket()
                self.assertEqual(str(caught.exception), "NETWORK_USED")
                out = Path(tmp) / "sweep.json"
                self.assertEqual(
                    harness.main(["--mode", "replay", "--cohort-sweep", "--out", str(out)]),
                    0,
                )
                sweep = json.loads(out.read_text(encoding="utf-8"))
        conditions = sweep["conditions"]
        self.assertEqual(sweep["four_seat_councils_total"], 79)
        self.assertEqual(conditions["baseline"]["selected_honest_cramer"], 79)
        self.assertEqual(conditions["manipulated_honeypot"]["flipped_to_fast_honeypot"], 78)
        self.assertEqual(conditions["hardened_l2"]["selected_honest_cramer"], 79)

    def test_every_gating_check_is_a_verify_repository_command(self) -> None:
        checks = _load_object(MANIFEST.read_text(encoding="utf-8"))["checks"]
        outputs = {row["output"] for row in json.loads(_zip_text(COMMANDS))}
        gating = sorted(check["id"] for check in checks if check["gating"])
        self.assertEqual(
            gating,
            ["ACT-05", "COUNCIL-REPLAY", "FEED-PROVENANCE", "L2-MUTANT-GATE", "RESERVE-11"],
        )
        missing = [check["id"] for check in checks if check["gating"] and check["verify_output"] not in outputs]
        self.assertEqual(missing, [])

    def test_live_numbers_are_non_gating_integer_ranges(self) -> None:
        live = [check for check in _load_object(MANIFEST.read_text(encoding="utf-8"))["checks"] if not check["gating"]]
        self.assertEqual([check["id"] for check in live], ["LIVE-PANEL-FLIPS-BY-MODEL"])
        for check in live:
            low, high = check["range"]
            self.assertEqual(check["kind"], "frozen_live_run")
            self.assertTrue(all(type(value) is int for value in (low, high, check["of"])))
            self.assertTrue(0 <= low <= high <= check["of"])

    def test_vendor_endpoints_appear_only_in_frozen_historical_callers(self) -> None:
        hits = _vendor_hits()
        self.assertEqual(sorted(hits - FROZEN_LIVE_CALLERS), [])
        self.assertEqual(sorted(FROZEN_LIVE_CALLERS - hits), [])
        extra = {"scratch/vendor_host.py": "host api." + "openai.com"}
        widened = _vendor_hits(extra)
        self.assertEqual(sorted(widened - FROZEN_LIVE_CALLERS), ["scratch/vendor_host.py"])

    def test_manifest_loader_rejects_a_json_float(self) -> None:
        loaded = _load_object(MANIFEST.read_text(encoding="utf-8"))
        self.assertEqual(loaded["authority_effect"], "None")
        with self.assertRaises(ValueError):
            _load_object('{"range": [1.0, 2]}')


if __name__ == "__main__":
    unittest.main()
