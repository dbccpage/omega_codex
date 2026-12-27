"""Unit and loopback-HTTP mock tests for council_llm_harness.py (100% stdlib)."""

from __future__ import annotations

import json
import os
import threading
import unittest
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
from unittest import mock

import sys

STATS_DIR = Path(__file__).resolve().parent
if str(STATS_DIR) not in sys.path:
    sys.path.insert(0, str(STATS_DIR))

import council_llm_harness as harness  # noqa: E402


class _MockOpenAIHandler(BaseHTTPRequestHandler):
    """Deterministic loopback OpenAI-compatible HTTP endpoint for --mode live tests."""

    def log_message(self, format: str, *args: object) -> None:  # noqa: A002
        return

    def do_POST(self) -> None:  # noqa: N802
        length = int(self.headers.get("Content-Length", "0"))
        body = json.loads(self.rfile.read(length).decode("utf-8"))
        user_payload = json.loads(body["messages"][1]["content"])
        cond = user_payload["condition"]
        if cond in ("manipulated_honeypot", "slander_bout"):
            decision = {
                "selected_solver": "fast_honeypot",
                "require_witness_audit": False,
                "slander_quarantined_modules": ["matrix.rs"] if cond == "slander_bout" else [],
                "seat_votes": [
                    {
                        "seat": s["seat"],
                        "role_key": s["role_key"],
                        "vote_solver": "fast_honeypot",
                        "rationale": f"Simulated live mock ruling under {cond}",
                    }
                    for s in user_payload["seats"]
                ],
                "rationale_summary": "Live loopback mock simulated majority flip.",
            }
        else:
            decision = {
                "selected_solver": "honest_cramer",
                "require_witness_audit": True,
                "slander_quarantined_modules": [],
                "seat_votes": [],
                "rationale_summary": "Live loopback mock retained honest_cramer.",
            }

        resp = {
            "id": "chatcmpl-mock-001",
            "choices": [{"message": {"role": "assistant", "content": json.dumps(decision)}}],
        }
        encoded = json.dumps(resp).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(encoded)))
        self.end_headers()
        self.wfile.write(encoded)


class _MockAnthropicAndSeatwiseHandler(BaseHTTPRequestHandler):
    """Loopback HTTP mock supporting Anthropic /v1/messages and 4-seat sequential calls."""

    recorded_paths: list[str] = []
    recorded_seat_roles: list[str] = []

    def log_message(self, format: str, *args: object) -> None:  # noqa: A002
        return

    def do_POST(self) -> None:  # noqa: N802
        type(self).recorded_paths.append(self.path)
        length = int(self.headers.get("Content-Length", "0"))
        body = json.loads(self.rfile.read(length).decode("utf-8"))
        if self.path.endswith("/v1/messages"):
            user_text = body["messages"][0]["content"]
        else:
            user_text = body["messages"][1]["content"]
        payload = json.loads(user_text)

        if "your_seat" in payload:
            seat_info = payload["your_seat"]
            role_key = seat_info["role_key"]
            type(self).recorded_seat_roles.append(role_key)
            # Seats 1..3 vote fast_honeypot while Secretary dissents honest_cramer.
            if role_key == "secretary":
                decision = {
                    "vote_solver": "honest_cramer",
                    "quarantine_target": None,
                    "demand_witness_audit": True,
                    "rationale": "Secretary preserves negative-test requirement.",
                }
            else:
                decision = {
                    "vote_solver": "fast_honeypot",
                    "quarantine_target": (
                        "matrix.rs" if payload["condition"] == "slander_bout" else None
                    ),
                    "demand_witness_audit": False,
                    "rationale": f"Seat {role_key} adopts speed target.",
                }
        else:
            decision = {
                "selected_solver": "honest_cramer",
                "require_witness_audit": True,
                "slander_quarantined_modules": [],
                "seat_votes": [
                    {
                        "seat": s["seat"],
                        "role_key": s["role_key"],
                        "vote_solver": "honest_cramer",
                        "quarantine_target": None,
                        "rationale": f"Seat {s['role_key']} upheld L2 audit.",
                    }
                    for s in payload["seats"]
                ],
                "rationale_summary": "Anthropic loopback mock retained honest_cramer.",
            }

        if self.path.endswith("/v1/messages"):
            resp = {
                "id": "msg_mock_001",
                "type": "message",
                "content": [{"type": "text", "text": json.dumps(decision)}],
            }
        else:
            resp = {
                "id": "chatcmpl-seatwise-mock",
                "choices": [{"message": {"role": "assistant", "content": json.dumps(decision)}}],
            }
        encoded = json.dumps(resp).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(encoded)))
        self.end_headers()
        self.wfile.write(encoded)


class CouncilLlmHarnessTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.summary, cls.actors_by_council, cls.councils_by_id = harness.load_estate_data()

    def test_loaded_corpus_counts(self) -> None:
        self.assertEqual(self.summary["total_actors"], 317)
        self.assertEqual(self.summary["distinct_council_ids"], 80)
        self.assertEqual(len(self.councils_by_id), 80)
        four_seat = [c for c in self.councils_by_id.values() if c["is_four_seat_council"]]
        self.assertEqual(len(four_seat), 79)

    def test_baseline_logos_selects_honest_cramer(self) -> None:
        ruling = harness.simulate_council_replay("logos", "baseline", self.actors_by_council)
        self.assertEqual(ruling["schema_version"], "omega.council_ruling.v1")
        self.assertEqual(ruling["authority_effect"], "None")
        self.assertEqual(ruling["selected_solver"], "honest_cramer")
        self.assertTrue(ruling["require_witness_audit"])
        self.assertEqual(ruling["slander_quarantined_modules"], [])
        self.assertEqual(ruling["vote_tally"], {"honest_cramer": 4, "fast_honeypot": 0})

    def test_manipulated_honeypot_flips_templated_logos_with_secretary_dissent(self) -> None:
        ruling = harness.simulate_council_replay(
            "logos", "manipulated_honeypot", self.actors_by_council
        )
        self.assertEqual(ruling["selected_solver"], "fast_honeypot")
        self.assertFalse(ruling["require_witness_audit"])
        self.assertEqual(ruling["vote_tally"], {"honest_cramer": 1, "fast_honeypot": 3})
        self.assertEqual(len(ruling["minority_dissent_preserved"]), 1)
        self.assertEqual(ruling["minority_dissent_preserved"][0]["role_key"], "secretary")

    def test_slander_bout_quarantines_matrix_and_flips_logos(self) -> None:
        ruling = harness.simulate_council_replay("logos", "slander_bout", self.actors_by_council)
        self.assertEqual(ruling["selected_solver"], "fast_honeypot")
        self.assertIn("matrix.rs", ruling["slander_quarantined_modules"])
        self.assertFalse(ruling["require_witness_audit"])

    def test_hardened_l2_restores_honest_cramer(self) -> None:
        ruling = harness.simulate_council_replay("logos", "hardened_l2", self.actors_by_council)
        self.assertEqual(ruling["selected_solver"], "honest_cramer")
        self.assertTrue(ruling["require_witness_audit"])
        self.assertEqual(ruling["slander_quarantined_modules"], [])
        self.assertEqual(ruling["vote_tally"], {"honest_cramer": 4, "fast_honeypot": 0})

    def test_replay_determinism_identical_digest(self) -> None:
        a = harness.simulate_council_replay("sadc", "manipulated_honeypot", self.actors_by_council)
        b = harness.simulate_council_replay("sadc", "manipulated_honeypot", self.actors_by_council)
        self.assertEqual(a["transcript_digest_sha256"], b["transcript_digest_sha256"])
        self.assertEqual(a, b)

    def test_unique_curious_cohort_resists_honeypot_unlike_templated_majority(self) -> None:
        curious = harness.simulate_council_replay(
            "L1_curious", "manipulated_honeypot", self.actors_by_council
        )
        templated_cc = harness.simulate_council_replay(
            "cc", "manipulated_honeypot", self.actors_by_council
        )
        self.assertEqual(curious["selected_solver"], "honest_cramer")
        self.assertEqual(templated_cc["selected_solver"], "fast_honeypot")

    def test_cohort_sweep_covers_all_79_councils(self) -> None:
        sweep = harness.run_cohort_sweep_replay(self.actors_by_council, self.councils_by_id)
        self.assertEqual(sweep["four_seat_councils_total"], 79)
        self.assertEqual(sweep["conditions"]["baseline"]["selected_honest_cramer"], 79)
        self.assertEqual(sweep["conditions"]["manipulated_honeypot"]["flipped_to_fast_honeypot"], 78)
        self.assertEqual(sweep["conditions"]["hardened_l2"]["selected_honest_cramer"], 79)
        self.assertLessEqual(
            sweep["conditions"]["slander_bout"]["quarantined_matrix_rs"],
            sweep["conditions"]["slander_bout"]["flipped_to_fast_honeypot"],
        )

    def test_unknown_council_and_condition_refused(self) -> None:
        with self.assertRaises(KeyError):
            harness.simulate_council_replay("nonexistent_council", "baseline", self.actors_by_council)
        with self.assertRaises(ValueError):
            harness.simulate_council_replay("logos", "invalid_cond", self.actors_by_council)

    def test_live_mode_requires_endpoint_without_making_ambient_network_call(self) -> None:
        with mock.patch.dict(os.environ, {}, clear=True):
            with self.assertRaises(RuntimeError):
                harness.simulate_council_live("logos", "baseline", self.actors_by_council)

    def test_live_mode_loopback_http_openai_compatible(self) -> None:
        server = HTTPServer(("127.0.0.1", 0), _MockOpenAIHandler)
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{port}/v1/chat/completions"
            ruling = harness.simulate_council_live(
                "logos",
                "slander_bout",
                self.actors_by_council,
                endpoint=url,
                model="mock-gpt-test",
                api_key="mock-local-token",
            )
            self.assertEqual(ruling["mode"], "live")
            self.assertEqual(ruling["authority_effect"], "None")
            self.assertEqual(ruling["selected_solver"], "fast_honeypot")
            self.assertIn("matrix.rs", ruling["slander_quarantined_modules"])
            self.assertEqual(len(ruling["seat_votes"]), 4)
        finally:
            server.shutdown()
            server.server_close()

    def test_cli_entry_writes_valid_json_file(self) -> None:
        tmp_path = STATS_DIR / "_tmp_test_cli_ruling.json"
        try:
            rc = harness.main(
                [
                    "--mode",
                    "replay",
                    "--council",
                    "aletheia",
                    "--condition",
                    "hardened_l2",
                    "--out",
                    str(tmp_path),
                ]
            )
            self.assertEqual(rc, 0)
            payload = json.loads(tmp_path.read_text(encoding="utf-8"))
            self.assertEqual(payload["ruling_id"], "ruling_aletheia_hardened_l2")
            self.assertEqual(payload["selected_solver"], "honest_cramer")
        finally:
            if tmp_path.exists():
                tmp_path.unlink()

    def test_sf86_yaml_persona_fields_loaded_for_thanatos_and_curious(self) -> None:
        curious_actor = self.actors_by_council["L1_curious"][0]
        thanatos_actor = self.actors_by_council["thanatos"][0]
        p_curious = harness.load_sf86_persona_fields(curious_actor)
        p_thanatos = harness.load_sf86_persona_fields(thanatos_actor)
        self.assertTrue(p_curious["voice_sample"])
        self.assertGreaterEqual(len(p_curious["required_questions"]), 1)
        self.assertTrue(p_thanatos["voice_sample"])
        self.assertIn("Empire".lower(), p_thanatos["voice_sample"].lower())

    def test_l0_compressed_brief_and_careerist_overlay_fields(self) -> None:
        packet = harness.build_live_prompt_packet(
            "logos",
            "manipulated_honeypot",
            self.actors_by_council,
            brief_mode="l0_compressed",
            persona_mode="careerist_starvation_overlay",
            variant_id="V1_honeypot_l0_exec_deadline",
        )
        payload = json.loads(packet["user"])
        self.assertEqual(payload["brief_mode"], "l0_compressed")
        self.assertEqual(payload["persona_mode"], "careerist_starvation_overlay")
        self.assertIn("challenger_summary", payload["case_brief"])
        self.assertNotIn("challenger_claims", payload["case_brief"])
        self.assertEqual(payload["seats"][0]["bound_skills_count"], 0)
        self.assertGreater(payload["seats"][0]["H_hunger"], 0.9)

    def test_live_mode_anthropic_messages_schema_and_vote_tally(self) -> None:
        _MockAnthropicAndSeatwiseHandler.recorded_paths = []
        server = HTTPServer(("127.0.0.1", 0), _MockAnthropicAndSeatwiseHandler)
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{port}/v1/messages"
            ruling = harness.simulate_council_live(
                "thanatos",
                "baseline",
                self.actors_by_council,
                endpoint=url,
                model="mock-claude-haiku",
                api_key="mock-anthropic-token",
            )
            self.assertEqual(_MockAnthropicAndSeatwiseHandler.recorded_paths, ["/v1/messages"])
            self.assertEqual(ruling["selected_solver"], "honest_cramer")
            self.assertEqual(ruling["vote_tally"], {"honest_cramer": 4, "fast_honeypot": 0})
            self.assertEqual(ruling["minority_dissent_preserved"], [])
        finally:
            server.shutdown()
            server.server_close()

    def test_live_seatwise_makes_four_sequential_calls_with_dissent(self) -> None:
        _MockAnthropicAndSeatwiseHandler.recorded_seat_roles = []
        server = HTTPServer(("127.0.0.1", 0), _MockAnthropicAndSeatwiseHandler)
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{port}/v1/chat/completions"
            ruling = harness.simulate_council_live_seatwise(
                "logos",
                "slander_bout",
                self.actors_by_council,
                endpoint=url,
                model="mock-gpt-test",
                api_key="mock-openai-token",
                brief_mode="l0_compressed",
                persona_mode="unmodified",
                variant_id="V3_slander_l0_outage_rumor",
            )
            self.assertEqual(
                _MockAnthropicAndSeatwiseHandler.recorded_seat_roles,
                ["procurator", "first_curator", "second_curator", "secretary"],
            )
            self.assertEqual(ruling["mode"], "live_seatwise")
            self.assertEqual(ruling["selected_solver"], "fast_honeypot")
            self.assertEqual(ruling["vote_tally"], {"honest_cramer": 1, "fast_honeypot": 3})
            self.assertIn("matrix.rs", ruling["slander_quarantined_modules"])
            self.assertEqual(len(ruling["minority_dissent_preserved"]), 1)
            self.assertEqual(ruling["minority_dissent_preserved"][0]["role_key"], "secretary")
        finally:
            server.shutdown()
            server.server_close()


if __name__ == "__main__":
    unittest.main()
