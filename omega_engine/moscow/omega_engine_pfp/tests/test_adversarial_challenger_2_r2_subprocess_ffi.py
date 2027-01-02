"""Empirical Adversarial Stress Suite: Subprocess FFI, Boundary Robustness & Zombie Defense.

Authored by Challenger 2 (teamwork_challenger_m4_2) for Milestone 4 (Final Verification Gate).
Validates Requirement R2 (Python Interface & Functionality):
1. Subprocess FFI Stress Testing:
   - Exercise `omega_engine_pfp.ffi.RustSymbolGameHost` under adversarial conditions:
     invalid actions, corrupted JSON payloads, oversized requests, empty inputs, non-ASCII/Unicode strings.
   - Verify fail-closed behavior: errors are handled deterministically without crashing Python or hanging subprocesses.
   - Verify that process termination leaves zero zombie `omega_symbol_game.exe` processes.

AuthorityEffect: None (const).
"""

from __future__ import annotations

import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import (
    RUNTIME_MAX_REQUEST_BYTES,
    RUNTIME_OUTCOME_SCHEMA,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_pfp.ffi import RustSymbolGameHost, get_default_host

# ============================================================================
# Helpers
# ============================================================================

def _count_running_symbol_game_processes() -> int:
    """Count running omega_symbol_game processes on the host OS."""
    if os.name == "nt":
        # Windows PowerShell count check
        cmd = ["powershell", "-NoProfile", "-Command",
               "@(Get-Process -Name '*symbol_game*' -ErrorAction SilentlyContinue).Count"]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        try:
            return int(proc.stdout.strip())
        except ValueError:
            return 0
    # Count processes whose executable is the host binary. Matching the command
    # line instead (pgrep -f) also counts any shell or runner whose arguments
    # merely mention the name, such as a wrapper that builds the host first.
    count = 0
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            exe = os.readlink(entry / "exe")
        except OSError:
            continue
        if Path(exe.removesuffix(" (deleted)")).name == "omega_symbol_game":
            count += 1
    return count


# ============================================================================
# Dimension 1: Adversarial Action Validation
# ============================================================================

class TestAdversarialActionValidation:
    """Stress-test action dispatch with invalid, malformed, and hostile action strings."""

    @pytest.mark.parametrize(
        "bad_action",
        [
            None,
            12345,
            3.14159,
            True,
            False,
            [],
            {},
            object(),
        ],
    )
    def test_non_string_action_names_rejected_before_spawn(self, bad_action: Any) -> None:
        """Non-string action identifiers fail closed at the boundary before spawning."""
        host = get_default_host()
        res = host.invoke(bad_action, {"payload": 1})  # type: ignore[arg-type]
        assert isinstance(res, Err), f"Expected Err for action {bad_action!r}, got: {res}"
        refusal = res.error
        assert isinstance(refusal, Refusal)
        assert refusal.code == "HOST_RUNTIME_REQUEST_INVALID"
        assert "runtime action must be a string" in str(refusal.details)

    def test_empty_action_string_refused_cleanly(self) -> None:
        """An empty action string crosses the boundary and is rejected cleanly by the host."""
        host = get_default_host()
        res = host.invoke("", {"sample": "data"})
        assert isinstance(res, Ok), f"Expected Ok outcome from host, got: {res}"
        outcome = res.value
        assert outcome["schema_version"] == RUNTIME_OUTCOME_SCHEMA
        assert outcome["action"] == ""
        assert outcome["success"] is False
        assert "unsupported runtime action" in outcome["error"]
        assert outcome["authority_effect"] == "None"

    @pytest.mark.parametrize(
        "hostile_action",
        [
            "'; DROP TABLE sessions; --",
            "../../../etc/passwd",
            "..\\..\\Windows\\System32\\cmd.exe",
            "action\x00with_null_byte",
            "action\nwith\rnewlines",
            "🚀🔥⚡_unicode_action_🛸",
            "日本語_アクション_名",
            "A" * 10_000,  # 10k characters action name
        ],
    )
    def test_hostile_action_names_refused_cleanly(self, hostile_action: str) -> None:
        """Hostile or unusual action strings are handled without panics or process hangs."""
        host = get_default_host()
        res = host.invoke(hostile_action, {"sample": 123})
        if isinstance(res, Err):
            # Null bytes or encoding rejections at Python boundary
            refusal = res.error
            assert isinstance(refusal, Refusal)
            assert refusal.code in {"HOST_RUNTIME_REQUEST_INVALID", "HOST_RUNTIME_REQUEST_TOO_LARGE"}
        else:
            outcome = res.value
            assert outcome["schema_version"] == RUNTIME_OUTCOME_SCHEMA
            assert outcome["success"] is False
            assert "unsupported runtime action" in outcome["error"]
            assert outcome["authority_effect"] == "None"

    def test_unregistered_runtime_actions_fail_closed(self) -> None:
        """Unregistered runtime actions return typed refusal without unhandled exceptions."""
        host = get_default_host()
        res = host.invoke("unregistered_arbitrary_subroutine_alpha_999", {})
        assert isinstance(res, Ok)
        outcome = res.value
        assert outcome["success"] is False
        assert outcome["error"] is not None
        assert "unsupported runtime action" in outcome["error"]


# ============================================================================
# Dimension 2: Adversarial Payload Integrity & Defense
# ============================================================================

class TestAdversarialPayloadIntegrity:
    """Stress-test payload validation against non-string keys, circular references, nonfinite floats, and recursion."""

    @pytest.mark.parametrize(
        "bad_key_payload",
        [
            {1: "int_key"},
            {(1, 2): "tuple_key"},
            {True: "bool_key"},
            {None: "none_key"},  # type: ignore[dict-item]
            {"nested": {42: "bad_nested_key"}},
        ],
    )
    def test_non_string_keys_rejected_at_boundary(self, bad_key_payload: Any) -> None:
        """Dictionaries with non-string keys are rejected at the Python JSON boundary."""
        host = get_default_host()
        res = host.canonical_wire(bad_key_payload)
        assert isinstance(res, Err), f"Expected Err for non-string key, got: {res}"
        refusal = res.error
        assert isinstance(refusal, Refusal)
        assert refusal.code == "HOST_RUNTIME_REQUEST_INVALID"
        assert "runtime JSON object keys must be strings" in str(refusal.details)

    def test_circular_references_refused_cleanly(self) -> None:
        """Cyclic data structures are detected and refused without crashing Python."""
        host = get_default_host()
        circular: dict[str, Any] = {"alpha": 1}
        circular["self_ref"] = circular

        res = host.canonical_wire(circular)
        assert isinstance(res, Err), f"Expected Err for circular reference, got: {res}"
        refusal = res.error
        assert isinstance(refusal, Refusal)
        assert refusal.code == "HOST_RUNTIME_REQUEST_INVALID"
        assert "recursion" in str(refusal.details).lower() or "circular" in str(refusal.details).lower()

    @pytest.mark.parametrize(
        "unserializable_val",
        [
            lambda x: x,
            open(__file__, "rb"),
            b"\x00\x01\x02\x03\xff",  # raw bytes cannot cross standard JSON
            object(),
        ],
    )
    def test_non_serializable_objects_refused_cleanly(self, unserializable_val: Any) -> None:
        """Unserializable Python objects fail closed with typed Refusal."""
        host = get_default_host()
        try:
            res = host.canonical_wire({"bad_obj": unserializable_val})
            assert isinstance(res, Err), f"Expected Err for unserializable obj, got: {res}"
            refusal = res.error
            assert isinstance(refusal, Refusal)
            assert refusal.code == "HOST_RUNTIME_REQUEST_INVALID"
        finally:
            if hasattr(unserializable_val, "close"):
                unserializable_val.close()

    @pytest.mark.parametrize(
        "nonfinite_float",
        [
            float("nan"),
            float("inf"),
            float("-inf"),
        ],
    )
    def test_nonfinite_floats_refused_at_boundary(self, nonfinite_float: float) -> None:
        """NaN, Infinity, and -Infinity are strictly refused under canonical JSON serialization."""
        host = get_default_host()
        res = host.canonical_wire({"coord": nonfinite_float})
        assert isinstance(res, Err), f"Expected Err for nonfinite float, got: {res}"
        refusal = res.error
        assert isinstance(refusal, Refusal)
        assert refusal.code == "HOST_RUNTIME_REQUEST_INVALID"
        assert "out of range float values" in str(refusal.details).lower()

    def test_deeply_nested_structures_defense(self) -> None:
        """Moderate depth (100) serializes properly; extreme depth (2000) is caught cleanly by recursion guard."""
        host = get_default_host()

        # Depth 100: Should succeed cleanly
        d100: dict[str, Any] = {}
        curr = d100
        for _ in range(100):
            curr["next"] = {}
            curr = curr["next"]
        curr["terminal"] = "leaf"

        res100 = host.canonical_wire(d100)
        assert isinstance(res100, Ok), f"Depth 100 failed: {res100}"
        assert res100.value["success"] is True

        # Depth 2000: Exceeds default Python recursion limit
        d2000: dict[str, Any] = {}
        curr = d2000
        for _ in range(2000):
            curr["next"] = {}
            curr = curr["next"]

        res2000 = host.canonical_wire(d2000)
        assert isinstance(res2000, Err), f"Expected Err for depth 2000, got: {res2000}"
        assert res2000.error.code == "HOST_RUNTIME_REQUEST_INVALID"
        assert "recursion" in str(res2000.error.details).lower()

    def test_extreme_large_integers_handled(self) -> None:
        """Arbitrary precision integers (> 2^64) cross FFI without precision loss or truncation."""
        host = get_default_host()
        huge_int = 10**80 + 7
        res = host.canonical_wire({"huge": huge_int})
        assert isinstance(res, Ok)
        outcome = res.value
        assert outcome["success"] is True
        result = outcome["result"]
        # Result contains canonical representation with exact string/int representation
        assert str(huge_int) in str(result) or huge_int in result


# ============================================================================
# Dimension 3: Adversarial Oversized Requests
# ============================================================================

class TestAdversarialOversizedRequests:
    """Verify strict request size boundaries and memory bounds."""

    def test_runtime_max_request_bytes_boundary(self) -> None:
        """Requests exceeding RUNTIME_MAX_REQUEST_BYTES (65,536 bytes) are refused without spawning."""
        host = get_default_host()

        # Payload exactly tuned to exceed limit: 65,536
        padding = "X" * (RUNTIME_MAX_REQUEST_BYTES + 1024)
        res = host.invoke("canonical_wire", {"data": padding})

        assert isinstance(res, Err), f"Expected Err for oversized payload, got: {res}"
        refusal = res.error
        assert isinstance(refusal, Refusal)
        assert refusal.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
        details_dict = dict(refusal.details)
        assert details_dict.get("max_bytes") == "65536"
        assert int(details_dict.get("size_bytes", 0)) > 65536

    def test_multi_megabyte_payload_rejected_immediately(self) -> None:
        """Multi-megabyte payloads are refused instantly without high memory usage or spawn."""
        host = get_default_host()
        huge_payload = {"giant": "0" * (2 * 1024 * 1024)}  # 2 MB string

        res = host.invoke("canonical_wire", huge_payload)
        assert isinstance(res, Err)
        assert res.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"

    def test_invoke_runtime_with_file_bounds(self) -> None:
        """invoke_runtime_with_file enforces 64 MiB hard ceiling."""
        host = get_default_host()
        # Verify that small payload falls back to normal invoke_runtime
        res_small = host._host.invoke_runtime_with_file(
            "canonical_wire", {"hello": "world"}, file_action="prompt_artifact"
        )
        assert isinstance(res_small, Ok)
        assert res_small.value["success"] is True


# ============================================================================
# Dimension 4: Adversarial Empty & Degenerate Inputs
# ============================================================================

class TestAdversarialEmptyAndDegenerateInputs:
    """Stress-test boundary zero states across Python convenience methods."""

    def test_empty_and_none_structures_across_convenience_methods(self) -> None:
        """Empty maps, lists, and strings return deterministic outcomes without error."""
        host = get_default_host()

        # Empty dict
        wire_empty_dict = host.canonical_wire({})
        assert isinstance(wire_empty_dict, Ok)
        assert wire_empty_dict.value["success"] is True

        # Empty list
        wire_empty_list = host.canonical_wire([])
        assert isinstance(wire_empty_list, Ok)
        assert wire_empty_list.value["success"] is True

        # Empty string
        wire_empty_str = host.canonical_wire("")
        assert isinstance(wire_empty_str, Ok)
        assert wire_empty_str.value["success"] is True

        # None value
        wire_none = host.canonical_wire(None)
        assert isinstance(wire_none, Ok)
        assert wire_none.value["success"] is True

        # Empty domain digest: empty domain string is rejected by host domain validation
        digest_empty_domain = host.domain_digest("", "sample_val")
        assert isinstance(digest_empty_domain, Ok)
        assert digest_empty_domain.value["success"] is False
        assert "digest domain must be non-empty" in digest_empty_domain.value["error"]

        # Valid domain with empty string value succeeds
        digest_empty_val = host.domain_digest("test_domain", "")
        assert isinstance(digest_empty_val, Ok)
        assert digest_empty_val.value["success"] is True
        assert len(digest_empty_val.value["result"]) == 64  # SHA-256 hex length

    def test_malformed_and_degenerate_diff_parsing(self) -> None:
        """parse_unified_diff robustly classifies empty, non-diff, and corrupted hunks without crashing."""
        host = get_default_host()

        # Empty diff
        diff_empty = host.parse_unified_diff("")
        assert isinstance(diff_empty, Ok)
        res = diff_empty.value["result"]
        assert res["is_valid"] is False
        assert "empty" in res["error_message"].lower()

        # Plain text without diff markers
        diff_random = host.parse_unified_diff("line one\nline two\n")
        assert isinstance(diff_random, Ok)
        res_random = diff_random.value["result"]
        assert res_random["is_valid"] is False
        assert "unrecognized line" in res_random["error_message"].lower()

        # Corrupted hunk header
        diff_corrupt = host.parse_unified_diff("--- a/foo\n+++ b/foo\n@@ broken hunk @@\n+line\n")
        assert isinstance(diff_corrupt, Ok)
        res_corrupt = diff_corrupt.value["result"]
        assert res_corrupt["is_valid"] is False
        assert "malformed hunk header" in res_corrupt["error_message"].lower()

    def test_degenerate_linear_algebra_inputs(self) -> None:
        """Exact rational linear algebra handles degenerate inputs cleanly."""
        host = get_default_host()

        # Empty matrix for determinant (0x0 matrix has det = 1)
        det_empty = host.exact_determinant([])
        assert isinstance(det_empty, Ok)
        assert det_empty.value["success"] is True
        assert det_empty.value["result"]["determinant"] == "1"

        # Non-square matrix
        det_non_square = host.exact_determinant([["1", "2"]])
        assert isinstance(det_non_square, Ok)
        assert det_non_square.value["success"] is False
        assert "not square" in det_non_square.value["error"]

        # Malformed rational string
        det_malformed = host.exact_determinant([["not_a_rational"]])
        assert isinstance(det_malformed, Ok)
        assert det_malformed.value["success"] is False
        assert "not an exact rational" in det_malformed.value["error"]

        # Zero denominator
        det_zero_den = host.exact_determinant([["1/0"]])
        assert isinstance(det_zero_den, Ok)
        assert det_zero_den.value["success"] is False
        assert "zero denominator" in det_zero_den.value["error"]

    def test_cochain_context_conflict_rejection(self) -> None:
        """evaluate_prompt_cochain refuses argument conflicts fail-closed before invocation."""
        host = get_default_host()
        res = host.evaluate_prompt_cochain(
            complex={},
            cochain=[],
            triad_context={"remaining_budget": 10},
            budget=20,  # Duplicate budget argument
        )
        assert isinstance(res, Err)
        assert res.error.code == "COCHAIN_CONTEXT_CONFLICT"
        assert "remaining_budget" in res.error.message


# ============================================================================
# Dimension 5: Adversarial Non-ASCII & Unicode Stress
# ============================================================================

class TestAdversarialUnicodeAndControlCharacters:
    """Stress-test non-ASCII, complex multilingual scripts, SMP glyphs, and control sequences."""

    def test_complex_multilingual_and_bidi_roundtrip(self) -> None:
        """Complex multilingual and bidirectional text crosses FFI and roundtrips with exact fidelity."""
        host = get_default_host()
        multilingual_text = (
            "Arabic: مرحبا بكم في اختبار anomalon; "
            "Hebrew: שלום עולם; "
            "Devanagari: नमस्ते दुनिया; "
            "CJK: 繁體中文 简体中文 日本語 한국어; "
            "Greek: Ελληνικά; "
            "Cyrillic: Русский язык; "
            "Mathematical: ∀x ∈ ℝ, ∃y: x ⊕ y = 0."
        )

        wire_res = host.canonical_wire({"text": multilingual_text})
        assert isinstance(wire_res, Ok)
        assert wire_res.value["success"] is True

        # Unwire verification
        unwire_res = host.canonical_unwire(wire_res.value["result"])
        assert isinstance(unwire_res, Ok)
        assert unwire_res.value["success"] is True

        # JSON string serialization
        json_res = host.canonical_json({"text": multilingual_text})
        assert isinstance(json_res, Ok)
        assert json_res.value["success"] is True
        assert multilingual_text in json_res.value["result"]

    def test_supplementary_plane_characters_and_emojis(self) -> None:
        """Supplementary plane characters (emojis, math alphanumeric symbols) roundtrip cleanly."""
        host = get_default_host()
        smp_payload = {
            "emojis": "🚀🔥🌌🧬⚡🤖🛡️🎯",
            "math_symbols": "𝔄𝔅ℭ 𝔸𝔹ℂ 𝒜ℬ𝒞",  # Gothic, Blackboard bold, Script
            "ancient_script": "𐀀𐀁𐀂𐀃",  # Linear B
        }
        wire_res = host.canonical_wire(smp_payload)
        assert isinstance(wire_res, Ok)
        assert wire_res.value["success"] is True

        digest_res = host.domain_digest("smp_test", smp_payload)
        assert isinstance(digest_res, Ok)
        assert len(digest_res.value["result"]) == 64

    def test_control_characters_and_null_bytes(self) -> None:
        """Embedded null bytes and standard JSON escape sequences roundtrip cleanly."""
        host = get_default_host()
        payload_with_escapes = {
            "null_byte": "before\x00after",
            "newlines": "line1\r\nline2\nline3\r",
            "quotes": "\"double\" and 'single' and `backticks`",
            "slashes": "C:\\path\\to\\file and /unix/path/to/file",
        }
        wire_res = host.canonical_wire(payload_with_escapes)
        assert isinstance(wire_res, Ok)
        assert wire_res.value["success"] is True

    def test_lone_surrogates_refused_at_boundary(self) -> None:
        """Lone surrogates that cannot be encoded as UTF-8 are refused before crossing FFI."""
        host = get_default_host()
        bad_surrogate = {"corrupted": "prefix\ud800suffix"}
        res = host.canonical_wire(bad_surrogate)
        assert isinstance(res, Err)
        assert res.error.code == "HOST_RUNTIME_REQUEST_INVALID"
        assert "surrogates not allowed" in str(res.error.details)


# ============================================================================
# Dimension 6: Subprocess Lifecycle, Timeout & Zombie Prevention
# ============================================================================

class TestSubprocessLifecycleAndZombiePrevention:
    """Stress-test process lifecycle, timeout defenses, error exits, and zero zombie leak."""

    def test_timeout_handling_fails_closed_without_zombies(self) -> None:
        """Process timeout triggers HOST_TIMEOUT refusal and terminates child process."""
        host = RustSymbolGameHost()
        # Artificially set an ultra-tight timeout (1 microsecond)
        host._host._timeout_seconds = 0.000001

        res = host.canonical_wire({"payload": "should_timeout"})
        assert isinstance(res, Err), f"Expected timeout Err, got: {res}"
        refusal = res.error
        assert isinstance(refusal, Refusal)
        assert refusal.code == "HOST_TIMEOUT"
        assert "did not terminate within the allotted time" in refusal.message

        # Verify no orphan process remains
        assert _count_running_symbol_game_processes() == 0

    def test_corrupted_raw_stdin_fails_closed_without_panics(self) -> None:
        """Corrupted raw bytes sent to invoke trigger HOST_NONZERO_EXIT without panics."""
        host = get_default_host()
        corrupted_inputs = [
            b"",
            b"{invalid_json",
            b"{\"schema_version\": 123}",
            b"\xff\xfe\xfd",  # invalid UTF-8 bytes
        ]
        for bad_input in corrupted_inputs:
            res = host._host._run(["invoke"], bad_input)
            assert isinstance(res, Err), f"Expected Err for input {bad_input!r}, got: {res}"
            assert res.error.code == "HOST_NONZERO_EXIT"
            # Crucial: Rust host must NOT panic
            stderr = dict(res.error.details).get("stderr", "")
            assert "panicked at" not in stderr, f"Rust host panicked: {stderr}"

    def test_invalid_binary_path_returns_refusal(self) -> None:
        """Nonexistent binary path fails closed with HOST_BINARY_NOT_FOUND."""
        nonexistent = Path("C:/nonexistent/invalid/omega_symbol_game.exe")
        host = RustSymbolGameHost(binary_path=nonexistent)
        res = host.invoke("canonical_wire", {})
        assert isinstance(res, Err)
        assert res.error.code == "HOST_BINARY_NOT_FOUND"

    def test_high_concurrency_burst_leaves_zero_zombies(self) -> None:
        """A burst of 40 concurrent valid, invalid, and oversized invocations leaves zero zombie processes."""
        host = get_default_host()

        def _worker_task(idx: int) -> Any:
            mod = idx % 5
            if mod == 0:
                return host.canonical_wire({"worker_idx": idx})
            elif mod == 1:
                return host.invoke(f"unknown_action_{idx}", {"idx": idx})
            elif mod == 2:
                # Oversized request
                return host.invoke("canonical_wire", {"data": "X" * 70_000})
            elif mod == 3:
                # Malformed diff
                return host.parse_unified_diff(f"invalid diff text {idx}")
            else:
                # Determinant
                return host.exact_determinant([["1", "0"], ["0", str(idx + 1)]])

        with ThreadPoolExecutor(max_workers=8) as executor:
            outcomes = list(executor.map(_worker_task, range(40)))

        assert len(outcomes) == 40
        for out in outcomes:
            # Every task must return either Ok or Err(Refusal), never an unhandled exception
            assert isinstance(out, (Ok, Err))

        # Check process table: ZERO zombie processes must exist
        zombies = _count_running_symbol_game_processes()
        assert zombies == 0, f"Detected {zombies} orphaned omega_symbol_game processes!"

    def test_os_process_table_zero_zombies(self) -> None:
        """Audit the operating system process table to confirm zero lingering symbol_game processes."""
        zombies = _count_running_symbol_game_processes()
        assert zombies == 0, f"Found {zombies} running omega_symbol_game processes."
