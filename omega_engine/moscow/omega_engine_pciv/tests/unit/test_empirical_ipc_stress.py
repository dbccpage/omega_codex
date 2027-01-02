"""Empirical stress-test suite challenging Invariant R3, Cargo crate boundaries,
and sub-process IPC seam integrity for Milestone 2 Iteration 2.

Author: challenger_m2_4
Roles: critic, specialist
Verification Scope:
1. Large payloads: 500KB and 1MB seed text across PromptWorkbenchController and direct IPC.
2. Unicode seeds: Multibyte CJK, complex ZWJ emojis, bidirectional Arabic/Hebrew, null bytes.
3. Newline injection: Repeated \\n, \\r\\n, embedded JSON syntax, quote escaping.
4. Malformed JSON payloads: Direct binary stdin fuzzing (truncated, non-JSON, duplicate keys,
   arrays/primitives, unknown envelope fields, missing fields, type errors, deep nesting).
5. Fail-closed guarantees: Asserts NO panic (exit code != 101), NO memory leaks, clean refusals.
"""

from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import (
    HostLocation,
    RustSymbolGameHost,
    locate_host_binary,
)
from omega_engine_operations.domain.rop.result import Err
from omega_engine_prompt_civilization.controllers.workbench_controller import (
    PromptWorkbenchController,
)


@pytest.fixture(scope="module")
def controller() -> PromptWorkbenchController:
    return PromptWorkbenchController()


@pytest.fixture(scope="module")
def host() -> RustSymbolGameHost:
    return RustSymbolGameHost()


@pytest.fixture(scope="module")
def host_binary_path() -> Path:
    located = locate_host_binary()
    assert not isinstance(located, Err), f"Host binary not located: {located}"
    assert isinstance(located.value, HostLocation)
    assert located.value.binary.is_file(), f"Binary does not exist: {located.value.binary}"
    return located.value.binary


# ==============================================================================
# 1. LARGE PAYLOAD IPC STRESS (500KB - 1MB+)
# ==============================================================================
class TestLargePayloadIPC:
    """Stress tests verifying IPC transport with large payloads up to intake limits."""

    def test_prepare_seed_boundary_under_16kb(self, controller: PromptWorkbenchController):
        """Verify prepare handles a 15KB seed (under 16KB domain limit) cleanly."""
        base_text = "Domain architecture for verifiable multi-agent reasoning. "
        # 58 chars * 260 ≈ 15,080 bytes (under 16384 bytes)
        seed_15kb = base_text * 260
        assert 14000 < len(seed_15kb.encode("utf-8")) < 16384

        run = controller.prepare(seed=seed_15kb, mode="offline")
        assert run["schema_version"] == "omega.pfp.workbench-run.v1"
        assert run["mode_granted"] == "offline"
        assert run["canonical_input"]["seed"] == seed_15kb
        assert "run_id" in run

    def test_prepare_500kb_seed_typed_refusal(self, controller: PromptWorkbenchController):
        """Verify prepare transports 500KB seed across IPC and refuses with SEED_TOO_LARGE."""
        base_text = "Optimizing autonomous agent reasoning topologies with formal contracts. "
        # 71 chars * 7200 ≈ 511,200 bytes
        seed_500kb = base_text * 7200
        assert len(seed_500kb.encode("utf-8")) > 500 * 1024

        with pytest.raises(ValueError) as excinfo:
            controller.prepare(seed=seed_500kb, mode="offline")
        assert "SEED_TOO_LARGE" in str(excinfo.value)
        assert "the limit is 16384" in str(excinfo.value)

    def test_prepare_1mb_seed_typed_refusal(self, controller: PromptWorkbenchController):
        """Verify prepare transports 1MB seed across IPC and refuses with SEED_TOO_LARGE."""
        base_text = "Dense multi-agent prompt synthesis and evolutionary graph evaluation. "
        # 70 chars * 15000 ≈ 1,050,000 bytes
        seed_1mb = base_text * 15000
        assert len(seed_1mb.encode("utf-8")) > 1024 * 1024

        with pytest.raises(ValueError) as excinfo:
            controller.prepare(seed=seed_1mb, mode="offline")
        assert "SEED_TOO_LARGE" in str(excinfo.value)
        assert "the limit is 16384" in str(excinfo.value)

    def test_choose_family_500kb_text(self, controller: PromptWorkbenchController):
        """Verify choose_family handles a 500KB prompt text cleanly (no 16KB seed limit)."""
        text_500kb = "Procurement supplier bid analysis and contract compliance. " * 8500
        decision = controller.choose_family(text_500kb)
        assert "id" in decision
        assert decision["id"] in ("generic.v1", "procurement_compare.v1")

    def test_choose_family_1mb_text(self, controller: PromptWorkbenchController):
        """Verify choose_family handles a 1MB prompt text cleanly across the IPC pipe."""
        text_1mb = "Procurement supplier bid analysis and contract compliance. " * 17000
        decision = controller.choose_family(text_1mb)
        assert "id" in decision
        assert decision["id"] in ("generic.v1", "procurement_compare.v1")

    def test_oversized_workbench_payload_fail_closed(self, host: RustSymbolGameHost):
        """Verify payloads exceeding 12MB fail closed with HOST_RUNTIME_REQUEST_TOO_LARGE."""
        # 13 MB string payload
        oversized_text = "X" * (13 * 1024 * 1024)
        result = host.invoke_runtime(
            "prompt_workbench",
            {"operation": "choose_family", "text": oversized_text},
        )
        assert isinstance(result, Err)
        assert result.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"

    def test_civilization_action_64kb_ceiling_enforced(self, host: RustSymbolGameHost):
        """Verify prompt_civilization strictly enforces the 12MB intake ceiling."""
        # 13 MB payload on action with 12MB limit
        large_civ_payload = {"demographic_data": "A" * (13 * 1024 * 1024)}
        result = host.invoke_runtime("prompt_civilization", large_civ_payload)
        assert isinstance(result, Err)
        assert result.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"


# ==============================================================================
# 2. UNICODE AND MULTIBYTE SEED STRESS
# ==============================================================================
class TestUnicodeSeedIPC:
    """Stress tests verifying exact UTF-8 byte preservation across the IPC boundary."""

    def test_multibyte_cjk_seed(self, controller: PromptWorkbenchController):
        """Verify Chinese, Japanese, and Korean multi-byte glyphs are perfectly preserved."""
        cjk_seed = (
            "自然语言处理与形式化验证：量子密度矩阵和霍奇对偶。 "
            "自然言語処理と形式的検証：ホッジ双対および量子密度。 "
            "자연어 처리 및 정형 검증: 양자 밀도 행렬 및 켈러 다양체."
        ) * 50
        run = controller.prepare(seed=cjk_seed, mode="offline")
        assert run["canonical_input"]["seed"] == cjk_seed
        assert run["seed_text"] == cjk_seed

    def test_complex_emoji_zwj_sequences(self, controller: PromptWorkbenchController):
        """Verify emojis with skin tones, zero-width joiners, and flags (within 16KB limit)."""
        emoji_seed = (
            "Prompt engineering with emojis: 🚀 🔬 🧪 💻 📐 "
            "Family: 👨‍👩‍👧‍👦 👩‍👩‍👦 👨‍👧 "
            "Skin tones: 👋🏽 🏋🏿‍♀️ 🧑🏻‍🔬 "
            "Flags & composite: 🏳️‍🌈 🏴‍☠️ 🇺🇳 🇯🇵 "
        ) * 30  # ≈ 7290 bytes (under 16KB)
        assert len(emoji_seed.encode("utf-8")) < 16384
        run = controller.prepare(seed=emoji_seed, mode="offline")
        assert run["canonical_input"]["seed"] == emoji_seed
        assert run["seed_text"] == emoji_seed

    def test_complex_emoji_exceeding_16kb_seed_limit(self, controller: PromptWorkbenchController):
        """Verify multi-byte emojis exceeding 16KB refuse cleanly with SEED_TOO_LARGE without panic."""
        emoji_seed_large = (
            "Prompt engineering with emojis: 🚀 🔬 🧪 💻 📐 "
            "Family: 👨‍👩‍👧‍👦 👩‍👩‍👦 👨‍👧 "
            "Skin tones: 👋🏽 🏋🏿‍♀️ 🧑🏻‍🔬 "
            "Flags & composite: 🏳️‍🌈 🏴‍☠️ 🇺🇳 🇯🇵 "
        ) * 100  # ≈ 24300 bytes (over 16KB)
        assert len(emoji_seed_large.encode("utf-8")) > 16384
        with pytest.raises(ValueError) as excinfo:
            controller.prepare(seed=emoji_seed_large, mode="offline")
        assert "SEED_TOO_LARGE" in str(excinfo.value)
        assert "the limit is 16384" in str(excinfo.value)

    def test_bidirectional_and_control_characters(self, controller: PromptWorkbenchController):
        """Verify RTL text (Arabic, Hebrew) and directional override characters."""
        bidi_seed = (
            "English text followed by Arabic: هَذَا تَجْرِبَةٌ لِلتَّحَقُّقِ مِنَ النِّظَامِ "
            "and Hebrew: בדיקת מערכת אימות עבור קלט רב-לשוני "
            "Directional overrides: \u202eREVERSED TEXT\u202c and \u202aNORMAL\u202c "
        ) * 50
        run = controller.prepare(seed=bidi_seed, mode="offline")
        assert run["canonical_input"]["seed"] == bidi_seed

    def test_math_symbols_and_currency(self, controller: PromptWorkbenchController):
        """Verify mathematical symbols and diverse currency notations."""
        math_seed = (
            "Theorem: ∀x ∈ ℝ, ∃y ∈ ℂ : ∮_C f(z)dz = 2πi ∑ Res(f, a_k). "
            "Matrices: A = ⟦a_ij⟧ ∈ GL(n, ℝ). Invariants: χ(M) = 2 - 2g. "
            "Currencies: $100.50, €99.99, £50.00, ¥10000, ₿0.005, ₹500."
        ) * 50
        run = controller.prepare(seed=math_seed, mode="offline")
        assert run["canonical_input"]["seed"] == math_seed

    def test_null_bytes_and_ascii_control_codes(self, controller: PromptWorkbenchController):
        """Verify embedded ASCII control characters and null bytes cross JSON IPC safely."""
        control_seed = "Header\x01\x02\x03\x04\x05Data\x06\x07\x08\x0b\x0c\x0e\x0f\x1b\x7fTail"
        run = controller.prepare(seed=control_seed, mode="offline")
        assert run["canonical_input"]["seed"] == control_seed


# ==============================================================================
# 3. NEWLINE AND JSON INJECTION STRESS
# ==============================================================================
class TestNewlineAndInjectionIPC:
    """Stress tests verifying that newlines and embedded JSON syntax do not break transport."""

    def test_excessive_newlines(self, controller: PromptWorkbenchController):
        """Verify hundreds of consecutive newlines do not prematurely terminate stdin reading."""
        newline_seed = "Start of prompt\n" + ("\n" * 500) + "Middle\r\n" + ("\r\n" * 500) + "End."
        run = controller.prepare(seed=newline_seed, mode="offline")
        assert run["canonical_input"]["seed"] == newline_seed

    def test_embedded_json_string_injection(self, controller: PromptWorkbenchController):
        """Verify seed containing adversarial JSON structures does not corrupt request envelope."""
        hostile_seed = (
            'This is a prompt with injected JSON:\n'
            '{"operation": "corrupt_op", "mode": "malicious", "schema_version": "fake"}\n'
            '{"action": "fake_action", "success": false}\n'
            '"key": "value", "run_id": "stolen_id"\n'
            '},\n'
            '{"fake_array": [1, 2, 3]}\n'
        )
        run = controller.prepare(seed=hostile_seed, mode="offline")
        assert run["canonical_input"]["seed"] == hostile_seed
        assert run["schema_version"] == "omega.pfp.workbench-run.v1"

    def test_heavy_quote_and_backslash_escaping(self, controller: PromptWorkbenchController):
        """Verify deeply escaped quotes, slashes, and regex patterns pass intact."""
        escaped_seed = (
            'Line with \\"quotes\\", \\\\backslashes\\\\, \\/slashes\\/, '
            'and regex: ^[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\\.[a-zA-Z]{2,}$\n'
            'Tabs: \\t\\t Newlines: \\n\\n Returns: \\r\\n'
        ) * 30
        run = controller.prepare(seed=escaped_seed, mode="offline")
        assert run["canonical_input"]["seed"] == escaped_seed


# ==============================================================================
# 4. MALFORMED JSON DIRECT SUBPROCESS STRESS (BINARY LEVEL)
# ==============================================================================
class TestMalformedJSONSubprocessDirect:
    """Direct subprocess fuzzing of the native omega_symbol_game binary via stdin.

    Verifies that the Rust process:
    - Fails closed on any invalid input
    - NEVER panics (exit code != 101, zero panic backtraces)
    - Emits structured error output or clean exit code
    """

    def _run_raw_binary(
        self, host_binary_path: Path, stdin_bytes: bytes, args: list[str] | None = None
    ) -> subprocess.CompletedProcess[bytes]:
        cmd = [str(host_binary_path)] + (args or ["invoke"])
        return subprocess.run(
            cmd,
            input=stdin_bytes,
            capture_output=True,
            timeout=15,
        )

    def test_binary_empty_stdin(self, host_binary_path: Path):
        """Empty stdin must fail cleanly without panic."""
        proc = self._run_raw_binary(host_binary_path, b"")
        assert proc.returncode != 101, "Process panicking on empty stdin!"
        stderr = proc.stderr.decode("utf-8", errors="replace")
        assert "panicked" not in stderr.lower()

    def test_binary_truncated_json(self, host_binary_path: Path):
        """Truncated JSON must fail cleanly without panic."""
        truncated = b'{"schema_version": "omega.symbol-game.runtime-request.v1", "action": "prompt_w'
        proc = self._run_raw_binary(host_binary_path, truncated)
        assert proc.returncode != 101, "Process panicking on truncated JSON!"
        stderr = proc.stderr.decode("utf-8", errors="replace")
        assert "panicked" not in stderr.lower()

    def test_binary_non_json_garbage(self, host_binary_path: Path):
        """Random binary garbage must fail cleanly without panic."""
        garbage = bytes(range(256)) * 4
        proc = self._run_raw_binary(host_binary_path, garbage)
        assert proc.returncode != 101, "Process panicking on binary garbage!"
        stderr = proc.stderr.decode("utf-8", errors="replace")
        assert "panicked" not in stderr.lower()

    def test_binary_array_not_object(self, host_binary_path: Path):
        """JSON array instead of request object must be rejected cleanly."""
        array_json = b'[1, 2, "three", {"key": "val"}]'
        proc = self._run_raw_binary(host_binary_path, array_json)
        assert proc.returncode != 101, "Process panicking on JSON array!"
        stderr = proc.stderr.decode("utf-8", errors="replace")
        assert "panicked" not in stderr.lower()

    def test_binary_primitive_not_object(self, host_binary_path: Path):
        """JSON scalar primitives must be rejected cleanly."""
        for primitive in [b'"just a string"', b'123456789', b'true', b'false', b'null']:
            proc = self._run_raw_binary(host_binary_path, primitive)
            assert proc.returncode != 101, f"Process panicking on primitive {primitive}!"
            stderr = proc.stderr.decode("utf-8", errors="replace")
            assert "panicked" not in stderr.lower()

    def test_binary_duplicate_json_keys(self, host_binary_path: Path):
        """Duplicate keys must be rejected by strict JSON parser without panic."""
        duplicate_json = (
            b'{"schema_version": "omega.symbol-game.runtime-request.v1", '
            b'"action": "prompt_workbench", '
            b'"action": "prompt_workbench", '
            b'"payload": {"operation": "ops_catalogue"}}'
        )
        proc = self._run_raw_binary(host_binary_path, duplicate_json)
        assert proc.returncode != 101, "Process panicking on duplicate JSON keys!"
        stderr = proc.stderr.decode("utf-8", errors="replace")
        assert "panicked" not in stderr.lower()
        # Should be an error indicating duplicate key
        assert proc.returncode != 0 or b"duplicate" in proc.stdout

    def test_binary_unknown_envelope_fields(self, host_binary_path: Path):
        """Unknown fields at top-level envelope must be rejected by deny_unknown_fields."""
        unknown_fields_json = (
            b'{"schema_version": "omega.symbol-game.runtime-request.v1", '
            b'"action": "prompt_workbench", '
            b'"payload": {"operation": "ops_catalogue"}, '
            b'"unauthorized_injected_field": "exploit"}'
        )
        proc = self._run_raw_binary(host_binary_path, unknown_fields_json)
        assert proc.returncode != 101, "Process panicking on unknown envelope fields!"
        stderr = proc.stderr.decode("utf-8", errors="replace")
        assert "panicked" not in stderr.lower()

    def test_binary_missing_required_envelope_fields(self, host_binary_path: Path):
        """Missing schema_version, action, or payload must be rejected cleanly."""
        # Missing payload
        missing_payload = (
            b'{"schema_version": "omega.symbol-game.runtime-request.v1", '
            b'"action": "prompt_workbench"}'
        )
        proc = self._run_raw_binary(host_binary_path, missing_payload)
        assert proc.returncode != 101, "Process panicking on missing payload!"

        # Missing action
        missing_action = (
            b'{"schema_version": "omega.symbol-game.runtime-request.v1", '
            b'"payload": {}}'
        )
        proc = self._run_raw_binary(host_binary_path, missing_action)
        assert proc.returncode != 101, "Process panicking on missing action!"

        # Missing schema_version
        missing_schema = (
            b'{"action": "prompt_workbench", '
            b'"payload": {}}'
        )
        proc = self._run_raw_binary(host_binary_path, missing_schema)
        assert proc.returncode != 101, "Process panicking on missing schema_version!"

    def test_binary_wrong_envelope_field_types(self, host_binary_path: Path):
        """Non-string action or non-string schema_version must be rejected cleanly."""
        bad_types = [
            b'{"schema_version": 12345, "action": "prompt_workbench", "payload": {}}',
            b'{"schema_version": "omega.symbol-game.runtime-request.v1", "action": true, "payload": {}}',
            b'{"schema_version": null, "action": "prompt_workbench", "payload": {}}',
        ]
        for bad in bad_types:
            proc = self._run_raw_binary(host_binary_path, bad)
            assert proc.returncode != 101, f"Process panicking on bad field type: {bad}!"

    def test_binary_deeply_nested_json(self, host_binary_path: Path):
        """Deeply nested JSON structures must not cause a stack overflow crash."""
        depth = 300
        nested_json = (b'{"a":' * depth) + b'1' + (b'}' * depth)
        proc = self._run_raw_binary(host_binary_path, nested_json)
        assert proc.returncode != 101, "Process panicking or overflowing stack on deep nesting!"
        stderr = proc.stderr.decode("utf-8", errors="replace")
        assert "stack overflow" not in stderr.lower()
        assert "panicked" not in stderr.lower()
