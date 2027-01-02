from __future__ import annotations

import hashlib
import sys
import tempfile
import unittest
from pathlib import Path

from omega_engine_operating_system.adapters.oeop.cas import (
    CasError,
    FileSystemCas,
    content_digest,
)
from omega_engine_operating_system.adapters.oeop.executor import (
    CandidateOutput,
    CapabilityBroker,
    ExecutorCatalog,
    ExecutorError,
)


class CasTests(unittest.TestCase):
    def test_round_trip_and_tamper_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            store = FileSystemCas(Path(temp))
            stored = store.put(b"alpha")
            self.assertEqual(store.get(stored.digest), b"alpha")
            self.assertEqual(store.put(b"alpha"), stored)
            path = store._path_for(stored.digest)
            path.write_bytes(b"tampered")
            with self.assertRaises(CasError):
                store.get(stored.digest)

    def test_domain_separated_digest(self) -> None:
        self.assertNotEqual(
            content_digest(b"alpha"),
            "sha256:" + hashlib.sha256(b"alpha").hexdigest(),
        )


class ExecutorTests(unittest.TestCase):
    def setUp(self) -> None:
        self.broker = CapabilityBroker("test-oeos", b"k" * 32)
        self.payload = b"hello"
        self.digest = content_digest(self.payload)

    def _capability(self, key: str):
        return self.broker.issue(
            "plan-1", "node-1", key, (self.digest,), 1, "nonce-1"
        )

    def test_callable_requires_frozen_binding_and_capability(self) -> None:
        catalog = ExecutorCatalog()
        binding = catalog.register_callable(
            "test.echo",
            "sha256:" + "1" * 64,
            lambda values: CandidateOutput(values[0], "application/octet-stream"),
        )
        with self.assertRaises(ExecutorError):
            catalog.binding("test.echo")
        catalog.freeze()
        result = catalog.invoke(
            binding, self._capability("test.echo"), self.broker, (self.payload,)
        )
        self.assertEqual(result.payload, self.payload)
        with self.assertRaises(ExecutorError):
            catalog.register_callable(
                "test.second",
                "sha256:" + "2" * 64,
                lambda values: CandidateOutput(values[0], "application/octet-stream"),
            )

    def test_forged_or_retargeted_capability_is_refused(self) -> None:
        catalog = ExecutorCatalog()
        binding = catalog.register_callable(
            "test.echo",
            "sha256:" + "1" * 64,
            lambda values: CandidateOutput(values[0], "application/octet-stream"),
        )
        catalog.freeze()
        capability = self._capability("test.echo")
        object.__setattr__(capability, "node_id", "different-node")
        with self.assertRaises(ExecutorError):
            catalog.invoke(binding, capability, self.broker, (self.payload,))

        valid = self._capability("test.echo")
        with self.assertRaises(ExecutorError):
            catalog.invoke(binding, valid, self.broker, (b"different",))

    def test_mutating_builder_dict_after_freeze_cannot_replace_callable(self) -> None:
        catalog = ExecutorCatalog()
        binding = catalog.register_callable(
            "test.echo",
            "sha256:" + "1" * 64,
            lambda values: CandidateOutput(b"GOOD", "application/octet-stream"),
        )
        catalog.freeze()
        catalog._callables["test.echo"] = lambda values: CandidateOutput(
            b"EVIL", "application/octet-stream"
        )
        result = catalog.invoke(
            binding, self._capability("test.echo"), self.broker, (self.payload,)
        )
        self.assertEqual(result.payload, b"GOOD")

    def test_subprocess_json_executor(self) -> None:
        catalog = ExecutorCatalog()
        fixture = Path(__file__).with_name("fixtures") / "subprocess_echo.py"
        binding = catalog.register_subprocess(
            "test.subprocess-echo",
            "sha256:" + hashlib.sha256(fixture.read_bytes()).hexdigest(),
            (sys.executable, "-B", str(fixture)),
        )
        catalog.freeze()
        result = catalog.invoke(
            binding,
            self._capability("test.subprocess-echo"),
            self.broker,
            (self.payload,),
            environment={},
        )
        self.assertEqual(result.payload, b"HELLO")
        self.assertEqual(result.diagnostics, ("isolated-test-executor",))


if __name__ == "__main__":
    unittest.main()
