"""Frozen executor catalog and capability-bound invocation.

The catalog is populated by OEOS host code, then frozen before workflow
compilation.  Model output is data and cannot register an executor.
"""

from __future__ import annotations

import base64
import hashlib
import hmac
import json
import os
import subprocess
from dataclasses import dataclass
from typing import Callable, Dict, Final, Mapping, Optional, Sequence, Tuple

from .cas import content_digest


CAPABILITY_DOMAIN: Final[bytes] = b"omega.oewas.execution-capability.v1\x00"


class ExecutorError(RuntimeError):
    """Executor registration, capability, or invocation failure."""


def _canonical_bytes(value: object) -> bytes:
    return json.dumps(
        value,
        ensure_ascii=False,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")


@dataclass(frozen=True)
class CandidateOutput:
    payload: bytes
    content_type: str
    diagnostics: Tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if type(self.payload) is not bytes:
            raise ExecutorError("candidate payload must be exact bytes")
        if type(self.content_type) is not str or not self.content_type.strip():
            raise ExecutorError("candidate content_type must be non-empty")
        if type(self.diagnostics) is not tuple or any(type(x) is not str for x in self.diagnostics):
            raise ExecutorError("candidate diagnostics must be an exact tuple of strings")


@dataclass(frozen=True)
class ExecutorBinding:
    key: str
    implementation_digest: str
    mode: str
    command: Tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if type(self.key) is not str or not self.key.strip():
            raise ExecutorError("executor key must be non-empty")
        if type(self.implementation_digest) is not str or not self.implementation_digest.startswith("sha256:"):
            raise ExecutorError("executor implementation digest must be sha256-bound")
        if self.mode not in ("CALLABLE_TEST", "SUBPROCESS_JSON"):
            raise ExecutorError("unknown executor mode")
        if type(self.command) is not tuple or any(type(x) is not str or not x for x in self.command):
            raise ExecutorError("executor command must be an exact tuple of strings")
        if self.mode == "SUBPROCESS_JSON" and not self.command:
            raise ExecutorError("subprocess executor requires a command")
        if self.mode == "CALLABLE_TEST" and self.command:
            raise ExecutorError("callable executor cannot carry a command")


@dataclass(frozen=True)
class ExecutionCapability:
    plan_id: str
    node_id: str
    executor_key: str
    input_digests: Tuple[str, ...]
    budget: int
    nonce: str
    issuer_id: str
    signature: str


class CapabilityBroker:
    """HMAC reference broker for the RPC boundary.

    HMAC authenticates the issuing OEOS process.  It is not a semantic proof.
    Production deployments replace this in-process reference with a separate
    broker service and inaccessible key custody.
    """

    def __init__(self, issuer_id: str, secret: bytes) -> None:
        if type(issuer_id) is not str or not issuer_id.strip():
            raise ExecutorError("capability issuer_id must be non-empty")
        if type(secret) is not bytes or len(secret) < 32:
            raise ExecutorError("capability secret must contain at least 32 bytes")
        self._issuer_id = issuer_id
        self._secret = secret

    @staticmethod
    def _payload(
        plan_id: str,
        node_id: str,
        executor_key: str,
        input_digests: Tuple[str, ...],
        budget: int,
        nonce: str,
        issuer_id: str,
    ) -> bytes:
        return _canonical_bytes(
            {
                "plan_id": plan_id,
                "node_id": node_id,
                "executor_key": executor_key,
                "input_digests": list(input_digests),
                "budget": budget,
                "nonce": nonce,
                "issuer_id": issuer_id,
            }
        )

    def issue(
        self,
        plan_id: str,
        node_id: str,
        executor_key: str,
        input_digests: Tuple[str, ...],
        budget: int,
        nonce: str,
    ) -> ExecutionCapability:
        for label, value in (
            ("plan_id", plan_id),
            ("node_id", node_id),
            ("executor_key", executor_key),
            ("nonce", nonce),
        ):
            if type(value) is not str or not value.strip():
                raise ExecutorError(f"{label} must be a non-empty exact string")
        if type(input_digests) is not tuple or any(type(x) is not str for x in input_digests):
            raise ExecutorError("input digests must be an exact tuple")
        if type(budget) is not int or budget < 1:
            raise ExecutorError("capability budget must be positive")
        payload = self._payload(
            plan_id, node_id, executor_key, input_digests, budget, nonce, self._issuer_id
        )
        signature = "hmac-sha256:" + hmac.new(
            self._secret, CAPABILITY_DOMAIN + payload, hashlib.sha256
        ).hexdigest()
        return ExecutionCapability(
            plan_id=plan_id,
            node_id=node_id,
            executor_key=executor_key,
            input_digests=input_digests,
            budget=budget,
            nonce=nonce,
            issuer_id=self._issuer_id,
            signature=signature,
        )

    def verify(self, capability: ExecutionCapability) -> bool:
        if type(capability) is not ExecutionCapability:
            return False
        try:
            expected = self.issue(
                capability.plan_id,
                capability.node_id,
                capability.executor_key,
                capability.input_digests,
                capability.budget,
                capability.nonce,
            )
        except ExecutorError:
            return False
        return capability.issuer_id == self._issuer_id and hmac.compare_digest(
            capability.signature, expected.signature
        )


ExecutorCallable = Callable[[Tuple[bytes, ...]], CandidateOutput]


class ExecutorCatalog:
    """Host-populated executor table that becomes immutable before use."""

    def __init__(self) -> None:
        self._bindings: Dict[str, ExecutorBinding] = {}
        self._callables: Dict[str, ExecutorCallable] = {}
        self._frozen_bindings: Tuple[ExecutorBinding, ...] = ()
        self._frozen_callables: Tuple[Tuple[str, ExecutorCallable], ...] = ()
        self._frozen = False

    @property
    def frozen(self) -> bool:
        return self._frozen

    def register_callable(
        self,
        key: str,
        implementation_digest: str,
        executor: ExecutorCallable,
    ) -> ExecutorBinding:
        if self._frozen:
            raise ExecutorError("executor catalog is frozen")
        if not callable(executor):
            raise ExecutorError("executor must be callable")
        binding = ExecutorBinding(key, implementation_digest, "CALLABLE_TEST")
        self._register(binding)
        self._callables[key] = executor
        return binding

    def register_subprocess(
        self,
        key: str,
        implementation_digest: str,
        command: Sequence[str],
    ) -> ExecutorBinding:
        if self._frozen:
            raise ExecutorError("executor catalog is frozen")
        binding = ExecutorBinding(key, implementation_digest, "SUBPROCESS_JSON", tuple(command))
        self._register(binding)
        return binding

    def _register(self, binding: ExecutorBinding) -> None:
        if binding.key in self._bindings:
            raise ExecutorError("duplicate executor key")
        self._bindings[binding.key] = binding

    def freeze(self) -> None:
        if self._frozen:
            return
        self._frozen_bindings = tuple(
            self._bindings[key] for key in sorted(self._bindings)
        )
        self._frozen_callables = tuple(
            (key, self._callables[key]) for key in sorted(self._callables)
        )
        self._bindings.clear()
        self._callables.clear()
        self._frozen = True

    def binding(self, key: str) -> ExecutorBinding:
        if not self._frozen:
            raise ExecutorError("executor catalog must be frozen before resolution")
        matches = tuple(item for item in self._frozen_bindings if item.key == key)
        if len(matches) != 1:
            raise ExecutorError("executor key is not bound exactly once")
        return matches[0]

    def bindings(self) -> Mapping[str, ExecutorBinding]:
        if not self._frozen:
            raise ExecutorError("executor catalog must be frozen before inspection")
        return {item.key: item for item in self._frozen_bindings}

    def invoke(
        self,
        binding: ExecutorBinding,
        capability: ExecutionCapability,
        broker: CapabilityBroker,
        inputs: Tuple[bytes, ...],
        timeout_seconds: float = 30.0,
        environment: Optional[Mapping[str, str]] = None,
    ) -> CandidateOutput:
        if type(binding) is not ExecutorBinding or self.binding(binding.key) != binding:
            raise ExecutorError("executor binding is not the frozen catalog binding")
        if not broker.verify(capability):
            raise ExecutorError("execution capability signature is invalid")
        if capability.executor_key != binding.key:
            raise ExecutorError("execution capability targets a different executor")
        if type(inputs) is not tuple or any(type(x) is not bytes for x in inputs):
            raise ExecutorError("executor inputs must be an exact tuple of bytes")
        if tuple(content_digest(item) for item in inputs) != capability.input_digests:
            raise ExecutorError("execution capability does not bind the supplied input bytes")
        if binding.mode == "CALLABLE_TEST":
            callables = tuple(
                function for key, function in self._frozen_callables if key == binding.key
            )
            if len(callables) != 1:
                raise ExecutorError("callable executor is not bound exactly once")
            candidate = callables[0](inputs)
            if type(candidate) is not CandidateOutput:
                raise ExecutorError("executor returned a non-candidate object")
            return candidate
        request = _canonical_bytes(
            {"inputs": [base64.b64encode(item).decode("ascii") for item in inputs]}
        )
        # Windows process creation requires a small OS environment even when
        # the executor command is absolute.  Copy only the declared bootstrap
        # keys; provider credentials and the caller's ambient environment stay
        # outside the worker unless explicitly supplied.
        bootstrap_keys = (
            "COMSPEC",
            "PATH",
            "PATHEXT",
            "SystemRoot",
            "TEMP",
            "TMP",
            "WINDIR",
        )
        safe_environment = {
            key: os.environ[key] for key in bootstrap_keys if key in os.environ
        }
        safe_environment.update(dict(environment or {}))
        try:
            completed = subprocess.run(
                list(binding.command),
                input=request,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                shell=False,
                check=False,
                timeout=timeout_seconds,
                env=safe_environment,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            raise ExecutorError("isolated executor failed to complete") from exc
        if completed.returncode != 0:
            raise ExecutorError("isolated executor refused or failed")
        try:
            value = json.loads(completed.stdout.decode("utf-8"))
            if type(value) is not dict or set(value) - {"payload_b64", "content_type", "diagnostics"}:
                raise ValueError("unexpected response fields")
            diagnostics = value.get("diagnostics", [])
            if type(diagnostics) is not list or any(type(x) is not str for x in diagnostics):
                raise ValueError("invalid diagnostics")
            return CandidateOutput(
                payload=base64.b64decode(value["payload_b64"], validate=True),
                content_type=value["content_type"],
                diagnostics=tuple(diagnostics),
            )
        except (KeyError, TypeError, ValueError, UnicodeError, json.JSONDecodeError) as exc:
            raise ExecutorError("isolated executor returned malformed JSON") from exc


def digest_python_file(path: str) -> str:
    with open(path, "rb") as stream:
        payload = stream.read()
    return "sha256:" + hashlib.sha256(payload).hexdigest()


__all__ = [
    "CAPABILITY_DOMAIN",
    "CandidateOutput",
    "CapabilityBroker",
    "ExecutionCapability",
    "ExecutorBinding",
    "ExecutorCatalog",
    "ExecutorError",
    "digest_python_file",
]
