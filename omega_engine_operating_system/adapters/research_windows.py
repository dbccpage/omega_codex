"""Native Windows LPAC execution of bounded research workspaces, without paid calls."""

import hashlib
import json
import re
import tempfile
from pathlib import Path

from omega_engine_operating_system.adapters.windows_research_native import WindowsBoundary
from omega_engine_operating_system.adapters.windows_research_runtime import (
    runtime_bytes,
    runtime_digest,
)


class WindowsResearchRunner:
    def __init__(
        self, runtime, expected_sha256, *, timeout=20, memory=268435456, output_limit=65536
    ):
        if (
            not isinstance(expected_sha256, str)
            or re.fullmatch(r"[0-9a-f]{64}", expected_sha256) is None
        ):
            raise ValueError("PINNED_WINDOWS_RUNTIME_REQUIRED")
        if type(timeout) is not int or not 1 <= timeout <= 20:
            raise ValueError("TIME_BOUND_REQUIRED")
        if type(memory) is not int or not 33554432 <= memory <= 268435456:
            raise ValueError("MEMORY_BOUND_REQUIRED")
        if type(output_limit) is not int or not 1024 <= output_limit <= 65536:
            raise ValueError("OUTPUT_BOUND_REQUIRED")
        self.runtime, self.sha256 = Path(runtime), expected_sha256
        self.timeout, self.memory, self.output_limit = timeout, memory, output_limit
        self.image = "windows-lpac-v1:sha256:" + expected_sha256

    @property
    def configuration(self):
        return {
            "backend": "windows-lpac-v1",
            "runtime_sha256": self.sha256,
            "timeout_seconds": self.timeout,
            "memory_bytes": self.memory,
            "output_bytes": self.output_limit,
            "active_process_limit": 1,
            "cpu_count": 1,
            "cpu_time_seconds": self.timeout,
            "capabilities": ["registryRead"],
            "network_capabilities": [],
            "writable_workspace": False,
            "profile_created": False,
            "paid_campaign": "DEFERRED",
        }

    def execute(self, files, payload):
        if type(files) is not dict or not 1 <= len(files) <= 16 or "entrypoint.py" not in files:
            raise ValueError("WORKSPACE_PATH_REFUSED")
        if any(
            type(name) is not str
            or re.fullmatch(r"[a-z_]+\.(py|json|txt)", name) is None
            or name == "input.json"
            or name.split(".")[0].upper() in {"CON", "PRN", "AUX", "NUL"}
            for name in files
        ):
            raise ValueError("WORKSPACE_PATH_REFUSED")
        if any(type(raw) is not str or len(raw.encode()) > 65536 for raw in files.values()):
            raise ValueError("WORKSPACE_CONTENT_BOUND")
        inputs = json.dumps(payload, allow_nan=False).encode()
        if len(inputs) > 262144:
            raise ValueError("WORKSPACE_INPUT_BOUND")
        # Execute a copy of the authenticated bytes, never reopen the operator's runtime after hashing.
        runtime = runtime_bytes(self.runtime)
        if runtime_digest(runtime) != self.sha256:
            raise ValueError("WINDOWS_RUNTIME_CHANGED")
        boundary = WindowsBoundary()
        with tempfile.TemporaryDirectory(prefix="oe-lpac-") as temp:
            directory = Path(temp)
            for component in (directory, *directory.parents):
                if component.lstat().st_file_attributes & 0x400:
                    raise ValueError("WORKSPACE_REPARSE_POINT_REFUSED")
            (directory / "runtime").mkdir()
            (directory / "work").mkdir()
            for name, raw in runtime.items():
                (directory / "runtime" / name).write_bytes(raw)
            for name, raw in files.items():
                (directory / "work" / name).write_bytes(raw.encode())
            (directory / "work/input.json").write_bytes(inputs)
            before = {
                p.relative_to(directory).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in directory.rglob("*")
                if p.is_file()
            }
            result = boundary.execute(
                directory, timeout=self.timeout, memory=self.memory, output_limit=self.output_limit
            )
            after = {
                p.relative_to(directory).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in directory.rglob("*")
                if p.is_file()
            }
            if before != after:
                raise RuntimeError("READ_ONLY_WORKSPACE_CHANGED")
            return {
                **result,
                "image": self.image,
                "workspace_sha256": hashlib.sha256(
                    json.dumps(before, sort_keys=True).encode()
                ).hexdigest(),
            }

    def preflight(self):
        from omega_engine_operating_system.adapters.windows_research_probe import isolation_probe

        return isolation_probe(self)
