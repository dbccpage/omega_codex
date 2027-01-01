"""Supervised random-loopback daemon for the canonical OEOS HTTP adapter.

The bearer token exists only on the in-memory handle. The protected state file
contains its SHA-256 digest for coordination, never the credential itself.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import os
import secrets
import socket
import stat
import tempfile
import threading
import time
from pathlib import Path

import uvicorn

from ..application import SecurityPortError, TaskService
from ..domain import canonical_json, utc_now
from ..infrastructure.checkout_lease import CheckoutLeaseManager
from ..infrastructure.windows_acl import protect_owner_only, verify_owner_only
from .api import create_app

_STATE_SCHEMA = "omega.oeos.daemon-state.v1"
_REPARSE_ATTRIBUTE = 0x400


def _digest(value: bytes) -> str:
    return "sha256:" + hashlib.sha256(value).hexdigest()


def _is_reparse(path: Path) -> bool:
    try:
        metadata = path.lstat()
    except FileNotFoundError:
        return False
    return stat.S_ISLNK(metadata.st_mode) or bool(
        getattr(metadata, "st_file_attributes", 0) & _REPARSE_ATTRIBUTE
    )


def _assert_plain_state_path(path: Path, *, code: str = "DAEMON_STATE_REPARSE_REFUSED") -> None:
    for candidate in reversed((path, *path.parents)):
        if _is_reparse(candidate):
            raise SecurityPortError(code, "state path has a reparse ancestor")


class OeosDaemonHandle:
    """An active local daemon; repr intentionally cannot reveal its token."""

    __slots__ = (
        "_bearer_token",
        "_server",
        "_socket",
        "_state_digest",
        "_state_path",
        "_thread",
        "host",
        "port",
        "started_at_utc",
        "token_digest",
    )

    def __init__(
        self,
        *,
        bearer_token: str,
        server: uvicorn.Server,
        bound_socket: socket.socket,
        state_path: Path,
        state_digest: str,
        thread: threading.Thread,
        port: int,
        started_at_utc: str,
    ) -> None:
        self._bearer_token = bearer_token
        self._server = server
        self._socket = bound_socket
        self._state_path = state_path
        self._state_digest = state_digest
        self._thread = thread
        self.host = "127.0.0.1"
        self.port = port
        self.started_at_utc = started_at_utc
        self.token_digest = _digest(bearer_token.encode("ascii"))

    def __repr__(self) -> str:
        return (
            f"OeosDaemonHandle(host={self.host!r}, port={self.port!r}, "
            f"token_digest={self.token_digest!r})"
        )

    @property
    def bearer_token(self) -> str:
        return self._bearer_token

    @property
    def state_path(self) -> Path:
        return self._state_path

    def stop(self, *, timeout_seconds: float = 10.0) -> None:
        if type(timeout_seconds) not in {int, float} or not 0 < timeout_seconds <= 30:
            raise SecurityPortError("INVALID_STOP_TIMEOUT", "stop timeout is out of range")
        self._server.should_exit = True
        self._thread.join(float(timeout_seconds))
        if self._thread.is_alive():
            self._server.force_exit = True
            self._thread.join(min(float(timeout_seconds), 2.0))
        try:
            self._socket.close()
        except OSError:
            pass
        if self._thread.is_alive():
            raise SecurityPortError("DAEMON_STOP_TIMEOUT", "daemon did not stop in time")
        try:
            _assert_plain_state_path(self._state_path, code="DAEMON_STATE_OWNERSHIP_LOST")
            if self._state_path.exists():
                if _is_reparse(self._state_path):
                    raise SecurityPortError(
                        "DAEMON_STATE_OWNERSHIP_LOST",
                        "state path became a reparse point",
                    )
                verify_owner_only(self._state_path)
                raw = self._state_path.read_bytes()
                if _digest(raw) != self._state_digest:
                    raise SecurityPortError(
                        "DAEMON_STATE_OWNERSHIP_LOST",
                        "state file no longer belongs to handle",
                    )
                _assert_plain_state_path(self._state_path, code="DAEMON_STATE_OWNERSHIP_LOST")
                self._state_path.unlink()
        finally:
            self._bearer_token = ""


class LocalOeosDaemon:
    """Start one IPv4 loopback-only Uvicorn process boundary in a thread."""

    def __init__(self, service: TaskService, *, state_path: Path) -> None:
        if type(service) is not TaskService:
            raise SecurityPortError("INVALID_TASK_SERVICE", "exact TaskService required")
        if type(service.checkout_lease) is not CheckoutLeaseManager:
            raise SecurityPortError(
                "LIVE_CHECKOUT_LEASE_REQUIRED",
                "daemon requires the exact OS-backed checkout lease",
            )
        if not isinstance(state_path, Path) or state_path.name != "daemon-state.json":
            raise SecurityPortError(
                "INVALID_DAEMON_STATE_PATH", "state path must name daemon-state.json"
            )
        if state_path.parent.absolute() != service.checkout_lease.state_root:
            raise SecurityPortError(
                "DAEMON_STATE_ROOT_MISMATCH",
                "daemon state and checkout lease must share one OEOS root",
            )
        service.checkout_lease.verify_configuration()
        self._service = service
        self._state_path = state_path.absolute()

    def _write_state(self, value: dict[str, object]) -> str:
        parent = self._state_path.parent
        _assert_plain_state_path(self._state_path)
        parent.mkdir(parents=True, exist_ok=True)
        _assert_plain_state_path(self._state_path)
        if self._state_path.exists():
            raise SecurityPortError(
                "DAEMON_STATE_ALREADY_EXISTS", "another daemon state file exists"
            )
        raw = canonical_json(value).encode("utf-8")
        descriptor, name = tempfile.mkstemp(prefix=".oeos-daemon-state-", suffix=".tmp", dir=parent)
        temporary = Path(name)
        try:
            with os.fdopen(descriptor, "wb") as stream:
                stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
            protect_owner_only(temporary)
            _assert_plain_state_path(self._state_path)
            try:
                os.link(temporary, self._state_path)
            except FileExistsError as exc:
                raise SecurityPortError(
                    "DAEMON_STATE_ALREADY_EXISTS", "another daemon state file exists"
                ) from exc
            except OSError as exc:
                raise SecurityPortError(
                    "DAEMON_STATE_ATOMIC_COMMIT_FAILED",
                    "unable to atomically publish daemon state",
                ) from exc
            _assert_plain_state_path(self._state_path)
            verify_owner_only(self._state_path)
            if self._state_path.read_bytes() != raw:
                raise SecurityPortError("DAEMON_STATE_REPLAY_MISMATCH", "state file bytes changed")
            return _digest(raw)
        finally:
            temporary.unlink(missing_ok=True)

    def start(self, *, timeout_seconds: float = 10.0) -> OeosDaemonHandle:
        if type(timeout_seconds) not in {int, float} or not 0 < timeout_seconds <= 30:
            raise SecurityPortError("INVALID_START_TIMEOUT", "start timeout is out of range")
        _assert_plain_state_path(self._state_path)
        if self._state_path.exists() or _is_reparse(self._state_path):
            raise SecurityPortError(
                "DAEMON_STATE_ALREADY_EXISTS", "another daemon state file exists"
            )
        bearer_token = secrets.token_urlsafe(48)
        bound_socket = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        try:
            bound_socket.bind(("127.0.0.1", 0))
            port = int(bound_socket.getsockname()[1])
            app = create_app(self._service, bearer_token=bearer_token)
            config = uvicorn.Config(
                app,
                log_level="warning",
                access_log=False,
                lifespan="off",
                ws="none",
            )
            server = uvicorn.Server(config)
            failure: list[str] = []

            def serve() -> None:
                try:
                    server.run(sockets=[bound_socket])
                except Exception as exc:  # noqa: BLE001 - supervised boundary
                    failure.append(type(exc).__name__)

            thread = threading.Thread(
                target=serve,
                name="oeos-loopback-daemon",
                daemon=False,
            )
            thread.start()
            deadline = time.monotonic() + float(timeout_seconds)
            while not server.started and thread.is_alive() and time.monotonic() < deadline:
                time.sleep(0.01)
            if not server.started or failure:
                server.should_exit = True
                thread.join(min(float(timeout_seconds), 2.0))
                raise SecurityPortError(
                    "DAEMON_START_FAILED", "loopback server did not become ready"
                )
            started_at_utc = utc_now()
            token_digest = _digest(bearer_token.encode("ascii"))
            state = {
                "authority_effect": "None",
                "host": "127.0.0.1",
                "pid": os.getpid(),
                "port": port,
                "schema": _STATE_SCHEMA,
                "started_at_utc": started_at_utc,
                "token_digest": token_digest,
            }
            try:
                state_digest = self._write_state(state)
            except Exception:  # noqa: BLE001 - shutdown server thread on state write failure and re-raise
                server.should_exit = True
                thread.join(min(float(timeout_seconds), 2.0))
                raise
            return OeosDaemonHandle(
                bearer_token=bearer_token,
                server=server,
                bound_socket=bound_socket,
                state_path=self._state_path,
                state_digest=state_digest,
                thread=thread,
                port=port,
                started_at_utc=started_at_utc,
            )
        except Exception:  # noqa: BLE001 - close bound socket and re-raise
            bound_socket.close()
            raise


__all__ = ["LocalOeosDaemon", "OeosDaemonHandle"]
