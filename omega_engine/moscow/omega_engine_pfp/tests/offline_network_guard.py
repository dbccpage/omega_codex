"""Opt-in pytest plugin forbidding socket connections. AuthorityEffect: None.

Load with -p omega_engine_pfp.tests.offline_network_guard.
"""

import socket


_orig_connect = socket.socket.connect
_orig_socketpair = getattr(socket, "socketpair", None)


def _blocked(*args, **kwargs):
    raise RuntimeError("P0_OFFLINE_VALIDATION_NETWORK_FORBIDDEN")


def _safe_socketpair(*args, **kwargs):
    socket.socket.connect = _orig_connect
    try:
        return _orig_socketpair(*args, **kwargs)
    finally:
        socket.socket.connect = _blocked


socket.socket.connect = _blocked
socket.socket.connect_ex = _blocked
if _orig_socketpair is not None:
    socket.socketpair = _safe_socketpair

