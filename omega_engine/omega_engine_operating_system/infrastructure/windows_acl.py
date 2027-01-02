"""Windows owner-only DACL application and replay for OEOS state files.

`chmod` is not treated as access-control evidence on Windows. The live adapter
sets a protected DACL with one full-control ACE for the current process user,
then converts the applied descriptor back to SDDL for exact replay.
AuthorityEffect: None.
"""

from __future__ import annotations

import ctypes
import hashlib
import sys
from ctypes import wintypes
from dataclasses import dataclass
from pathlib import Path

from ..application import SecurityPortError

_TOKEN_QUERY = 0x0008
_TOKEN_USER = 1
_SDDL_REVISION_1 = 1
_DACL_SECURITY_INFORMATION = 0x00000004
_PROTECTED_DACL_SECURITY_INFORMATION = 0x80000000


@dataclass(frozen=True, slots=True)
class OwnerOnlyAclEvidence:
    protected: bool
    ace_count: int
    descriptor_sha256: str
    authority_effect: str = "None"


def _require_windows() -> None:
    if sys.platform != "win32":
        raise SecurityPortError(
            "WINDOWS_ACL_PLATFORM_UNAVAILABLE", "owner-only DACL requires win32"
        )


def _apis():
    _require_windows()
    return (
        ctypes.WinDLL("advapi32", use_last_error=True),
        ctypes.WinDLL("kernel32", use_last_error=True),
    )


def _local_free(kernel32, pointer) -> None:
    if pointer:
        kernel32.LocalFree.argtypes = [wintypes.HLOCAL]
        kernel32.LocalFree.restype = wintypes.HLOCAL
        kernel32.LocalFree(ctypes.cast(pointer, wintypes.HLOCAL))


def _current_user_sid_string() -> str:
    advapi32, kernel32 = _apis()
    token = wintypes.HANDLE()
    advapi32.OpenProcessToken.argtypes = [
        wintypes.HANDLE,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.HANDLE),
    ]
    advapi32.OpenProcessToken.restype = wintypes.BOOL
    advapi32.GetTokenInformation.argtypes = [
        wintypes.HANDLE,
        wintypes.DWORD,
        wintypes.LPVOID,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.DWORD),
    ]
    advapi32.GetTokenInformation.restype = wintypes.BOOL
    kernel32.GetCurrentProcess.restype = wintypes.HANDLE
    kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
    kernel32.CloseHandle.restype = wintypes.BOOL
    if not advapi32.OpenProcessToken(
        kernel32.GetCurrentProcess(), _TOKEN_QUERY, ctypes.byref(token)
    ):
        raise SecurityPortError(
            "WINDOWS_ACL_QUERY_FAILED", f"OpenProcessToken {ctypes.get_last_error()}"
        )
    try:
        needed = wintypes.DWORD()
        advapi32.GetTokenInformation(token, _TOKEN_USER, None, 0, ctypes.byref(needed))
        if not needed.value:
            raise SecurityPortError(
                "WINDOWS_ACL_QUERY_FAILED", "current-user token has no SID"
            )
        buffer = ctypes.create_string_buffer(needed.value)
        if not advapi32.GetTokenInformation(
            token,
            _TOKEN_USER,
            buffer,
            needed,
            ctypes.byref(needed),
        ):
            raise SecurityPortError(
                "WINDOWS_ACL_QUERY_FAILED",
                f"GetTokenInformation {ctypes.get_last_error()}",
            )
        sid_pointer = ctypes.cast(buffer, ctypes.POINTER(ctypes.c_void_p))[0]
        converted = wintypes.LPWSTR()
        advapi32.ConvertSidToStringSidW.argtypes = [
            ctypes.c_void_p,
            ctypes.POINTER(wintypes.LPWSTR),
        ]
        advapi32.ConvertSidToStringSidW.restype = wintypes.BOOL
        if not advapi32.ConvertSidToStringSidW(sid_pointer, ctypes.byref(converted)):
            raise SecurityPortError(
                "WINDOWS_ACL_QUERY_FAILED", f"ConvertSid {ctypes.get_last_error()}"
            )
        try:
            return str(converted.value)
        finally:
            _local_free(kernel32, converted)
    finally:
        kernel32.CloseHandle(token)


def _descriptor_for_file(path: Path) -> str:
    advapi32, kernel32 = _apis()
    information = _DACL_SECURITY_INFORMATION
    needed = wintypes.DWORD()
    advapi32.GetFileSecurityW.argtypes = [
        wintypes.LPCWSTR,
        wintypes.DWORD,
        wintypes.LPVOID,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.DWORD),
    ]
    advapi32.GetFileSecurityW.restype = wintypes.BOOL
    advapi32.GetFileSecurityW(str(path), information, None, 0, ctypes.byref(needed))
    if not needed.value:
        raise SecurityPortError(
            "WINDOWS_ACL_QUERY_FAILED", f"GetFileSecurity {ctypes.get_last_error()}"
        )
    descriptor = ctypes.create_string_buffer(needed.value)
    if not advapi32.GetFileSecurityW(
        str(path), information, descriptor, needed, ctypes.byref(needed)
    ):
        raise SecurityPortError(
            "WINDOWS_ACL_QUERY_FAILED", f"GetFileSecurity {ctypes.get_last_error()}"
        )
    converted = wintypes.LPWSTR()
    converted_length = wintypes.ULONG()
    advapi32.ConvertSecurityDescriptorToStringSecurityDescriptorW.argtypes = [
        wintypes.LPVOID,
        wintypes.DWORD,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.LPWSTR),
        ctypes.POINTER(wintypes.ULONG),
    ]
    advapi32.ConvertSecurityDescriptorToStringSecurityDescriptorW.restype = (
        wintypes.BOOL
    )
    if not advapi32.ConvertSecurityDescriptorToStringSecurityDescriptorW(
        descriptor,
        _SDDL_REVISION_1,
        information,
        ctypes.byref(converted),
        ctypes.byref(converted_length),
    ):
        raise SecurityPortError(
            "WINDOWS_ACL_QUERY_FAILED", f"ConvertDescriptor {ctypes.get_last_error()}"
        )
    try:
        return str(converted.value)
    finally:
        _local_free(kernel32, converted)


def protect_owner_only(path: Path) -> OwnerOnlyAclEvidence:
    if not isinstance(path, Path) or not path.is_file() or path.is_symlink():
        raise SecurityPortError("INVALID_STATE_FILE", "state path is not a plain file")
    advapi32, kernel32 = _apis()
    sid = _current_user_sid_string()
    expected = f"D:P(A;;FA;;;{sid})"
    descriptor = wintypes.LPVOID()
    descriptor_size = wintypes.ULONG()
    advapi32.ConvertStringSecurityDescriptorToSecurityDescriptorW.argtypes = [
        wintypes.LPCWSTR,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.LPVOID),
        ctypes.POINTER(wintypes.ULONG),
    ]
    advapi32.ConvertStringSecurityDescriptorToSecurityDescriptorW.restype = (
        wintypes.BOOL
    )
    if not advapi32.ConvertStringSecurityDescriptorToSecurityDescriptorW(
        expected,
        _SDDL_REVISION_1,
        ctypes.byref(descriptor),
        ctypes.byref(descriptor_size),
    ):
        raise SecurityPortError(
            "WINDOWS_ACL_APPLY_FAILED",
            f"ConvertStringDescriptor {ctypes.get_last_error()}",
        )
    try:
        advapi32.SetFileSecurityW.argtypes = [
            wintypes.LPCWSTR,
            wintypes.DWORD,
            wintypes.LPVOID,
        ]
        advapi32.SetFileSecurityW.restype = wintypes.BOOL
        if not advapi32.SetFileSecurityW(
            str(path),
            _DACL_SECURITY_INFORMATION | _PROTECTED_DACL_SECURITY_INFORMATION,
            descriptor,
        ):
            raise SecurityPortError(
                "WINDOWS_ACL_APPLY_FAILED", f"SetFileSecurity {ctypes.get_last_error()}"
            )
    finally:
        _local_free(kernel32, descriptor)
    observed = _descriptor_for_file(path)
    if observed != expected:
        raise SecurityPortError(
            "WINDOWS_ACL_REPLAY_MISMATCH", "state DACL is not current-user-only"
        )
    return OwnerOnlyAclEvidence(
        protected=True,
        ace_count=1,
        descriptor_sha256="sha256:" + hashlib.sha256(observed.encode()).hexdigest(),
    )


def verify_owner_only(path: Path) -> OwnerOnlyAclEvidence:
    if not isinstance(path, Path) or not path.is_file() or path.is_symlink():
        raise SecurityPortError("INVALID_STATE_FILE", "state path is not a plain file")
    sid = _current_user_sid_string()
    observed = _descriptor_for_file(path)
    if observed != f"D:P(A;;FA;;;{sid})":
        raise SecurityPortError(
            "WINDOWS_ACL_REPLAY_MISMATCH", "state DACL is not current-user-only"
        )
    return OwnerOnlyAclEvidence(
        protected=True,
        ace_count=1,
        descriptor_sha256="sha256:" + hashlib.sha256(observed.encode()).hexdigest(),
    )


__all__ = ["OwnerOnlyAclEvidence", "protect_owner_only", "verify_owner_only"]
