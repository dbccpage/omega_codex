"""Win32 LPAC launch boundary for the research runner; never an unrestricted fallback."""

import ctypes as C
import os
import subprocess
import time
import uuid
from ctypes import wintypes as W
from pathlib import Path

P = C.c_void_p
SIZE = C.c_size_t


class SecurityAttributes(C.Structure):
    _fields_ = [("length", W.DWORD), ("descriptor", P), ("inherit", W.BOOL)]


class SecurityCapabilities(C.Structure):
    _fields_ = [("sid", P), ("capabilities", P), ("count", W.DWORD), ("reserved", W.DWORD)]


class SidAndAttributes(C.Structure):
    _fields_ = [("sid", P), ("attributes", W.DWORD)]


class StartupInfo(C.Structure):
    _fields_ = [
        ("cb", W.DWORD),
        ("reserved", W.LPWSTR),
        ("desktop", W.LPWSTR),
        ("title", W.LPWSTR),
        *[
            (name, W.DWORD)
            for name in ("x", "y", "xsize", "ysize", "xchars", "ychars", "fill", "flags")
        ],
        ("show", W.WORD),
        ("reserved_size", W.WORD),
        ("reserved_bytes", P),
        ("stdin", W.HANDLE),
        ("stdout", W.HANDLE),
        ("stderr", W.HANDLE),
    ]


class StartupInfoEx(C.Structure):
    _fields_ = [("info", StartupInfo), ("attributes", P)]


class ProcessInfo(C.Structure):
    _fields_ = [("process", W.HANDLE), ("thread", W.HANDLE), ("pid", W.DWORD), ("tid", W.DWORD)]


class BasicLimits(C.Structure):
    _fields_ = [
        ("process_time", C.c_int64),
        ("job_time", C.c_int64),
        ("flags", W.DWORD),
        ("min_working", SIZE),
        ("max_working", SIZE),
        ("processes", W.DWORD),
        ("affinity", SIZE),
        ("priority", W.DWORD),
        ("scheduling", W.DWORD),
    ]


class ExtendedLimits(C.Structure):
    _fields_ = [
        ("basic", BasicLimits),
        ("io", C.c_uint64 * 6),
        ("process_memory", SIZE),
        ("job_memory", SIZE),
        ("peak_process", SIZE),
        ("peak_job", SIZE),
    ]


class UnicodeString(C.Structure):
    _fields_ = [("length", W.WORD), ("maximum", W.WORD), ("buffer", P)]


class TokenAttribute(C.Structure):
    _fields_ = [
        ("name", UnicodeString),
        ("kind", W.WORD),
        ("reserved", W.WORD),
        ("flags", W.DWORD),
        ("count", W.DWORD),
        ("values", P),
    ]


class TokenAttributes(C.Structure):
    _fields_ = [
        ("version", W.WORD),
        ("reserved", W.WORD),
        ("count", W.DWORD),
        ("attributes", C.POINTER(TokenAttribute)),
    ]


class WindowsBoundary:
    def __init__(self):
        if os.name != "nt" or C.sizeof(P) != 8:
            raise RuntimeError("WINDOWS_X64_REQUIRED")
        self.k = C.WinDLL("kernel32", use_last_error=True)
        self.a = C.WinDLL("advapi32", use_last_error=True)
        self.u = C.WinDLL("userenv", use_last_error=True)
        signatures = {
            "CreateJobObjectW": (W.HANDLE, [P, W.LPCWSTR]),
            "SetInformationJobObject": (W.BOOL, [W.HANDLE, C.c_int, P, W.DWORD]),
            "QueryInformationJobObject": (W.BOOL, [W.HANDLE, C.c_int, P, W.DWORD, P]),
            "TerminateJobObject": (W.BOOL, [W.HANDLE, W.UINT]),
            "CloseHandle": (W.BOOL, [W.HANDLE]),
            "CreatePipe": (W.BOOL, [P, P, P, W.DWORD]),
            "SetHandleInformation": (W.BOOL, [W.HANDLE, W.DWORD, W.DWORD]),
            "InitializeProcThreadAttributeList": (W.BOOL, [P, W.DWORD, W.DWORD, P]),
            "UpdateProcThreadAttribute": (W.BOOL, [P, W.DWORD, SIZE, P, SIZE, P, P]),
            "DeleteProcThreadAttributeList": (None, [P]),
            "CreateProcessW": (
                W.BOOL,
                [W.LPCWSTR, W.LPWSTR, P, P, W.BOOL, W.DWORD, P, W.LPCWSTR, P, P],
            ),
            "ResumeThread": (W.DWORD, [W.HANDLE]),
            "WaitForSingleObject": (W.DWORD, [W.HANDLE, W.DWORD]),
            "GetExitCodeProcess": (W.BOOL, [W.HANDLE, P]),
            "PeekNamedPipe": (W.BOOL, [W.HANDLE, P, W.DWORD, P, P, P]),
            "ReadFile": (W.BOOL, [W.HANDLE, P, W.DWORD, P, P]),
            "LocalFree": (P, [P]),
            "GetProcessAffinityMask": (W.BOOL, [W.HANDLE, P, P]),
        }
        for name, (result, args) in signatures.items():
            fn = getattr(self.k, name)
            fn.restype, fn.argtypes = result, args
        for name, result, args in (
            ("OpenProcessToken", W.BOOL, [W.HANDLE, W.DWORD, P]),
            ("GetTokenInformation", W.BOOL, [W.HANDLE, C.c_int, P, W.DWORD, P]),
            ("ConvertSidToStringSidW", W.BOOL, [P, P]),
            ("FreeSid", P, [P]),
        ):
            fn = getattr(self.a, name)
            fn.restype, fn.argtypes = result, args
        self.u.DeriveAppContainerSidFromAppContainerName.argtypes = [W.LPCWSTR, P]
        self.u.DeriveAppContainerSidFromAppContainerName.restype = C.c_long

    @staticmethod
    def require(ok):
        if not ok:
            raise C.WinError(C.get_last_error())

    def execute(self, directory, *, timeout, memory, output_limit):
        """The caller owns a fresh, authenticated runtime/workspace directory."""
        sid, sid_text, token = P(), W.LPWSTR(), W.HANDLE()
        job = None
        handles = []
        attributes = None
        attributes_initialized = False
        process = ProcessInfo()
        profile = "oe.research." + uuid.uuid4().hex
        allocated_sids = []
        try:
            hr = self.u.DeriveAppContainerSidFromAppContainerName(profile, C.byref(sid))
            if hr < 0:
                raise OSError("APPCONTAINER_SID_REFUSED", hr)
            self.require(self.a.ConvertSidToStringSidW(sid, C.byref(sid_text)))
            # Derivation creates no writable profile. All environment paths point into the read-only work area.
            profile_path = directory / "work"
            grant = subprocess.run(
                [
                    str(Path(os.environ["SystemRoot"]) / "System32/icacls.exe"),
                    str(directory),
                    "/grant",
                    "*" + sid_text.value + ":(OI)(CI)(RX)",
                    "/T",
                    "/Q",
                ],
                capture_output=True,
                timeout=30,
                check=False,
                env={"SystemRoot": os.environ["SystemRoot"]},
            )
            if grant.returncode:
                raise RuntimeError("WORKSPACE_ACL_REFUSED")
            job = self.k.CreateJobObjectW(None, None)
            self.require(job)
            limits = ExtendedLimits()
            limits.basic.flags = 0x2000 | 0x100 | 0x200 | 0x8 | 0x2 | 0x10
            limits.basic.processes = 1
            affinity, system_affinity = SIZE(), SIZE()
            self.require(
                self.k.GetProcessAffinityMask(
                    W.HANDLE(-1), C.byref(affinity), C.byref(system_affinity)
                )
            )
            if not affinity.value:
                raise RuntimeError("CPU_AFFINITY_UNAVAILABLE")
            limits.basic.affinity = affinity.value & -affinity.value
            limits.basic.process_time = int(timeout * 10_000_000)
            limits.process_memory = limits.job_memory = memory
            self.require(self.k.SetInformationJobObject(job, 9, C.byref(limits), C.sizeof(limits)))
            observed = ExtendedLimits()
            self.require(
                self.k.QueryInformationJobObject(
                    job, 9, C.byref(observed), C.sizeof(observed), None
                )
            )
            if (
                observed.basic.flags != limits.basic.flags
                or observed.basic.processes != 1
                or observed.basic.process_time != limits.basic.process_time
                or observed.basic.affinity != limits.basic.affinity
                or observed.process_memory != memory
                or observed.job_memory != memory
            ):
                raise RuntimeError("JOB_LIMITS_NOT_APPLIED")
            sa = SecurityAttributes(C.sizeof(SecurityAttributes), None, True)
            read, write, stdin, stdin_writer = W.HANDLE(), W.HANDLE(), W.HANDLE(), W.HANDLE()
            self.require(self.k.CreatePipe(C.byref(read), C.byref(write), C.byref(sa), 0))
            handles.extend([read, write])
            self.require(self.k.SetHandleInformation(read, 1, 0))
            self.require(self.k.CreatePipe(C.byref(stdin), C.byref(stdin_writer), C.byref(sa), 0))
            handles.extend([stdin, stdin_writer])
            self.require(self.k.SetHandleInformation(stdin_writer, 1, 0))
            kb = C.WinDLL("kernelbase", use_last_error=True)
            kb.DeriveCapabilitySidsFromName.argtypes = [W.LPCWSTR, P, P, P, P]
            kb.DeriveCapabilitySidsFromName.restype = W.BOOL
            groups, caps, ngroups, ncaps = P(), P(), W.DWORD(), W.DWORD()
            self.require(
                kb.DeriveCapabilitySidsFromName(
                    "registryRead", C.byref(groups), C.byref(ngroups), C.byref(caps), C.byref(ncaps)
                )
            )
            for array, count in ((groups, ngroups.value), (caps, ncaps.value)):
                allocated_sids.extend(C.cast(array, C.POINTER(P))[i] for i in range(count))
                allocated_sids.append(array)
            if ncaps.value != 1:
                raise RuntimeError("CAPABILITY_DERIVATION_REFUSED")
            read_registry = SidAndAttributes(C.cast(caps, C.POINTER(P))[0], 4)
            capabilities = SecurityCapabilities(sid, C.cast(C.byref(read_registry), P), 1, 0)
            lpac, no_children = W.DWORD(1), W.DWORD(1)
            inherited = (W.HANDLE * 2)(stdin.value, write.value)
            jobs = (W.HANDLE * 1)(job)
            values = [
                (0x20009, capabilities),
                (0x2000F, lpac),
                (0x2000E, no_children),
                (0x20002, inherited),
                (0x2000D, jobs),
            ]
            size = SIZE()
            self.k.InitializeProcThreadAttributeList(None, len(values), 0, C.byref(size))
            attributes = C.create_string_buffer(size.value)
            self.require(
                self.k.InitializeProcThreadAttributeList(attributes, len(values), 0, C.byref(size))
            )
            attributes_initialized = True
            for key, value in values:
                self.require(
                    self.k.UpdateProcThreadAttribute(
                        attributes, 0, key, C.byref(value), C.sizeof(value), None, None
                    )
                )
            startup = StartupInfoEx()
            startup.info.cb = C.sizeof(startup)
            startup.info.flags = 0x100
            startup.info.stdin, startup.info.stdout, startup.info.stderr = stdin, write, write
            startup.attributes = C.cast(attributes, P)
            exe = directory / "runtime/python.exe"
            command = C.create_unicode_buffer(
                subprocess.list2cmdline(
                    [str(exe), "-I", "-S", "-B", str(directory / "work/entrypoint.py")]
                )
            )
            # No inherited process environment; even PATH and the user's profile are omitted.
            environment = C.create_unicode_buffer(
                "\0".join(
                    f"{key}={value}"
                    for key, value in sorted(
                        {
                            "SystemRoot": os.environ["SystemRoot"],
                            "windir": os.environ["SystemRoot"],
                            "SystemDrive": Path(os.environ["SystemRoot"]).drive,
                            "USERPROFILE": str(profile_path),
                            "LOCALAPPDATA": str(profile_path),
                            "APPDATA": str(profile_path),
                            "TEMP": str(profile_path),
                            "TMP": str(profile_path),
                            "OE_ISOLATION_PROFILE": str(profile_path),
                        }.items()
                    )
                )
                + "\0\0"
            )
            flags = 0x80000 | 0x400 | 0x4 | 0x8
            self.require(
                self.k.CreateProcessW(
                    str(exe),
                    command,
                    None,
                    None,
                    True,
                    flags,
                    environment,
                    str(directory / "work"),
                    C.byref(startup),
                    C.byref(process),
                )
            )
            handles.extend([process.process, process.thread])
            self.require(self.a.OpenProcessToken(process.process, 8, C.byref(token)))
            handles.append(token)
            for info_class in (29,):
                result, size = W.DWORD(), W.DWORD()
                if not self.a.GetTokenInformation(
                    token, info_class, C.byref(result), 4, C.byref(size)
                ):
                    raise OSError(f"TOKEN_QUERY_{info_class}_FAILED", C.get_last_error())
                if result.value != 1:
                    raise RuntimeError("LPAC_TOKEN_REQUIRED")
            size = W.DWORD()
            self.a.GetTokenInformation(token, 39, None, 0, C.byref(size))
            if not C.sizeof(TokenAttributes) <= size.value <= 65536:
                raise RuntimeError("TOKEN_ATTRIBUTES_SIZE_REFUSED")
            token_data = C.create_string_buffer(size.value)
            self.require(
                self.a.GetTokenInformation(token, 39, token_data, len(token_data), C.byref(size))
            )
            attrs = TokenAttributes.from_buffer(token_data)
            if attrs.version != 1 or attrs.count > 64:
                raise RuntimeError("TOKEN_ATTRIBUTES_VERSION_REFUSED")
            lpac_observed = False
            for index in range(attrs.count):
                attribute = attrs.attributes[index]
                name = C.wstring_at(attribute.name.buffer, attribute.name.length // 2)
                if (
                    name == "WIN://NOALLAPPPKG"
                    and attribute.kind in (1, 2)
                    and attribute.count == 1
                ):
                    lpac_observed = C.cast(attribute.values, C.POINTER(C.c_uint64))[0] == 1
            if not lpac_observed:
                raise RuntimeError("LPAC_TOKEN_REQUIRED")
            self.k.CloseHandle(write)
            handles.remove(write)
            self.k.CloseHandle(stdin_writer)
            handles.remove(stdin_writer)
            if self.k.ResumeThread(process.thread) == 0xFFFFFFFF:
                raise C.WinError(C.get_last_error())
            start, raw, expired, truncated = time.monotonic(), bytearray(), False, False
            process_exited = False
            while True:
                if time.monotonic() - start >= timeout:
                    expired = True
                    break
                available = W.DWORD()
                if self.k.PeekNamedPipe(read, None, 0, None, C.byref(available), None):
                    if available.value:
                        buffer = C.create_string_buffer(
                            min(available.value, output_limit + 1 - len(raw))
                        )
                        received = W.DWORD()
                        self.require(
                            self.k.ReadFile(read, buffer, len(buffer), C.byref(received), None)
                        )
                        raw.extend(buffer.raw[: received.value])
                        if len(raw) > output_limit:
                            truncated = True
                            break
                        continue
                elif C.get_last_error() != 109:
                    raise C.WinError(C.get_last_error())
                if process_exited:
                    break
                if self.k.WaitForSingleObject(process.process, 0) == 0:
                    # The child may have written between the empty peek and this wait.
                    # Observe the pipe again after exit before declaring output complete.
                    process_exited = True
                    continue
                time.sleep(0.005)
            if expired or truncated:
                self.require(self.k.TerminateJobObject(job, 1))
            if self.k.WaitForSingleObject(process.process, 5000) != 0:
                raise RuntimeError("PROCESS_TERMINATION_UNCONFIRMED")
            code = W.DWORD()
            self.require(self.k.GetExitCodeProcess(process.process, C.byref(code)))
            return {
                "returncode": code.value,
                "stdout": raw[:output_limit].decode("utf-8", errors="replace"),
                "timeout": expired,
                "truncated": truncated,
                "lpac": True,
                "memory_bytes": memory,
                "active_process_limit": 1,
            }
        finally:
            termination_failed = False
            if job:
                self.k.TerminateJobObject(job, 1)
                self.k.CloseHandle(job)
                if process.process:
                    termination_failed = self.k.WaitForSingleObject(process.process, 5000) != 0
            for handle in reversed(handles):
                self.k.CloseHandle(handle)
            if attributes_initialized:
                self.k.DeleteProcThreadAttributeList(attributes)
            if sid_text:
                self.k.LocalFree(C.cast(sid_text, P))
            if sid:
                self.a.FreeSid(sid)
            for allocation in allocated_sids:
                self.k.LocalFree(allocation)
            if termination_failed:
                raise RuntimeError("PROCESS_TERMINATION_UNCONFIRMED")
