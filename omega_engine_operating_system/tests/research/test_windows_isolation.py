"""Kernel-backed Windows tests. Never call a model provider or read real credentials."""

import json
import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.research_windows import WindowsResearchRunner
from omega_engine_operating_system.adapters.windows_research_runtime import (
    runtime_bytes,
    runtime_digest,
)


@pytest.fixture(scope="module")
def runner():
    path = os.environ.get("OE_WINDOWS_TEST_RUNTIME")
    if os.name != "nt" or not path:
        pytest.skip("requires Windows and an explicitly prepared OE_WINDOWS_TEST_RUNTIME")
    root = Path(path)
    return WindowsResearchRunner(root, runtime_digest(runtime_bytes(root)))


def test_kernel_private_network_write_handle_and_child_controls(runner, monkeypatch):
    monkeypatch.setenv("ANTHROPIC_API_KEY", "synthetic-parent-secret")
    result = runner.preflight()
    assert result["status"] == "PASS"
    assert result["network_positive_control"] and result["host_controls_preserved"]
    assert result["execution"]["lpac"] and result["provider_calls"] == 0


def test_sleeping_process_is_terminated_on_wall_deadline(runner):
    limited = WindowsResearchRunner(runner.runtime, runner.sha256, timeout=1)
    result = limited.execute({"entrypoint.py": "import time; time.sleep(60)"}, {})
    assert result["timeout"] and result["returncode"] != 0


def test_output_flood_is_bounded_and_terminated(runner):
    result = runner.execute({"entrypoint.py": "import os\nwhile True: os.write(1,b'x'*8192)"}, {})
    assert result["truncated"] and result["returncode"] != 0
    assert len(result["stdout"]) == 65536


@pytest.mark.parametrize("overflow", [False, True])
def test_final_output_is_drained_after_empty_peek_and_process_exit(runner, monkeypatch, overflow):
    import ctypes as c
    from ctypes import wintypes as w

    from omega_engine_operating_system.adapters import windows_research_native as native

    original = native.WindowsBoundary.__init__
    state = {"stale_peek": False}

    def init(self):
        original(self)
        create = self.k.CreateProcessW
        peek = self.k.PeekNamedPipe
        wait = self.k.WaitForSingleObject

        def capture(*args):
            result = create(*args)
            if result:
                state["process"] = c.cast(args[-1], c.POINTER(native.ProcessInfo)).contents.process
            return result

        def stale_empty_peek(*args):
            if not state["stale_peek"]:
                # Force the observable ordering: empty peek, final write, then process exit.
                # Both payloads fit the anonymous pipe without requiring a concurrent reader.
                assert wait(state["process"], 5000) == 0, "candidate did not finish its final write"
                c.cast(args[4], c.POINTER(w.DWORD))[0] = 0
                state["stale_peek"] = True
                return True
            return peek(*args)

        self.k.CreateProcessW = capture
        self.k.PeekNamedPipe = stale_empty_peek

    monkeypatch.setattr(native.WindowsBoundary, "__init__", init)
    payload = b"x" * 2048 if overflow else b'{"answer": 42}\n'
    limited = WindowsResearchRunner(runner.runtime, runner.sha256, output_limit=1024)
    result = limited.execute({"entrypoint.py": f"import os\nos.write(1, {payload!r})"}, {})
    assert state["stale_peek"] and not result["timeout"]
    if overflow:
        assert result["truncated"] and result["stdout"] == "x" * 1024
    else:
        assert result["returncode"] == 0 and not result["truncated"]
        assert json.loads(result["stdout"]) == {"answer": 42}


def test_memory_commit_above_job_limit_is_refused(runner):
    result = runner.execute(
        {
            "entrypoint.py": "try:\n x=bytearray(300*1024*1024)\n print('ESCAPED')\nexcept MemoryError:\n print('MEMORY_REFUSED')"
        },
        {},
    )
    assert result["returncode"] == 0 and result["stdout"].strip() == "MEMORY_REFUSED"


def test_cpu_and_ctypes_execution_cannot_bypass_job(runner):
    limited = WindowsResearchRunner(runner.runtime, runner.sha256, timeout=1)
    result = limited.execute(
        {"entrypoint.py": "import ctypes\nwhile True: ctypes.windll.kernel32.GetTickCount()"}, {}
    )
    assert result["returncode"] != 0


@pytest.mark.parametrize(
    "name",
    ["../checker.py", "C:/private.py", "input.json", "CON.py", "a:b.py", "private/checker.py"],
)
def test_workspace_escape_refused_before_launch(runner, name):
    with pytest.raises(ValueError, match="WORKSPACE_PATH"):
        runner.execute({"entrypoint.py": "pass", name: "pass"}, {})


@pytest.mark.parametrize(
    "options", [{"timeout": True}, {"timeout": 21}, {"memory": 1}, {"output_limit": 65537}]
)
def test_resource_limits_cannot_be_disabled(options):
    with pytest.raises(ValueError, match="BOUND"):
        WindowsResearchRunner("unused", "a" * 64, **options)


def test_runtime_substitution_refused_before_native_launch(runner):
    with pytest.raises(ValueError, match="WINDOWS_RUNTIME_CHANGED"):
        WindowsResearchRunner(runner.runtime, "0" * 64).execute({"entrypoint.py": "pass"}, {})


def test_same_byte_runtime_junction_refused(runner, tmp_path):
    alias = tmp_path / "runtime_alias"
    subprocess.run(
        ["cmd", "/c", "mklink", "/J", str(alias), str(runner.runtime)],
        check=True,
        capture_output=True,
    )
    try:
        with pytest.raises(ValueError, match="REPARSE"):
            WindowsResearchRunner(alias, runner.sha256).execute({"entrypoint.py": "pass"}, {})
    finally:
        os.rmdir(alias)


def test_runtime_hardlink_refused_before_launch(runner, tmp_path):
    runtime = tmp_path / "runtime"
    runtime.mkdir()
    target = tmp_path / "library"
    target.write_bytes(b"synthetic-runtime-file")
    os.link(target, runtime / "python312.dll")
    with pytest.raises(ValueError, match="NONREGULAR"):
        WindowsResearchRunner(runtime, runner.sha256).execute({"entrypoint.py": "pass"}, {})


def test_workspace_data_and_stdlib_sqlite_are_usable(runner):
    code = "import json,sqlite3\nx=json.load(open('input.json'))\nc=sqlite3.connect(':memory:')\nprint(json.dumps({'result':c.execute('select ? + ?',x['values']).fetchone()[0]}))"
    result = runner.execute({"entrypoint.py": code}, {"values": [17, 25]})
    assert result["returncode"] == 0 and json.loads(result["stdout"]) == {"result": 42}


def test_native_setup_failure_never_resumes_candidate(runner, monkeypatch, tmp_path):
    import omega_engine_operating_system.adapters.research_windows as module

    def unavailable(*args, **kwargs):
        raise RuntimeError("WINDOWS_ISOLATION_UNAVAILABLE")

    monkeypatch.setattr(module, "WindowsBoundary", unavailable)
    canary = tmp_path / "must_not_exist"
    with pytest.raises(RuntimeError, match="UNAVAILABLE"):
        runner.execute({"entrypoint.py": f"open({str(canary)!r},'w').write('escaped')"}, {})
    assert not canary.exists()


def test_parent_crash_closes_job_and_terminates_candidate(runner, tmp_path):
    import ctypes as c
    from ctypes import wintypes as w

    pid_file = tmp_path / "started.json"
    host = r"""
import ctypes as c,json,pathlib,sys
from omega_engine_operating_system.adapters import windows_research_native as n
from omega_engine_operating_system.adapters.research_windows import WindowsResearchRunner
original=n.WindowsBoundary.__init__
def init(self):
    original(self)
    create=self.k.CreateProcessW
    resume=self.k.ResumeThread
    state={}
    def capture(*args):
        result=create(*args)
        if result: state['pid']=c.cast(args[-1],c.POINTER(n.ProcessInfo)).contents.pid
        return result
    def started(*args):
        result=resume(*args)
        pathlib.Path(sys.argv[3]).write_text(json.dumps(state))
        return result
    self.k.CreateProcessW=capture
    self.k.ResumeThread=started
n.WindowsBoundary.__init__=init
WindowsResearchRunner(sys.argv[1],sys.argv[2]).execute({'entrypoint.py':'import time; time.sleep(60)'},{})
"""
    process = subprocess.Popen(
        [sys.executable, "-c", host, str(runner.runtime), runner.sha256, str(pid_file)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env={**os.environ, "TEMP": str(tmp_path), "TMP": str(tmp_path)},
    )
    child_handle = None
    kernel = c.WinDLL("kernel32", use_last_error=True)
    kernel.OpenProcess.argtypes, kernel.OpenProcess.restype = [w.DWORD, w.BOOL, w.DWORD], w.HANDLE
    kernel.WaitForSingleObject.argtypes = [w.HANDLE, w.DWORD]
    kernel.CloseHandle.argtypes = [w.HANDLE]
    try:
        deadline = time.monotonic() + 15
        while not pid_file.exists() and process.poll() is None and time.monotonic() < deadline:
            time.sleep(0.05)
        assert pid_file.exists(), "sandbox supervisor failed before startup"
        child_handle = kernel.OpenProcess(0x100000, False, json.loads(pid_file.read_text())["pid"])
        assert child_handle
        process.kill()
        process.wait(timeout=5)
        assert kernel.WaitForSingleObject(child_handle, 5000) == 0
    finally:
        if process.poll() is None:
            process.kill()
        process.communicate(timeout=5)
        if child_handle:
            kernel.CloseHandle(child_handle)


def test_missing_appcontainer_token_refuses_before_resume(runner, monkeypatch):
    import ctypes as c
    from ctypes import wintypes as w

    from omega_engine_operating_system.adapters import windows_research_native as native

    original = native.WindowsBoundary.__init__

    def init(self):
        original(self)
        query = self.a.GetTokenInformation

        def forged_token(token, kind, buffer, length, returned):
            if kind == 29:
                c.cast(buffer, c.POINTER(w.DWORD))[0] = 0
                return True
            return query(token, kind, buffer, length, returned)

        def no_resume(handle):
            pytest.fail("candidate resumed after token verification failed")

        self.a.GetTokenInformation = forged_token
        self.k.ResumeThread = no_resume

    monkeypatch.setattr(native.WindowsBoundary, "__init__", init)
    with pytest.raises(RuntimeError, match="LPAC_TOKEN_REQUIRED"):
        runner.execute({"entrypoint.py": "print('must not execute')"}, {})
