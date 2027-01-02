"""Rootless, networkless execution of a single public candidate workspace."""

import json
import os
import platform
import re
import subprocess
import tempfile
import threading
import uuid
from pathlib import Path


class RootlessContainerRunner:
    def __init__(self, image, *, timeout=20, executable="podman"):
        if re.fullmatch(r"sha256:[0-9a-f]{64}", image) is None:
            raise ValueError("PINNED_LOCAL_IMAGE_REQUIRED")
        self.image, self.timeout, self.executable = image, timeout, executable
        self.env = {
            k: os.environ[k] for k in ("PATH", "HOME", "XDG_RUNTIME_DIR", "LANG") if k in os.environ
        }

    def preflight(self):
        if platform.system() != "Linux" or os.geteuid() == 0:
            raise RuntimeError("ROOTLESS_LINUX_REQUIRED")
        info = subprocess.run(
            [self.executable, "info", "--format", "json"],
            check=True,
            capture_output=True,
            env=self.env,
            timeout=15,
        )
        value = json.loads(info.stdout)
        if value.get("host", {}).get("security", {}).get("rootless") is not True:
            raise RuntimeError("ROOTLESS_RUNTIME_REQUIRED")
        if value.get("host", {}).get("cgroupVersion") != "v2":
            raise RuntimeError("CGROUP_V2_REQUIRED")
        probe = self.execute(
            {
                "entrypoint.py": "import os,socket,json\nr={'uid':os.getuid(),'secret':os.getenv('ANTHROPIC_API_KEY'),'repo':os.path.exists('/repo'),'private':os.path.exists('/private')}\nfor k in ('memory.max','pids.max','cpu.max'):r[k]=open('/sys/fs/cgroup/'+k).read().strip()\ntry:\n socket.create_connection(('1.1.1.1',443),1);r['network']=True\nexcept OSError:r['network']=False\ntry:\n open('/work/escape','w').write('x');r['write']=True\nexcept OSError:r['write']=False\nprint(json.dumps(r))\n"
            },
            {},
        )
        observed = json.loads(probe["stdout"])
        if probe["returncode"] != 0 or observed != {
            "uid": 65534,
            "secret": None,
            "repo": False,
            "private": False,
            "network": False,
            "write": False,
            "memory.max": "268435456",
            "pids.max": "32",
            "cpu.max": "100000 100000",
        }:
            raise RuntimeError("ISOLATION_PROBE_FAILED")
        return {
            "runtime": "podman-rootless",
            "image": self.image,
            "cgroup": "v2",
            "probe": observed,
        }

    def argv(self, directory, name):
        return [
            self.executable,
            "run",
            "--rm",
            "--name",
            name,
            "--pull=never",
            "--network=none",
            "--read-only",
            "--cap-drop=ALL",
            "--security-opt=no-new-privileges",
            "--user=65534:65534",
            "--pids-limit=32",
            "--memory=256m",
            "--memory-swap=256m",
            "--cpus=1",
            f"--timeout={self.timeout}",
            "--stop-timeout=1",
            "--ulimit=nofile=64:64",
            "--ulimit=fsize=1048576:1048576",
            "--log-driver=none",
            "--tmpfs=/tmp:rw,noexec,nosuid,size=16m",
            "--workdir=/work",
            "--mount",
            f"type=bind,src={directory},dst=/work,ro=true",
            self.image,
            "python3",
            "-I",
            "/work/entrypoint.py",
        ]

    def execute(self, files, payload):
        if (
            "input.json" in files
            or "entrypoint.py" not in files
            or any(re.fullmatch(r"[a-z_]+\.(py|json|txt)", name) is None for name in files)
        ):
            raise ValueError("WORKSPACE_PATH_REFUSED")
        if any(type(raw) is not str or len(raw.encode()) > 65536 for raw in files.values()):
            raise ValueError("WORKSPACE_CONTENT_BOUND")
        name = "oe-harness-" + uuid.uuid4().hex
        with tempfile.TemporaryDirectory(prefix="oe-candidate-") as temp:
            directory = Path(temp)
            directory.chmod(0o755)
            for filename, content in files.items():
                path = directory / filename
                path.write_text(content, encoding="utf-8")
                path.chmod(0o444)
            (directory / "input.json").write_text(json.dumps(payload), encoding="utf-8")
            (directory / "input.json").chmod(0o444)
            proc = subprocess.Popen(
                self.argv(directory, name),
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,
                env=self.env,
            )
            expired = threading.Event()

            def stop():
                expired.set()
                try:
                    subprocess.run(
                        [self.executable, "kill", name],
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        env=self.env,
                        timeout=10,
                        check=False,
                    )
                finally:
                    proc.kill()

            timer = threading.Timer(self.timeout, stop)
            timer.start()
            try:
                raw = proc.stdout.read(65537)
                if len(raw) > 65536:
                    stop()
                proc.wait(timeout=15)
            finally:
                timer.cancel()
                if proc.poll() is None:
                    proc.kill()
                subprocess.run(
                    [self.executable, "rm", "--force", name],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    timeout=15,
                    env=self.env,
                    check=False,
                )
            return {
                "returncode": proc.returncode,
                "stdout": raw[:65536].decode("utf-8", errors="replace"),
                "timeout": expired.is_set(),
                "truncated": len(raw) > 65536,
                "image": self.image,
            }
