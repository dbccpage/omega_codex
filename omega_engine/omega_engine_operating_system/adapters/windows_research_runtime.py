"""Create and authenticate a small Python 3.12 standard-library-only runtime."""

import argparse
import hashlib
import json
import re
import stat
import sys
import zipfile
from pathlib import Path

MAX_RUNTIME_BYTES = 100_000_000


def regular(path):
    path = Path(path).absolute()
    for part in (path, *path.parents):
        info = part.lstat()
        if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
            raise ValueError("RUNTIME_REPARSE_POINT_REFUSED")
    if not path.is_file() or path.stat().st_nlink != 1:
        raise ValueError("RUNTIME_NONREGULAR_FILE")
    return path


def runtime_bytes(root):
    root = Path(root).absolute()
    files = {}
    total = 0
    for path in sorted(root.iterdir()):
        regular(path)
        if not re.fullmatch(r"[a-zA-Z0-9_-]+\.(exe|dll|pyd|zip|_pth)", path.name):
            raise ValueError("RUNTIME_FILE_REFUSED")
        remaining = MAX_RUNTIME_BYTES - total
        if len(files) >= 100 or path.stat().st_size > remaining:
            raise ValueError("RUNTIME_SIZE_BOUND")
        # Bound the read as well as the stat check: the file may grow between them.
        with path.open("rb") as stream:
            raw = stream.read(remaining + 1)
        if len(raw) > remaining:
            raise ValueError("RUNTIME_SIZE_BOUND")
        files[path.name] = raw
        total += len(raw)
    if not {"python.exe", "python312.dll", "python312.zip", "python312._pth"} <= files.keys():
        raise ValueError("PYTHON312_RUNTIME_REQUIRED")
    if files["python312._pth"] != b"python312.zip\n.\n":
        raise ValueError("RUNTIME_SEARCH_PATH_REFUSED")
    return files


def runtime_digest(files):
    manifest = {name: hashlib.sha256(data).hexdigest() for name, data in sorted(files.items())}
    return hashlib.sha256(
        json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def build_runtime(source, output):
    """Copy explicit interpreter binaries and stdlib modules, never site packages or user files."""
    source, output = Path(source), Path(output)
    if (source / "AppxManifest.xml").exists():
        raise ValueError("STANDALONE_PYTHON_RUNTIME_REQUIRED")
    output.mkdir(parents=True, exist_ok=False)
    names = ["python.exe", "python3.dll", "python312.dll", "vcruntime140.dll", "vcruntime140_1.dll"]
    for name in names:
        (output / name).write_bytes(regular(source / name).read_bytes())
    for path in sorted((source / "DLLs").iterdir()):
        if path.suffix in (".pyd", ".dll") and not path.name.startswith(
            ("_test", "_tkinter", "tcl", "tk")
        ):
            (output / path.name).write_bytes(regular(path).read_bytes())
    with zipfile.ZipFile(output / "python312.zip", "w", compression=zipfile.ZIP_STORED) as archive:
        for path in sorted((source / "Lib").rglob("*.py")):
            relative = path.relative_to(source / "Lib")
            if any(
                p
                in {
                    "site-packages",
                    "test",
                    "tests",
                    "idlelib",
                    "tkinter",
                    "ensurepip",
                    "venv",
                    "__pycache__",
                }
                for p in relative.parts
            ):
                continue
            entry = zipfile.ZipInfo(relative.as_posix(), (2026, 1, 1, 0, 0, 0))
            archive.writestr(entry, regular(path).read_bytes())
    (output / "python312._pth").write_bytes(b"python312.zip\n.\n")
    return runtime_digest(runtime_bytes(output))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(sys.base_prefix))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps({"runtime_sha256": build_runtime(args.source, args.output)}))


if __name__ == "__main__":
    main()
