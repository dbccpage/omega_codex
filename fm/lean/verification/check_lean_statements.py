"""Elaborate the adequacy and period owners, Bridge, and the LggrI pair.

Temp oleans stay in a temporary directory. A non-zero lean status exits
non-zero. A sorry warning or sorryAx in the combined output exits non-zero
even when lean's status is 0. #print axioms names the two moved theorems.
The lean binary is the toolchain named in fm/lean/lean-toolchain.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO / "fm" / "lean" / "Aleph" / "Education"))
import build_aleph_dag as dag

PIN_FILE = REPO / "fm" / "lean" / "lean-toolchain"
_HOLE = re.compile(r"uses\s+[`']?sorry[`']?|sorryAx")
TARGETS = (
    REPO / "fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean",
    REPO / "fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean",
    REPO / "fm/lean/AlephIR/Pilot/Bridge.lean",
    REPO / "fm/lean/Aleph/1.1.0.0.99.LggrIDefectMoments.lean",
    REPO / "fm/lean/Aleph/1.1.0.0.107.LggrINgdExposure.lean",
)
PRINT_AXIOMS = """\
import Aleph.«0.2.3.1.1.TransformationDescent»
import Aleph.«0.4.0.0.0.CyclePeriod»

#print axioms Aleph.Discovery.TransformationDescent.adequate_iff_fiberConstant
#print axioms Aleph.CyclePeriod.twisted_period_is_one
"""


def imports_of(path: Path) -> list[str]:
    imports, _ = dag.header_imports(path.read_text(encoding="utf-8"))
    return [entry["name"] for entry in imports]


def module_name(root: Path, path: Path) -> str:
    parts = path.resolve().relative_to(root.resolve()).with_suffix("").parts
    rendered = []
    for part in parts:
        if part.isidentifier() and not part[:1].isdigit():
            rendered.append(part)
        else:
            rendered.append(f"«{part}»")
    return ".".join(rendered)


def search_roots() -> list[Path]:
    return [(REPO / rel).resolve() for rel in dag.search_roots()]


def locate(name: str, roots: list[Path]) -> tuple[Path, Path] | None:
    parts = dag.module_parts(name)
    suffix = Path(*parts[:-1], parts[-1] + ".lean")
    hits: list[tuple[Path, Path]] = []
    for root in roots:
        candidate = root / suffix
        if candidate.is_file() and module_name(root, candidate) == name:
            hits.append((root, candidate.resolve()))
    if not hits:
        if parts[0] in dag.TOOLCHAIN_ROOTS:
            return None
        raise SystemExit(f"unresolved import {name}")
    files = {path for _, path in hits}
    if len(files) != 1 or len(hits) != 1:
        raise SystemExit(f"ambiguous import {name}: {hits}")
    return hits[0]


def root_for(path: Path, roots: list[Path]) -> Path:
    path = path.resolve()
    candidates = []
    for root in roots:
        try:
            path.relative_to(root)
        except ValueError:
            continue
        candidates.append(root)
    if not candidates:
        return path.parent
    fm_lean = (REPO / "fm" / "lean").resolve()
    if fm_lean in candidates:
        for pkg in (fm_lean / "Aleph", fm_lean / "AlephIR"):
            try:
                path.relative_to(pkg)
                return fm_lean
            except ValueError:
                continue
    return max(candidates, key=lambda item: len(item.as_posix()))


def compile_order(targets: list[Path], roots: list[Path]) -> list[tuple[Path, Path]]:
    visiting: set[tuple[Path, Path]] = set()
    seen: set[tuple[Path, Path]] = set()
    order: list[tuple[Path, Path]] = []

    def walk(path: Path, root: Path) -> None:
        path = path.resolve()
        root = root.resolve()
        key = (path, root)
        if key in seen:
            return
        if key in visiting:
            raise SystemExit(f"import cycle at {path}")
        visiting.add(key)
        for name in imports_of(path):
            located = locate(name, roots)
            if located is None:
                continue
            walk(located[1], located[0])
        visiting.remove(key)
        seen.add(key)
        order.append(key)

    for target in targets:
        walk(target, root_for(target, roots))
    return order


def read_pin() -> str:
    text = PIN_FILE.read_text(encoding="utf-8")
    for line in text.splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            return line
    raise SystemExit(f"empty toolchain pin: {PIN_FILE}")


def pin_version(pin: str) -> str:
    if ":" not in pin:
        raise SystemExit(f"toolchain pin has no version: {pin}")
    version = pin.split(":", 1)[1]
    if version.startswith("v"):
        version = version[1:]
    if not version:
        raise SystemExit(f"toolchain pin has no version: {pin}")
    return version


def version_matches(pin: str, reported: str) -> bool:
    version = pin_version(pin)
    return re.search(rf"version {re.escape(version)}(?![\d.])", reported) is not None


def elan_homes() -> list[Path]:
    homes: list[Path] = []
    env_home = os.environ.get("ELAN_HOME")
    if env_home:
        homes.append(Path(env_home))
    homes.append(Path.home() / ".elan")
    elan = shutil.which("elan")
    if elan:
        homes.append(Path(elan).resolve().parent.parent)
    unique: list[Path] = []
    seen: set[Path] = set()
    for home in homes:
        key = home.resolve() if home.exists() else home
        if key in seen:
            continue
        seen.add(key)
        unique.append(home)
    return unique


def toolchain_lean(pin: str) -> Path | None:
    name = pin.replace("/", "--").replace(":", "---")
    for home in elan_homes():
        bindir = home / "toolchains" / name / "bin"
        for exe in ("lean.exe", "lean"):
            candidate = bindir / exe
            if candidate.is_file():
                return candidate
    return None


def version_text(lean: Path) -> str:
    proc = subprocess.run(
        [str(lean), "--version"],
        cwd=REPO,
        text=True,
        capture_output=True,
    )
    reported = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        raise SystemExit(f"lean --version failed for {lean}: {reported}")
    return reported


def command_lean(argv: list[str]) -> Path | None:
    proc = subprocess.run(
        argv,
        cwd=REPO / "fm" / "lean",
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        return None
    line = proc.stdout.strip().splitlines()
    if not line:
        return None
    candidate = Path(line[-1].strip())
    if candidate.is_file():
        return candidate
    return None


def fallback_lean() -> list[Path]:
    found: list[Path] = []
    on_path = shutil.which("lean")
    if on_path:
        found.append(Path(on_path))
    if shutil.which("lake"):
        located = command_lean(["lake", "env", "which", "lean"])
        if located is not None:
            found.append(located)
    return found


def resolve_lean(pin: str) -> Path:
    named = toolchain_lean(pin)
    if named is not None:
        reported = version_text(named)
        if not version_matches(pin, reported):
            raise SystemExit(
                f"toolchain binary {named} reported {reported.strip()!r}, pin is {pin}"
            )
        return named
    for candidate in fallback_lean():
        reported = version_text(candidate)
        if version_matches(pin, reported):
            return candidate
    raise SystemExit(f"no lean binary matches pin {pin}")


def refuse_holes(returncode: int, output: str) -> None:
    if returncode != 0 or _HOLE.search(output):
        raise SystemExit(returncode or 1)


def self_test() -> None:
    with tempfile.TemporaryDirectory(prefix="lean-import-test-") as tmp:
        source = Path(tmp) / "Imports.lean"
        source.write_text(
            "/- import Ignored -/\nmodule\nprelude\n"
            "public import all Aleph.«0.0.Example» Std\n"
            "private meta import Lean\n-- import Ignored\n"
            "def x := 1\n",
            encoding="utf-8",
        )
        if imports_of(source) != ["Aleph.«0.0.Example»", "Std", "Lean"]:
            raise SystemExit("Lean header import discovery lost an import")
    try:
        refuse_holes(0, "warning: declaration uses `sorry`\n")
    except SystemExit as exc:
        if exc.code in (0, None):
            raise SystemExit("sorry warning was accepted") from exc
    else:
        raise SystemExit("sorry warning was accepted")
    try:
        refuse_holes(0, "'t' depends on axioms: [sorryAx]\n")
    except SystemExit as exc:
        if exc.code in (0, None):
            raise SystemExit("sorryAx was accepted") from exc
    else:
        raise SystemExit("sorryAx was accepted")
    try:
        refuse_holes(2, "")
    except SystemExit as exc:
        if exc.code in (0, None):
            raise SystemExit("nonzero lean status was accepted") from exc
    else:
        raise SystemExit("nonzero lean status was accepted")
    refuse_holes(
        0,
        "'Aleph.CyclePeriod.twisted_period_is_one' depends on axioms: [propext, Quot.sound]\n",
    )
    pin = "leanprover/lean4:v4.33.0"
    if not version_matches(pin, "Lean (version 4.33.0, x86_64-w64-windows-gnu)"):
        raise SystemExit("pinned version was not recognized")
    if version_matches(pin, "Lean (version 4.34.0, x86_64-w64-windows-gnu)"):
        raise SystemExit("a different version matched the pin")
    if version_matches(pin, "Lean (version 4.33.0.1, x86_64-w64-windows-gnu)"):
        raise SystemExit("a longer version matched the pin")
    live = read_pin()
    binary = resolve_lean(live)
    if not binary.is_file():
        raise SystemExit(f"resolved lean is not a file: {binary}")
    if not version_matches(live, version_text(binary)):
        raise SystemExit(f"resolved lean does not match {live}")
    expected_root = (REPO / "fm" / "lean").resolve()
    actual_root = root_for(
        REPO / "fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean",
        search_roots(),
    )
    if actual_root != expected_root:
        raise SystemExit(
            f"root_for nested Aleph target returned {actual_root}, expected {expected_root}"
        )


def main() -> None:
    if "--self-test" in sys.argv:
        self_test()
        print("LEAN_STATEMENTS_SELF_TEST_PASS")
        return
    pin = read_pin()
    lean = resolve_lean(pin)
    roots = search_roots()
    for target in TARGETS:
        if not target.is_file():
            raise SystemExit(f"missing target {target}")
    order = compile_order(list(TARGETS), roots)
    toolchain_lib = lean.parent.parent / "lib" / "lean"
    if not toolchain_lib.is_dir():
        raise SystemExit(f"toolchain library missing: {toolchain_lib}")
    with tempfile.TemporaryDirectory(prefix="lean-aleph-") as tmp:
        tmp_path = Path(tmp)
        slots: dict[Path, Path] = {}
        env = os.environ.copy()

        def lean_path() -> str:
            entries = [str(path) for path in slots.values()]
            entries.append(str(toolchain_lib))
            return os.pathsep.join(entries)

        def run(path: Path, root: Path) -> None:
            slot = slots.setdefault(root.resolve(), tmp_path / f"r{len(slots)}")
            slot.mkdir(parents=True, exist_ok=True)
            rel = path.resolve().relative_to(root.resolve())
            olean = slot / rel.with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            env["LEAN_PATH"] = lean_path()
            proc = subprocess.run(
                [str(lean), "-o", str(olean), f"--root={root}", str(path)],
                cwd=REPO,
                env=env,
                text=True,
                capture_output=True,
            )
            sys.stdout.write(proc.stdout)
            sys.stderr.write(proc.stderr)
            refuse_holes(proc.returncode, proc.stdout + proc.stderr)
            try:
                label = path.resolve().relative_to(REPO).as_posix()
            except ValueError:
                label = path.name
            print(f"LEAN_OK {label}")

        for path, root in order:
            run(path, root)
        print_dir = tmp_path / "print"
        print_dir.mkdir()
        print_file = print_dir / "PrintMoved.lean"
        print_file.write_text(PRINT_AXIOMS, encoding="utf-8", newline="\n")
        run(print_file, print_dir)
    print("LEAN_STATEMENTS_PASS")


if __name__ == "__main__":
    main()
