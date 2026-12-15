"""Elaborate the adequacy and period owners, Bridge, and the LggrI pair.

Temp oleans stay in a temporary directory. A non-zero lean status exits
non-zero. #print axioms names the two moved theorems.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO / "fm" / "lean" / "Aleph" / "Education"))
import build_aleph_dag as dag

LEAN = Path(
    r"C:\Users\a343o\source\repos\.elan\toolchains\leanprover--lean4---v4.33.0\bin\lean.exe"
)
TARGETS = (
    REPO / "fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean",
    REPO / "fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean",
    REPO / "fm/aleph_ir/pilot/evidence/Bridge.lean",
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
    text = dag.blank_noncode(path.read_text(encoding="utf-8"))
    return re.findall(r"(?m)^import\s+(\S+)", text)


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
    return max(candidates, key=lambda item: len(item.as_posix()))


def compile_order(targets: list[Path], roots: list[Path]) -> list[tuple[Path, Path]]:
    visiting: set[Path] = set()
    seen: set[Path] = set()
    order: list[tuple[Path, Path]] = []

    def walk(path: Path, root: Path) -> None:
        path = path.resolve()
        if path in seen:
            return
        if path in visiting:
            raise SystemExit(f"import cycle at {path}")
        visiting.add(path)
        for name in imports_of(path):
            located = locate(name, roots)
            if located is None:
                continue
            walk(located[1], located[0])
        visiting.remove(path)
        seen.add(path)
        order.append((path, root))

    for target in targets:
        walk(target, root_for(target, roots))
    return order


def main() -> None:
    pin = (REPO / "fm/lean/lean-toolchain").read_text(encoding="utf-8").strip()
    if pin != "leanprover/lean4:v4.33.0":
        raise SystemExit(f"unexpected toolchain pin {pin}")
    if not LEAN.is_file():
        raise SystemExit(f"lean binary missing: {LEAN}")
    roots = search_roots()
    for target in TARGETS:
        if not target.is_file():
            raise SystemExit(f"missing target {target}")
    order = compile_order(list(TARGETS), roots)
    toolchain_lib = LEAN.parent.parent / "lib" / "lean"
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
                [str(LEAN), "-o", str(olean), f"--root={root}", str(path)],
                cwd=REPO,
                env=env,
                text=True,
                capture_output=True,
            )
            sys.stdout.write(proc.stdout)
            sys.stderr.write(proc.stderr)
            if proc.returncode != 0:
                raise SystemExit(proc.returncode)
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
