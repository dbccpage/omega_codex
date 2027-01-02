"""C2-S2 pilot fail-closed refuse: pilot (crate, module) must have rust_binding.

Does not auto-write contracts. Default monorepo scan OFF — pilot set only.
AuthorityEffect: None.
"""

from __future__ import annotations



import argparse
import json
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Iterable

def _find_repo_root() -> Path:
    cur = Path(__file__).resolve().parent
    for _ in range(10):
        if (cur / "omega_engine" / "research" / "product_planning_office").exists():
            return cur
        if cur.name == "omega_engine":
            return cur.parent
        if cur.parent == cur:
            break
        cur = cur.parent
    return Path(__file__).resolve().parents[5]

def _find_anomalon_root() -> Path:
    cur = Path(__file__).resolve().parent
    while cur.parent != cur:
        if cur.name == "anomalon":
            return cur
        if (cur / "omega_engine" / "crates").exists() and cur.name != "omega_engine":
            return cur
        cur = cur.parent
    return Path(__file__).resolve().parents[6]

_REPO = _find_anomalon_root()
def _resolve_dir(dirname: str, default_path: Path) -> Path:
    if default_path.exists():
        return default_path
    cur = Path(__file__).resolve().parent
    for _ in range(10):
        candidate = cur / dirname
        if candidate.is_dir():
            return candidate
        if cur.parent == cur:
            break
        cur = cur.parent
    fallback = _find_anomalon_root() / "omega_engine" / "crates" / "omega_engine_governance.contracts" / "src" / dirname
    if fallback.exists():
        return fallback
    return default_path

_DEFAULT_CORPUS = _resolve_dir(
    "contracts_system",
    _REPO
    / "omega_engine"
    / "crates"
    / "omega_engine_governance.contracts"
    / "src"
    / "contracts_system",
)
_DEFAULT_PILOT = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-002-s2"
    / "evidence"
    / "c2s2_pilot_set.json"
)

_BINDING_RE = re.compile(
    r"rust_binding\s*:\s*\n(?:[ \t]+[^\n]*\n)*?"
    r"[ \t]+crate\s*:\s*([^\n#]+)\n"
    r"(?:[ \t]+[^\n]*\n)*?"
    r"[ \t]+module\s*:\s*([^\n#]+)",
    re.MULTILINE,
)


@dataclass(frozen=True)
class PilotEntry:
    crate: str
    module: str

    @property
    def key(self) -> tuple[str, str]:
        return (self.crate.strip(), self.module.strip())


@dataclass
class RefuseReport:
    authority_effect: str = "None"
    pilot_count: int = 0
    covered: list[str] = field(default_factory=list)
    missing: list[str] = field(default_factory=list)
    corpus_bindings: int = 0
    nonclaims: list[str] = field(
        default_factory=lambda: [
            "Pilot refuse only — not monorepo 100%",
            "Does not auto-generate contracts",
            "AuthorityEffect None",
        ]
    )

    @property
    def ok(self) -> bool:
        return len(self.missing) == 0

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    def to_text(self) -> str:
        lines = [
            "C2S2 pilot uncontracted refuse report",
            f"authority_effect: {self.authority_effect}",
            f"pilot_count: {self.pilot_count}",
            f"corpus_bindings: {self.corpus_bindings}",
            f"covered: {len(self.covered)}",
            f"missing: {len(self.missing)}",
            f"ok: {self.ok}",
            "",
        ]
        if self.missing:
            lines.append("MISSING:")
            for m in self.missing:
                lines.append(f"  - {m}")
        else:
            lines.append("MISSING: (none)")
        lines.append("")
        lines.append("nonclaims:")
        for n in self.nonclaims:
            lines.append(f"  - {n}")
        lines.append("")
        return "\n".join(lines)


def load_pilot_set(path: Path) -> list[PilotEntry]:
    data = json.loads(path.read_text(encoding="utf-8"))
    entries = data.get("pilot_required_bindings") or data.get("entries") or []
    out: list[PilotEntry] = []
    for e in entries:
        out.append(PilotEntry(crate=str(e["crate"]), module=str(e["module"])))
    return out


def collect_rust_bindings(corpus_root: Path) -> set[tuple[str, str]]:
    found: set[tuple[str, str]] = set()
    if not corpus_root.is_dir():
        return found
    for path in corpus_root.rglob("*.contract.yaml"):
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        if "rust_binding" not in text:
            continue
        # Prefer structured multi-line parse
        for m in _BINDING_RE.finditer(text):
            crate = m.group(1).strip().strip("\"'")
            module = m.group(2).strip().strip("\"'")
            if crate and module:
                found.add((crate, module))
        # Fallback: same-file simple scan
        crate_m = re.search(r"(?m)^\s*crate\s*:\s*(\S+)", text)
        module_m = re.search(r"(?m)^\s*module\s*:\s*(\S+)", text)
        if "rust_binding" in text and crate_m and module_m:
            found.add(
                (
                    crate_m.group(1).strip().strip("\"'"),
                    module_m.group(1).strip().strip("\"'"),
                )
            )
    return found


def evaluate_pilot(
    pilot: Iterable[PilotEntry],
    bindings: set[tuple[str, str]],
) -> RefuseReport:
    pilot_list = list(pilot)
    covered: list[str] = []
    missing: list[str] = []
    for e in pilot_list:
        label = f"{e.crate}::{e.module}"
        if e.key in bindings:
            covered.append(label)
        else:
            missing.append(label)
    return RefuseReport(
        pilot_count=len(pilot_list),
        covered=covered,
        missing=missing,
        corpus_bindings=len(bindings),
    )


def run_refuse(
    pilot_path: Path | None = None,
    corpus_root: Path | None = None,
) -> RefuseReport:
    pilot_path = pilot_path or _DEFAULT_PILOT
    corpus_root = corpus_root or _DEFAULT_CORPUS
    pilot = load_pilot_set(pilot_path)
    bindings = collect_rust_bindings(corpus_root)
    return evaluate_pilot(pilot, bindings)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="C2-S2 pilot uncontracted refuse")
    p.add_argument("--pilot", type=Path, default=_DEFAULT_PILOT)
    p.add_argument("--corpus", type=Path, default=_DEFAULT_CORPUS)
    p.add_argument("--report", type=Path, default=None)
    args = p.parse_args(argv)
    report = run_refuse(pilot_path=args.pilot, corpus_root=args.corpus)
    text = report.to_text()
    print(text)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(text, encoding="utf-8")
    return 0 if report.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

