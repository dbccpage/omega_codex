"""Retain post-integration command output without changing historical receipts."""
import argparse
import hashlib
import json
from pathlib import Path
p = argparse.ArgumentParser()
p.add_argument("--native", type=Path, required=True)
p.add_argument("--python", type=Path, required=True)
p.add_argument("--driver", type=Path, required=True)
p.add_argument("--output", type=Path, required=True)
a = p.parse_args()
source = "70fefe118ee1bd10585cac9cb3086cd029acf23d"
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_bytes())
native, python = read(a.native / "receipt.json"), read(a.python / "receipt.json")
assert native["source_commit"] == python["source_commit"] == source
assert native["source_tree"] == python["source_tree"]
assert native["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES" and python["status"] == "PASS"
assert not a.output.exists(), "preserve existing receipts"
a.output.mkdir(parents=True)
for directory, prefix in ((a.native, "native"), (a.python, "python")):
    for path in directory.rglob("*"):
        if not path.is_file() or path.name == "native.stdin.json": continue
        assert path.suffix in {".json", ".log", ".xml"}
        destination = a.output / prefix / path.relative_to(directory)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(path.read_bytes())
(a.output / "checkpoint_driver.py").write_bytes(a.driver.read_bytes())
(a.output / "publish_receipts.py").write_bytes(Path(__file__).read_bytes())
counts = python["pytest"]["counts"]
lines = [
    "# Post-integration projection checkpoint", "", "AuthorityEffect: None.", "",
    f"Windows-only offline source: `{source}`; tree `{native['source_tree']}`.", "",
    "This source integrates merged PRs 256 and 257. The new PR targets main.",
    "The prior projection_registry_001 capsule is historical and remains unchanged.", "",
    "## Executed checks", "",
    f"Python: {counts['collected']} collected, {counts['executed']} executed, {counts['passed']} passed.",
    f"Failures {counts['failed']}; errors {counts['errors']}; skips {counts['skipped']}; xfails {counts['xfailed']}.",
    "One sequential batch, three explicit files, eight workers, importlib and external basetemp.", "",
    "| Native target | Executed | Passed |", "| --- | ---: | ---: |",
]
for row in native["populations"]:
    lines.append(f"| {row['name']} | {row['executed']} | {row['passed']} |")
lines += [
    "", "All-target omega_contracts Clippy passed with warnings denied.",
    "The math, binding and packet targets include finding-baseline drift checks;",
    "their passing results do not discharge the recorded findings or establish",
    "operational contract completeness. These are not campaign completion gates.", "",
    "## Still-open obligations", "",
    "Projection review accounts for 57 reviewed and 258 unreconciled definitions.",
    "Strict completion still exits 2. The complete-input native audit exits 1",
    "with STATIC_INCOMPLETE and 1,405 unbound Rust sources. M1-M5 remain open.",
    "No mutations were rerun for this integration checkpoint. Earlier mutation",
    "receipts remain bound to their own source, with no blanket final-state credit.", "",
    "The clean-checkout runner, raw outputs, tool/lock/binary identities and",
    "input digests are retained here. The large native stdin remains external",
    "and is reconstructible from this source's Git objects. index.json covers",
    "every retained artifact but itself. Linux and live providers are unverified.", "",
]
(a.output / "report.md").write_text("\n".join(lines), encoding="utf-8")
rows = []
for path in a.output.rglob("*"):
    if path.is_file():
        raw = path.read_bytes()
        rows.append({"path": path.relative_to(a.output).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
rows.sort(key=lambda row: row["path"].encode("utf-8"))
excluded = a.native / "binding-audit/native.stdin.json"
index = {"schema": "omega.projection-integration.custody.v1", "authority_effect": "None",
         "tested_source": source, "files": rows,
         "excluded_native_input": {"bytes": excluded.stat().st_size, "sha256": sha(excluded.read_bytes())}}
(a.output / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(rows), "bytes": sum(row["bytes"] for row in rows)}))

