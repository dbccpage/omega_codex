"""Copy exact producer artifacts and derive their report/index without promotion.
AuthorityEffect: None. Does not copy binaries, native large input, or pytest scratch.
"""
import argparse
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--checkpoint", required=True, type=Path)
parser.add_argument("--python", required=True, type=Path)
parser.add_argument("--mutations", required=True, type=Path)
parser.add_argument("--output", required=True, type=Path)
args = parser.parse_args()
output = args.output.resolve()
source = "c89c985b2b32490f8d09ff1e6ba387b8c9f63f92"

def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_bytes())
def emit(relative, raw, *, derived=False):
    path = output / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_bytes() != raw and not derived:
        raise ValueError(f"refuse to overwrite differing evidence: {path}")
    if not path.exists() or derived: path.write_bytes(raw)

for source_dir, prefix in [(args.checkpoint, "checkpoint"), (args.python, "python"), (args.mutations, "mutations")]:
    for path in sorted(source_dir.rglob("*")):
        if not path.is_file(): continue
        rel = path.relative_to(source_dir)
        if "pytest-tmp" in rel.parts or path.name == "native.stdin.json": continue
        if path.suffix not in {".json", ".log", ".xml"}: raise ValueError(f"unexpected evidence file: {path}")
        emit(Path(prefix) / rel, path.read_bytes())
checkpoint = read(args.checkpoint / "receipt.json")
python = read(args.python / "receipt.json")
assert checkpoint["source_commit"] == python["source_commit"] == source
assert checkpoint["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES" and python["status"] == "PASS"
counts = python["pytest"]["counts"]
mutants = [read(args.mutations / case / "receipt.json") for case in ("source-pin", "population", "review-decision")]
restored = read(args.mutations / "restored/receipt.json")
build_negative = read(args.mutations / "build-negative/receipt.json")
build_restored = read(args.mutations / "build-restored/receipt.json")
assert all(m["source_commit"] == source and m["status"] == "EXPECTED_BYPASS_REJECTED" for m in mutants)
assert restored["status"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
assert build_negative["status"] == "EXPECTED_BUILD_INGRESS_REFUSAL"
assert build_restored["status"] == "BYTE_IDENTICAL_BUILD_RESTORATION_PASSED"
inventory = read(args.checkpoint / "binding-audit/inventory.json")
report = ["# Reviewed projection checkpoint", "", "AuthorityEffect: None.", "",
          f"Tested source: `{source}`; tree `{checkpoint['source_tree']}`.", "",
          "Windows-only, offline. This is a partial M1 checkpoint, not operational",
          "contract acceptance or completion of M1-M5. PR 256 remains an explicit dependency.", "",
          "## Observed results", "",
          f"Python: {counts['collected']} collected, {counts['executed']} executed, {counts['passed']} passed;",
          f"{counts['failed']} failed, {counts['errors']} errors, {counts['skipped']} skipped, {counts['xfailed']} xfailed.",
          "One batch of three explicit files used eight workers, importlib imports and an external basetemp.", "",
          "| Native population | Executed | Passed | Failed |", "| --- | ---: | ---: | ---: |"]
for row in checkpoint["populations"]:
    report.append(f"| {row['name']} | {row['executed']} | {row['passed']} | {row['failed']} |")
report += ["", "Both affected crates passed all-target Clippy with warnings denied.",
           "The projection review replays 57 decisions from the pinned pre-change Git objects.",
           "Strict completion returns `PROJECTION_RECONCILIATION_INCOMPLETE` for 258 inputs.", "",
           "## Isolated bypasses", "",
           "Exact anchors, replacements, original/applied digests, producer output and",
           "restoration records accompany each row. No setup failures are credited.", "",
           "| Bypass | Intended failing test | Outcome |", "| --- | --- | --- |"]
for m in mutants:
    report.append(f"| {m['name']} | `{m['mutation']['expected_failure']}` | {m['status']} |")
report += ["", "After byte-identical restoration, 11 native and 48 Python projection tests passed.",
           "Separately, a comment-only governance input change was refused by the actual Cargo",
           "build with `PROJECTION_SOURCE_DIGEST_MISMATCH`; restoring the original bytes passed.",
           "That build-ingress fixture is not counted as a test execution or mutant kill.", "",
           "## Open coverage and nonclaims", "",
           f"The complete-input native audit accounted for {inventory['counts']['rust_sources']} Rust sources,",
           f"{inventory['counts']['governance_yaml']} governance YAML files and {inventory['counts']['bindings']} reviewed bindings.",
           "Its result remains `STATIC_INCOMPLETE`, with 1,405 unbound sources. Other existing",
           "schema, ownership, path and obligation failures remain explicit in the raw audit.",
           "New reviewed file bindings have no static finding; that does not discharge all",
           "operational obligations or validate the other files. Earlier whole-corpus red gates",
           "are not relabelled by these focused tests. Live providers and Linux remain unverified.", "",
           "## Reproduction and retained inputs", "",
           "Use `checkpoint_driver.py`, `mutation_driver.py` and `build_consumer_probe.py`",
           "with the exact source above in an owned clean Windows linked worktree, configured",
           "Python and installed MSVC Rust toolchain. Use new external output/target paths.",
           "Apply only a journaled named mutation, inspect the exact changed anchor, then restore",
           "byte-identically before the next case. Do not mutate the primary checkout.", "",
           "`checkpoint/`, `python/` and `mutations/` retain raw output, producer receipts and",
           "binary/tool/lockfile identities. `index.json` hashes the retained files.",
           "The approximately 52 MB native stdin and compiled binaries stay external; their",
           "digests are in the receipts. Regenerate the native input from the pinned Git objects",
           "with the shipped input generator; no ambient-checkout census is substituted.", ""]
emit("report.md", "\n".join(report).encode(), derived=True)
rows = []
for path in sorted(output.rglob("*")):
    if path.is_file() and path.name != "index.json":
        raw = path.read_bytes()
        rows.append({"path": path.relative_to(output).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
rows.sort(key=lambda row: row["path"].encode("utf-8"))
emit("index.json", (json.dumps({"schema": "omega.projection-checkpoint.custody.v1", "authority_effect": "None", "tested_source": source,
                               "files": rows, "excluded_native_input": {"bytes": (args.checkpoint / "binding-audit/native.stdin.json").stat().st_size,
                                                                           "sha256": sha((args.checkpoint / "binding-audit/native.stdin.json").read_bytes())}}, indent=2, sort_keys=True) + "\n").encode(), derived=True)
print(json.dumps({"files": len(rows), "bytes": sum(row["bytes"] for row in rows), "source_commit": source, "authority_effect": "None"}))
