"""Add the import_closure field to every stored Lean receipt (one-off migration, re-runnable).

The field maps every repository Lean source in the module's transitive import closure to its
SHA-256. It is inserted after direct_imports; no other field changes. The CI step that recomputes
each receipt (check_primitive_difference.check) then has to reproduce it exactly.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
import check_primitive_difference as checker  # noqa: E402

changed = 0
for module, rel in checker.RECEIPTS.items():
    path = ROOT / rel
    data = json.loads(path.read_text(encoding="utf-8"))
    closure = checker.import_closure(module)
    out = {}
    for key, value in data.items():
        if key == "import_closure":
            continue
        out[key] = value
        if key == "direct_imports":
            out["import_closure"] = closure
    if "import_closure" not in out:  # receipts that predate direct_imports
        items = list(out.items())
        pos = next(i for i, (k, _) in enumerate(items) if k == "source_sha256") + 1
        out = dict(items[:pos] + [("import_closure", closure)] + items[pos:])
    text = json.dumps(out, indent=2) + "\n"
    if text != path.read_text(encoding="utf-8"):
        path.write_text(text, encoding="utf-8", newline="\n")
        changed += 1
print(f"{changed} of {len(checker.RECEIPTS)} receipts updated")
