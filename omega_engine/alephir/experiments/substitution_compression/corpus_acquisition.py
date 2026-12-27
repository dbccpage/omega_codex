"""Corpus acquisition for the substitution-compression experiment.

AuthorityEffect: None. Opt-in experiment; not part of the production
Ball path. Compiles a frozen, dependency-closed set of Aleph modules
with the pinned Lean (direct `lean -o`, the same command shape as
`aleph_ir.production._compile`) and exports them through the existing
exporter `fm/lean/AlephIR/ExportIR.lean` (the same command shape as
`aleph_ir.production._export`, `--include-proofs`). Records are the
production canonical records (`aleph_ir.production.canon_record`).

The module set, the family assignment, and the train/held-out split
are frozen in this file *before* any mining happens; the split is
written to `corpus/split_manifest.json` with a digest that the miner
must match before it runs. Modules whose import closure leaves
`fm/lean` (unresolved import, e.g. Mathlib or a missing owner) are
refused and recorded, with their dependents blocked; nothing is
manufactured to replace them.
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parents[1]  # omega_engine/alephir/
REPO = HERE.parents[3]

from aleph_ir.domain.module_identity import canon_module, dependency_fingerprint, module_of, parse_imports  # noqa: E402
from aleph_ir.infrastructure.production_archive import canon_record, load_jsonl, receipt_problem  # noqa: E402
from aleph_ir.domain.export_receipt import parse_export_receipts  # noqa: E402

FM_LEAN = REPO / "fm" / "lean"
EXPORTER = FM_LEAN / "AlephIR" / "ExportIR.lean"
TOOLCHAIN_LABEL = "4.35.0"
# Declared admission cap for one module's export. A module whose
# single export exceeds this is refused with its byte count recorded,
# never silently truncated and never admitted partially.
MAX_EXPORT_BYTES = 64 * 1024 * 1024
OUT = HERE / "corpus"
if "SUBST_SCRATCH" not in os.environ:
    raise SystemExit(
        "SUBST_SCRATCH must name a scratch directory on a disk with "
        "room for the .olean closure (a small tmpfs fills and the run "
        "dies with 'No space left on device'; that failure happened "
        "once during this experiment and is why this is explicit)")
SCRATCH = Path(os.environ["SUBST_SCRATCH"])

# Pilot slice first (the foundational trunk), then expansion clusters
# in a fixed priority order. Family of a module = first cluster whose
# closure contains it; trunk modules are side information for both
# splits. Split assignment alternates by cluster order and is frozen
# here, before mining.
PILOT = [
    "Aleph.«0.0.0.0.0.PreMark»",
    "Aleph.«0.0.0.0.0.Mark»",
    "Aleph.«0.0.0.0.0.MinusOne»",
    "Aleph.«0.0.0.0.1.Relation»",
    "Aleph.«0.0.0.0.2.Reports»",
    "Aleph.«0.0.0.0.3.Obstruction»",
]
CLUSTERS = [
    ("primitive_core", "Aleph.«0.0.2.3.1.PrimitiveCore»", "train"),
    ("transition_alphabet", "Aleph.«0.4.4.0.137.TransitionAlphabet»", "heldout"),
    ("nine_readings", "Aleph.«1.1.0.0.119.NineReadings»", "train"),
    ("balance_completion", "Aleph.«0.1.5.2.0.BalanceCompletion»", "heldout"),
    ("finite_arith_readouts", "Aleph.«0.7.2.0.0.FiniteArithmeticReadouts»", "train"),
    ("probabilistic_gluing", "Aleph.«0.4.4.0.0.ProbabilisticGluing»", "heldout"),
    ("lggr_viii", "Aleph.«1.1.0.0.201.LggrVIII»", "train"),
    ("bounded_loss", "Aleph.«0.2.4.19.0.BoundedLoss»", "heldout"),
    ("profile_preorder", "Aleph.«1.2.0.0.53.ProfilePreorderBridge»", "train"),
]


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def dumps(obj) -> str:
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"),
                      sort_keys=True)


def build_graph():
    files = {}
    for path in FM_LEAN.rglob("*.lean"):
        rel = str(path.relative_to(FM_LEAN))
        files[canon_module(module_of(rel))] = {"rel": rel, "path": path}
    for info in files.values():
        text = info["path"].read_text(encoding="utf-8", errors="replace")
        info["imports"] = [canon_module(i) for i in parse_imports(text)]
        info["sha256"] = sha256_file(info["path"])
    return files


def closure(files, roots):
    seen, stack = set(), list(roots)
    while stack:
        module = stack.pop()
        if module in seen:
            continue
        seen.add(module)
        info = files.get(module)
        if info:
            stack.extend(info["imports"])
    return seen


def topo(files, modules):
    order, state = [], {}

    def visit(module):
        mark = state.get(module)
        if mark == "done":
            return
        if mark == "open":
            raise ValueError(f"import cycle at {module}")
        state[module] = "open"
        info = files.get(module)
        if info:
            for dep in info["imports"]:
                if dep in modules:
                    visit(dep)
        state[module] = "done"
        order.append(module)

    for module in sorted(modules):
        visit(module)
    return order


def _oom_protect_parent():
    """Best effort: make the OOM killer prefer the Lean children.

    A heavy module export can exhaust the machine's memory; the
    driver must survive to record that module as a refusal instead of
    dying with it. Children reset their own score in the preexec
    hook below so they stay the preferred victims.
    """
    try:
        Path("/proc/self/oom_score_adj").write_text("-800")
    except OSError:
        pass


def _oom_child():
    try:
        Path("/proc/self/oom_score_adj").write_text("800")
    except OSError:
        pass


def main():
    _oom_protect_parent()
    lean = os.environ.get("LEAN_BIN")
    if not lean:
        raise SystemExit("LEAN_BIN must name the pinned Lean 4.35.0 binary")
    version = subprocess.run([lean, "--version"], capture_output=True,
                             text=True, timeout=60).stdout.strip()
    if TOOLCHAIN_LABEL not in version:
        raise SystemExit(f"wrong toolchain: {version}")
    files = build_graph()
    pilot_closure = closure(files, PILOT)
    cluster_closures = [(name, root, split, closure(files, [root]))
                        for name, root, split in CLUSTERS]
    wanted = set(pilot_closure)
    for _name, _root, _split, cl in cluster_closures:
        wanted |= cl
    # Family assignment: trunk first, then clusters in priority order.
    family = {}
    for module in pilot_closure:
        family[module] = ("trunk", "side")
    for name, _root, split, cl in cluster_closures:
        for module in cl:
            family.setdefault(module, (name, split))
    # Refusals: closure members with no file, or importing outside fm/lean.
    refusals = []
    usable = set()
    for module in sorted(wanted):
        info = files.get(module)
        if info is None:
            refusals.append({"module": module, "reason": "no-source-file"})
            continue
        outside = [i for i in info["imports"]
                   if i not in files and i != "Init" and not i.startswith("Lean")]
        if outside:
            refusals.append({"module": module, "reason": "imports-outside-fm-lean",
                             "imports": outside})
            continue
        usable.add(module)
    order = topo(files, usable)
    # A usable module whose dependency was refused is blocked, in order.
    blocked = set()
    for module in order:
        deps = [i for i in files[module]["imports"] if i in wanted]
        if any(d not in usable or d in blocked for d in deps):
            blocked.add(module)
    order = [m for m in order if m not in blocked]
    for module in sorted(blocked):
        refusals.append({"module": module, "reason": "dependency-blocked"})
    # Free the full-estate graph: only admitted modules are needed from
    # here (fingerprints, topo order and the export loop all range over
    # them), and holding 220k file entries in RAM next to a Lean child
    # is what got an earlier run OOM-killed. Fingerprints of admitted
    # modules are unchanged: every import of an admitted module is
    # itself admitted or file-less, by construction above.
    files = {m: files[m] for m in usable if m in files}
    dead = set()
    fingerprints = {}

    def fingerprint(module):
        if module not in fingerprints:
            info = files[module]
            children = [(i, fingerprint(i)) for i in info["imports"]
                        if i in files]
            fingerprints[module] = dependency_fingerprint(
                info["sha256"], children)
        return fingerprints[module]

    olean_root = SCRATCH / "olean"
    olean_root.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(olean_root)
    manifest_modules = []
    # Records are spilled per module to scratch as they are admitted;
    # the corpus is never held in RAM next to a Lean child (an earlier
    # run was OOM-killed doing exactly that).
    records_dir = SCRATCH / "records"
    records_dir.mkdir(parents=True, exist_ok=True)
    total_records = 0
    seen_keys = set()
    duplicate_records = []
    for module in order:
        info = files[module]
        olean = olean_root / Path(info["rel"]).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        entry = {"module": module, "source_file": info["rel"],
                 "source_sha256": info["sha256"],
                 "closure_fingerprint": fingerprint(module),
                 "family": family[module][0], "split": family[module][1]}
        if any(dep in dead for dep in info["imports"]):
            entry["status"] = "dependency-blocked"
            manifest_modules.append(entry)
            dead.add(module)
            continue
        # Resume reuse, bound the production way: an existing export is
        # reused only when a sidecar binds it to the current source
        # digest, closure fingerprint, exporter digest and toolchain,
        # and the stored receipt still validates. A path alone is not
        # a match.
        export_dir = SCRATCH / "export"
        export_dir.mkdir(parents=True, exist_ok=True)
        stem = hashlib.sha256(module.encode()).hexdigest()
        jsonl_path = export_dir / (stem + ".jsonl")
        sidecar_path = export_dir / (stem + ".receipt.json")
        exporter_sha = sha256_file(EXPORTER)
        if sidecar_path.is_file() and jsonl_path.is_file() \
                and olean.is_file():
            sidecar = json.loads(sidecar_path.read_text())
            if sidecar.get("module") == module \
                    and sidecar.get("source_sha256") == info["sha256"] \
                    and sidecar.get("closure_fingerprint") == entry[
                        "closure_fingerprint"] \
                    and sidecar.get("exporter_sha256") == exporter_sha \
                    and sidecar.get("toolchain") == TOOLCHAIN_LABEL \
                    and not receipt_problem(sidecar.get("receipt"),
                                            toolchain=TOOLCHAIN_LABEL):
                rows = load_jsonl(jsonl_path)
                kept = 0
                spill = records_dir / (stem + ".jsonl")
                with spill.open("w", encoding="utf-8",
                                newline="\n") as handle:
                    for row in rows:
                        record = canon_record(row)
                        key = (record["module"], record["name"])
                        if key in seen_keys:
                            duplicate_records.append(
                                {"module": key[0], "name": key[1]})
                            continue
                        seen_keys.add(key)
                        handle.write(dumps(record) + "\n")
                        kept += 1
                total_records += kept
                entry["status"] = "exported"
                entry["records"] = kept
                entry["reused"] = True
                entry["records_emitted"] = sidecar["receipt"].get(
                    "records_emitted")
                manifest_modules.append(entry)
                print(f"reused {module}: {kept} records", flush=True)
                continue
        proc = subprocess.run([lean, "-o", str(olean), info["rel"]],
                              cwd=str(FM_LEAN), env=env, capture_output=True,
                              timeout=900, preexec_fn=_oom_child)
        if proc.returncode != 0 or not olean.is_file():
            entry["status"] = ("killed-oom" if proc.returncode == -9
                               else "compile-failed")
            entry["error"] = (proc.stdout + proc.stderr).decode(
                "utf-8", "replace")[:500]
            manifest_modules.append(entry)
            dead.add(module)
            continue
        # Stream the export straight to its file: capturing it in RAM
        # and then parsing it whole is what OOM-killed earlier runs
        # (one module's export is 427 MB of JSON).
        jsonl_path = SCRATCH / "export" / (hashlib.sha256(
            module.encode()).hexdigest() + ".jsonl")
        jsonl_path.parent.mkdir(parents=True, exist_ok=True)
        with jsonl_path.open("wb") as handle:
            proc = subprocess.run(
                [lean, "--run", str(EXPORTER), "--include-proofs",
                 "--module", module, str(olean)],
                cwd=str(FM_LEAN), env=env, stdout=handle,
                stderr=subprocess.PIPE, timeout=900,
                preexec_fn=_oom_child)
        if proc.returncode != 0:
            entry["status"] = ("killed-oom" if proc.returncode == -9
                               else "export-failed")
            entry["error"] = proc.stderr.decode(
                "utf-8", "replace")[:500]
            manifest_modules.append(entry)
            dead.add(module)
            continue
        export_bytes = jsonl_path.stat().st_size
        if export_bytes > MAX_EXPORT_BYTES:
            entry["status"] = "export-too-large"
            entry["export_bytes"] = export_bytes
            entry["error"] = (
                f"export is {export_bytes} bytes, over the declared "
                f"{MAX_EXPORT_BYTES}-byte admission cap; records not "
                "admitted (the export file is retained in scratch as "
                "evidence)")
            manifest_modules.append(entry)
            dead.add(module)
            print(f"refused {module}: export-too-large "
                  f"({export_bytes} bytes)", flush=True)
            continue
        receipts = parse_export_receipts(proc.stderr.decode("utf-8", "replace"))
        if len(receipts) > 1:
            problem = f"duplicate-export-receipt: {len(receipts)}"
        else:
            receipt = receipts[0] if receipts else None
            problem = receipt_problem(receipt, toolchain=TOOLCHAIN_LABEL)
        if problem:
            entry["status"] = "receipt-refused"
            entry["error"] = problem
            manifest_modules.append(entry)
            dead.add(module)
            continue
        rows = load_jsonl(jsonl_path)
        kept = 0
        spill = records_dir / (stem + ".jsonl")
        with spill.open("w", encoding="utf-8", newline="\n") as handle:
            for row in rows:
                record = canon_record(row)
                key = (record["module"], record["name"])
                if key in seen_keys:
                    duplicate_records.append(
                        {"module": key[0], "name": key[1]})
                    continue
                seen_keys.add(key)
                handle.write(dumps(record) + "\n")
                kept += 1
        total_records += kept
        entry["status"] = "exported"
        entry["records"] = kept
        entry["records_emitted"] = receipt.get("records_emitted")
        manifest_modules.append(entry)
        sidecar_path.write_text(dumps({
            "module": module, "source_sha256": info["sha256"],
            "closure_fingerprint": entry["closure_fingerprint"],
            "exporter_sha256": exporter_sha, "toolchain": TOOLCHAIN_LABEL,
            "receipt": receipt}), encoding="utf-8")
        print(f"exported {module}: {kept} records", flush=True)
    failed = [e["module"] for e in manifest_modules
              if e["status"] not in ("exported",)]
    # Admission is per module and was decided in the loop (a module's
    # records are admitted iff its own export succeeded); the spills
    # are concatenated in topo order, streamed, never loaded whole.
    OUT.mkdir(parents=True, exist_ok=True)
    reference = OUT / "reference.jsonl"
    written = 0
    with reference.open("w", encoding="utf-8", newline="\n") as handle:
        for entry in manifest_modules:
            if entry["status"] != "exported":
                continue
            spill = records_dir / (
                hashlib.sha256(entry["module"].encode()).hexdigest()
                + ".jsonl")
            with spill.open("r", encoding="utf-8") as source:
                for line in source:
                    handle.write(line)
                    written += 1
    if written != total_records:
        raise SystemExit(
            f"spill assembly mismatch: {written} != {total_records}")
    split = {"schema": "aleph_ir.subst-split/v1", "authority_effect": "None",
             "frozen_before_mining": True,
             "assignment_rule": "family = first cluster (priority order in corpus.py) whose closure contains the module; trunk = pilot closure; splits alternate by cluster order as listed in corpus.py",
             "modules": {e["module"]: {"family": e["family"],
                                       "split": e["split"],
                                       "status": e["status"]}
                         for e in manifest_modules}}
    split_blob = dumps(split)
    (OUT / "split_manifest.json").write_text(split_blob + "\n", encoding="utf-8")
    manifest = {
        "schema": "aleph_ir.subst-corpus/v1", "authority_effect": "None",
        "base_commit": os.environ.get("BASE_COMMIT", ""),
        "toolchain": version,
        "toolchain_pin_file": (FM_LEAN / "lean-toolchain").read_text().strip(),
        "exporter": "fm/lean/AlephIR/ExportIR.lean",
        "exporter_sha256": sha256_file(EXPORTER),
        "export_flags": ["--include-proofs"],
        "erased_by_export": ["binder names inside type_tree and body_tree",
                             "Expr.mdata payloads", "metavariable identity"],
        "modules": manifest_modules,
        "refusals": refusals,
        "failed_modules": failed,
        "duplicate_records": duplicate_records,
        "record_count": written,
        "reference_jsonl_sha256": sha256_file(reference),
        "split_manifest_sha256": hashlib.sha256(
            (split_blob + "\n").encode()).hexdigest(),
    }
    (OUT / "corpus_manifest.json").write_text(
        dumps(manifest) + "\n", encoding="utf-8")
    print(dumps({"records": written, "modules": len(manifest_modules),
                 "failed": failed, "refusals": len(refusals)}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
