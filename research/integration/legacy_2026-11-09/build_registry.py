"""Build or check claim_registry.json from the pinned unit maps.

Registry shape: Repository -> Commit -> File -> Theorem -> Admissions -> Result
-> Countermodel -> Open obligations.

Inputs live in units/: MANIFEST.json names every expected unit, its status
(verified | mapped | unmapped), and the sha256 of each map and verifier file.
The build refuses, before touching the output, when:
  - a manifest unit's map or verifier is missing, malformed, or has a wrong hash;
  - a map or verifier file is present that the manifest does not list;
  - a map's or verifier's unit field names another unit;
  - a map's repository is unknown or its declared commit conflicts with the pin;
  - a correction names an unknown claim id or field.
The output is written to a temporary file and moved into place only on success.

Usage:
  python3 build_registry.py              # rebuild claim_registry.json
  python3 build_registry.py --check      # exit 1 unless the committed file is reproduced
  python3 build_registry.py --units DIR --out PATH
"""
import argparse
import collections
import hashlib
import json
import os
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCHEMA = "Repository -> Commit -> File -> Theorem -> Admissions -> Result -> Countermodel -> Open obligations"
FIELDS = {"statement", "kind", "status", "source", "admissions", "omega_counterpart", "verdict", "reason"}


class RegistryError(Exception):
    pass


def _load(path):
    try:
        raw = path.read_bytes()
    except OSError as exc:
        raise RegistryError(f"{path.name}: cannot read ({exc.strerror})")
    try:
        return raw, json.loads(raw)
    except json.JSONDecodeError as exc:
        raise RegistryError(f"{path.name}: malformed JSON ({exc.msg} at line {exc.lineno})")


def _pin_matches(declared, pin):
    declared = (declared or "").strip().lower()
    return len(declared) >= 7 and pin.lower().startswith(declared)


def build(units_dir, wave_path):
    units_dir = Path(units_dir)
    _, manifest = _load(units_dir / "MANIFEST.json")
    pins = manifest.get("sources") or {}
    entries = manifest.get("units") or []
    if not entries:
        raise RegistryError("MANIFEST.json lists no units")
    names = [e["unit"] for e in entries]
    dupes = [n for n, k in collections.Counter(names).items() if k > 1]
    if dupes:
        raise RegistryError(f"MANIFEST.json lists units twice: {dupes}")

    present = {p.name for p in units_dir.glob("*.map.json")} | {p.name for p in units_dir.glob("*.verify.json")}
    expected = set()
    for e in entries:
        if e["status"] in ("mapped", "verified"):
            expected.add(f"{e['unit']}.map.json")
        if e["status"] == "verified":
            expected.add(f"{e['unit']}.verify.json")
    unexpected = sorted(present - expected)
    if unexpected:
        raise RegistryError(f"files not in MANIFEST.json: {unexpected}")

    claims, applied, coverage = [], 0, []
    for e in entries:
        unit, status = e["unit"], e["status"]
        if status == "unmapped":
            coverage.append({"unit": unit, "status": "unmapped", "reason": e.get("reason", "")})
            continue
        if status not in ("mapped", "verified"):
            raise RegistryError(f"{unit}: unknown status {status!r}")
        raw, m = _load(units_dir / f"{unit}.map.json")
        if hashlib.sha256(raw).hexdigest() != e.get("map_sha256"):
            raise RegistryError(f"{unit}.map.json: sha256 differs from MANIFEST.json")
        if m.get("unit") != unit:
            raise RegistryError(f"{unit}.map.json: names unit {m.get('unit')!r}")
        repo = m.get("repo")
        if repo not in pins:
            raise RegistryError(f"{unit}: unknown repository {repo!r}")
        if not _pin_matches(m.get("commit"), pins[repo]):
            raise RegistryError(f"{unit}: declared commit {m.get('commit')!r} conflicts with pin {pins[repo]}")
        res = collections.OrderedDict((r["id"], dict(r)) for r in m["results"])
        if len(res) != len(m["results"]):
            raise RegistryError(f"{unit}: duplicate claim ids")

        if status == "verified":
            raw, v = _load(units_dir / f"{unit}.verify.json")
            if hashlib.sha256(raw).hexdigest() != e.get("verify_sha256"):
                raise RegistryError(f"{unit}.verify.json: sha256 differs from MANIFEST.json")
            if v.get("unit") != unit:
                raise RegistryError(f"{unit}.verify.json: names unit {v.get('unit')!r}")
            if not isinstance(v.get("corrections"), list):
                raise RegistryError(f"{unit}.verify.json: no corrections list")
            for c in v["corrections"]:
                r = res.get(c.get("id"))
                if r is None:
                    raise RegistryError(f"{unit}.verify.json: correction for unknown claim {c.get('id')!r}")
                if c.get("field") not in FIELDS:
                    raise RegistryError(f"{unit}.verify.json: correction to unknown field {c.get('field')!r}")
                r[c["field"]] = c["new"]
                r.setdefault("corrections", []).append(
                    {"field": c["field"], "old": c.get("old"), "evidence": c.get("evidence")})
                applied += 1
        else:
            coverage.append({"unit": unit, "status": "mapped", "reason": "map not verified"})

        for r in res.values():
            file, _, thm = (r.get("source") or "").partition(":")
            oc = r.get("omega_counterpart") or {}
            if isinstance(oc, str):
                oc = {"kind": "lean_decl" if ":" in oc else "ref", "ref": oc}
            claims.append({
                "id": r["id"], "repository": repo, "commit": pins[repo][:7],
                "file": file, "theorem": thm or None, "kind": r.get("kind"),
                "admissions": r.get("admissions") or [],
                "result": {"statement": r.get("statement"), "status": r.get("status")},
                "countermodel": r.get("statement") if r.get("kind") == "countermodel" else None,
                "open_obligation": r.get("statement") if r.get("kind") == "open" or r.get("status") == "open" else None,
                "omega": {"kind": oc.get("kind"), "ref": oc.get("ref") or None},
                "verdict": r.get("verdict"), "reason": r.get("reason"),
                "verification": status,
                "corrections": r.get("corrections", []), "unit": unit})

    _, wave = _load(Path(wave_path))
    by = collections.Counter(c["verdict"] for c in claims)
    return {
        "schema": SCHEMA,
        "sources": {k: {"commit": v} for k, v in pins.items()},
        "omega_base": manifest.get("omega_base"),
        "coverage_gap": coverage,
        "counts": {"units": len(entries), "claims": len(claims), "verifier_corrections_applied": applied,
                   "by_verdict": dict(sorted(by.items())),
                   "countermodels": sum(1 for c in claims if c["countermodel"]),
                   "open_obligations": sum(1 for c in claims if c["open_obligation"])},
        "wave1_slices": [{"id": s["id"], "title": s["title"], "targets": s["targets"], "sources": s["sources"]}
                         for s in wave],
        "claims": claims,
    }


def render(registry):
    return (json.dumps(registry, indent=1, ensure_ascii=False) + "\n").encode("utf-8")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--units", default=HERE / "units")
    ap.add_argument("--wave", default=HERE / "wave1.json")
    ap.add_argument("--out", default=HERE / "claim_registry.json")
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    out = Path(a.out)
    try:
        data = render(build(a.units, a.wave))
    except RegistryError as exc:
        print(f"registry: refused: {exc}", file=sys.stderr)
        return 2
    if a.check:
        if not out.exists() or out.read_bytes() != data:
            print(f"registry: {out.name} is not reproduced by its inputs", file=sys.stderr)
            return 1
        print("registry: reproduced")
        return 0
    fd, tmp = tempfile.mkstemp(dir=out.parent, prefix=".registry-", suffix=".json")
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
        os.replace(tmp, out)
    except BaseException:
        os.unlink(tmp)
        raise
    print(f"registry: wrote {out.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
