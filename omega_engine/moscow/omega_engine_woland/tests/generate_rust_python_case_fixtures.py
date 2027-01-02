"""Freeze Python Unicode 15 upper/lower mappings before native sandbox rendering."""

from __future__ import annotations

import argparse
import hashlib
import json
import unicodedata
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-data", action="store_true", help="Also regenerate the Rust tables.")
    args = parser.parse_args()
    if unicodedata.unidata_version != "15.0.0":
        raise ValueError("this oracle requires Python Unicode 15.0.0")
    root = next(path for path in Path(__file__).resolve().parents if (path / ".git").exists())
    mappings = {"upper": [], "lower": []}
    fingerprints = {name: hashlib.sha256() for name in mappings}
    cased, ignorable = [], []
    contextual = hashlib.sha256()
    for point in range(0x110000):
        if 0xD800 <= point <= 0xDFFF:
            continue
        character = chr(point)
        contextual.update(point.to_bytes(4, "big"))
        for word in ("AΣ" + character + "1", "AΣ" + character + "A", "A" + character + "Σ"):
            contextual.update(word.lower().encode() + b"\x00")
        is_cased = character.islower() or character.isupper() or character.istitle()
        if is_cased:
            cased.append(point)
        # Source lower() probes recover the contextual final-sigma predicates.
        if (("AΣ" + character + "1").lower()[1] == "ς" if is_cased else
                ("AΣ" + character + "A").lower()[1] == "σ"):
            ignorable.append(point)
        for name, entries in mappings.items():
            text = getattr(character, name)()
            if text != character:
                entries.append((point, text))
            fingerprints[name].update(point.to_bytes(4, "big") + text.encode() + b"\x00")
    texts = ["", "hold", "unattested", "ß ﬃ ǰ ŉ ΐ ῳ", "e\u0301 é Ω中🙂\U000f0000",
             "i I ı İ", "\x00\u001c\u00a0\u200b", "\U00010d50\U00001c89",
             "CHECK_PASSED", "unknown e\u0301", "ΟΣ", "ΟΣΑ", "AΣ1A", "AΣ'1", "AΣ'A",
             "AΣ\u0301A", "AΣ\u03011", "AΣᵃ1", "1ΣᵃA", "A\u0301Σ"]
    vectors = [{"text": text, "upper": text.upper(), "lower": text.lower()} for text in texts]
    path = root / "omega_engine/crates_rs/tests/omega_types/fixtures/python_case_v1.json"
    path.write_text(json.dumps({"unicode_version": unicodedata.unidata_version,
                               "mappings": mappings, "vectors": vectors,
                               "cased": cased, "case_ignorable": ignorable,
                               "contextual_fingerprint": contextual.hexdigest(),
                               "fingerprints": {name: h.hexdigest() for name, h in fingerprints.items()}},
                              ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if args.emit_data:
        lines = ["//! Frozen Python Unicode 15.0.0 full casing and final-sigma predicates.",
                 "//! Generated from the pre-implementation python_case_v1.json oracle."]
        for name, entries in mappings.items():
            lines.append(f"pub(crate) const {name.upper()}: &[(u32, &str)] = &[")
            lines.extend(f"({n}, {json.dumps(s, ensure_ascii=False)})," for n, s in entries)
            lines.append("];")
        for name, points in [("CASED", cased), ("CASE_IGNORABLE", ignorable)]:
            ranges = []
            for point in points:
                if ranges and ranges[-1][1] + 1 == point:
                    ranges[-1][1] = point
                else:
                    ranges.append([point, point])
            lines.append(f"pub(crate) const {name}: &[(u32, u32)] = &[")
            lines.extend(f"({low}, {high})," for low, high in ranges)
            lines.append("];")
        (root / "omega_engine/crates_rs/omega_types/src/python_case_v1.rs").write_text(
            "\n".join(lines) + "\n", encoding="utf-8")
    print(f"Frozen {len(vectors)} upper/lower strings, two scalar and one contextual exhaustive fingerprints "
          f"and mapping tables before implementation; Unicode {unicodedata.unidata_version}.")


if __name__ == "__main__":
    main()
