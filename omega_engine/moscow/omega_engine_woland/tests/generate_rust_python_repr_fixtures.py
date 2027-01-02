"""Freeze source string repr vectors and every Unicode scalar's repr fingerprint."""

from __future__ import annotations

import hashlib
import json
import unicodedata
from pathlib import Path


def main():
    samples = ["", "plain", "'", '"', "'\"", "a\\b", "\n\r\t", "é", "e\u0301", "🙂",
               "\x00\x01\x7f", "\u00a0", "\u2028", "\u200b", "\ue000", "\U000f0000",
               "'with\u00a0space'", '"with\u200bspace"', "\u001c\u001d\u001e\u001f"]
    fingerprint = hashlib.sha256()
    for code in range(0x110000):
        if 0xD800 <= code <= 0xDFFF:
            continue
        encoded = repr(chr(code)).encode()
        fingerprint.update(code.to_bytes(4, "big") + len(encoded).to_bytes(4, "big") + encoded)
    root = next(path for path in Path(__file__).resolve().parents if (path / ".git").exists())
    folder = root / "omega_engine/crates_rs/tests/omega_types/fixtures"
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "python_repr_v1.json").write_text(json.dumps({
        "unicode_version": unicodedata.unidata_version, "scalar_repr_sha256": fingerprint.hexdigest(),
        "vectors": [{"text": text, "repr": repr(text)} for text in samples],
    }, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Frozen {len(samples)} repr vectors and one exhaustive scalar fingerprint before the shared repr helper.")


if __name__ == "__main__":
    main()
