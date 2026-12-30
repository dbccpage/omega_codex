"""Write or check src/tower/nonprintable.rs from Python's str.isprintable.

    python3 src/normal_forms/tests/data/nonprintable_table.py [--check]

The table depends on the Unicode version of the Python that runs this script.
"""

import sys
import unicodedata
from pathlib import Path

TARGET = Path(__file__).resolve().parents[2] / "src/tower/nonprintable.rs"


def ranges() -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    for code in range(sys.maxunicode + 1):
        if chr(code).isprintable():
            continue
        if out and out[-1][1] == code - 1:
            out[-1] = (out[-1][0], code)
        else:
            out.append((code, code))
    return out


def render() -> str:
    table = ranges()
    body = "".join(f"    (0x{low:x}, 0x{high:x}),\n" for low, high in table)
    return (
        "//! Code points for which Python's `str.isprintable` is false, as inclusive\n"
        f"//! ranges, for Unicode {unicodedata.unidata_version}. Written by\n"
        "//! `tests/data/nonprintable_table.py`; do not edit by hand.\n"
        "//!\n"
        "//! AuthorityEffect: None.\n\n"
        f"pub(super) const NON_PRINTABLE: [(u32, u32); {len(table)}] = [\n{body}];\n"
    )


def main() -> int:
    new = render()
    if "--check" in sys.argv:
        same = TARGET.read_text(encoding="utf-8") == new
        print("match" if same else "differs")
        return not same
    TARGET.write_text(new, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
