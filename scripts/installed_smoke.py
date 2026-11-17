"""Run with a wheel-installed virtualenv Python using -I, outside the checkout."""

from pathlib import Path
import json
import sqlite3
import sys

import normal_forms
from normal_forms.catalog import check_catalog, _contract_paths
from normal_forms.contract_paths import CONTRACTS_DIR
from normal_forms.schema_sql import install_schema


def main():
    assert sys.prefix != sys.base_prefix, "Use a separate virtualenv to verify the installed wheel."
    assert Path(normal_forms.__file__).resolve().is_relative_to(Path(sys.prefix).resolve()), normal_forms.__file__
    assert CONTRACTS_DIR.is_relative_to(Path(normal_forms.__file__).resolve().parent)
    assert len(_contract_paths(CONTRACTS_DIR)) == 112
    assert check_catalog() == []
    for fixture in (CONTRACTS_DIR / "data").glob("*.json"):
        json.loads(fixture.read_text(encoding="utf-8"))
    assert (CONTRACTS_DIR / "data" / "cdc_events.json").is_file()
    with sqlite3.connect(":memory:") as conn:
        install_schema(conn)
        assert conn.execute("SELECT count(*) FROM sqlite_master WHERE type='table'").fetchone()[0] > 0
    print("Installed wheel: 112 contracts, fixtures, and SQL schema passed.")


if __name__ == "__main__":
    main()
