"""Council actor corpus CLI composition root.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import Sequence

from omega_engine_governance.domain.actor_corpus.basis_corpus_wave import (
    FOUR_E_CLAIMS,
    assert_unique_uids,
    coverage_report,
    domain_coverage,
    four_e_claim_names,
)
from omega_engine_governance.infrastructure.actor_corpus.basis_corpus_wave import (
    iter_jsonl_objects,
    wave_paths,
)
from omega_engine_governance.use_cases.actor_corpus.basis_corpus_wave import (
    load_wave_records,
)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Parse the DEV 4E/life-domain JSONL wave (AuthorityEffect None)."
    )
    parser.add_argument(
        "--report-file",
        help="Write the coverage report to this path as well as stdout.",
    )
    args = parser.parse_args(argv)
    paths = wave_paths()
    missing = [str(path) for path in paths if not path.is_file()]
    if missing:
        sys.stderr.write("missing JSONL files:\n")
        for name in missing:
            sys.stderr.write(f"  {name}\n")
        return 2
    records = load_wave_records(paths, read_records=iter_jsonl_objects)
    assert_unique_uids(records)
    coverage = domain_coverage(records)
    missing_domains = [d for d, n in coverage.items() if n < 1]
    if missing_domains:
        sys.stderr.write("missing domains: " + ", ".join(missing_domains) + "\n")
        return 3
    claims = four_e_claim_names(records)
    if claims != FOUR_E_CLAIMS:
        sys.stderr.write(
            "4E claims incomplete: " + ", ".join(sorted(FOUR_E_CLAIMS - claims)) + "\n"
        )
        return 4
    report = coverage_report(records)
    sys.stdout.write(report)
    if args.report_file:
        Path(args.report_file).write_text(report, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
