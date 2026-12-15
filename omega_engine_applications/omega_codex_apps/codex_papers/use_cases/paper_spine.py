"""Application adapter for the identical, standalone paper-template implementation."""
from __future__ import annotations

import argparse
import importlib
import json
import sys
from pathlib import Path


def implementation():
    return importlib.import_module("omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.paper_spine_impl")


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv and argv[0] == "review-summary":
        from ..domain.models.paper_typing import ClaimReview, TypedClaim, review_summary
        parser = argparse.ArgumentParser(description="Summarize content-bound reviews over a declared claim inventory")
        parser.add_argument("--claims", required=True, type=Path)
        parser.add_argument("--reviews", required=True, type=Path)
        parser.add_argument("--output", type=Path)
        args = parser.parse_args(argv[1:])
        # The content hash is recomputed, never trusted from imported data.
        claims = tuple(TypedClaim.model_validate({k: v for k, v in row.items() if k != "content_sha256"})
                       for row in json.loads(args.claims.read_text(encoding="utf-8")))
        reviews = tuple(ClaimReview.model_validate(row) for row in json.loads(args.reviews.read_text(encoding="utf-8")))
        result = json.dumps(review_summary(claims, reviews), indent=2) + "\n"
        if args.output:
            args.output.write_text(result, encoding="utf-8")
        print(result, end="")
        return 0
    try:
        module = implementation()
    except ModuleNotFoundError as error:
        if error.name != "omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.paper_spine_impl":
            raise
        print("SPINE_IMPLEMENTATION_ABSENT")
        return 2
    return module.main(argv)


if __name__ == "__main__":
    raise SystemExit(main())
