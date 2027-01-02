"""Capture the current council catalog without rewriting pre-native evidence."""

from __future__ import annotations

import argparse
import hashlib
import json
import tempfile
from pathlib import Path

import yaml

from omega_engine_woland.profile.profile_loader import load_woland_council_profile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", default="python_council_catalog_v2.json")
    args = parser.parse_args()
    root = next(p for p in Path(__file__).resolve().parents if (p / ".git").exists())
    crate = root / "omega_engine/crates_rs/omega_woland"
    if args.output in {"python_council_v1.json", "python_council_before_native_v1.json"}:
        parser.error("historical council fixtures are immutable; select a new output version")
    canonical = root / "omega_engine_woland/the_master_and_margarita"
    if not canonical.is_dir():
        canonical = root / "omega_engine_governance/the_master_and_margarita"
    retinue = (canonical / "wolands_retinue.yaml").read_text(encoding="utf-8")
    scenes = (canonical / "scenes.yaml").read_text(encoding="utf-8")
    minimal_scenes = yaml.safe_dump({"scenes": [{"id": f"scene_{i}"} for i in range(10)]})
    runs = [(retinue, scenes)]
    for role in ["propose", "critic", "gatekeeper", "scheduler", "filter", "ledger"]:
        runs.append(
            (
                yaml.safe_dump(
                    {
                        "characters": [
                            {"name": "Extra", "role": role, "cognitive_operator": "bounded"}
                        ]
                    }
                ),
                minimal_scenes,
            )
        )
    runs += [
        (yaml.safe_dump({"characters": chars}), minimal_scenes)
        for chars in [
            [{"name": "Intern", "role": "audit"}],
            [{"name": "Extra", "role": "propose"}, {"name": "Extra", "role": "critic"}],
            [{"name": " Extra Name ", "pipeline_acts": ["act_retinue_generate"]}],
            [{"name": "é e\u0301", "role": "critic"}],
            [],
            [{"role": "critic"}],
            [{"name": "   "}],
            [False],
            [{"name": "A-B"}, {"name": "A B"}],
        ]
    ]
    runs += [
        (yaml.safe_dump({"characters": [{"name": "Extra"}]}), content)
        for content in [
            "scenes: []\n",
            "scenes: null\n",
            yaml.safe_dump({"scenes": [{"id": "same"}] * 10}),
            yaml.safe_dump({"scenes": [{"id": " x "}] * 10}),
        ]
    ]
    runs += [("characters: []\ncharacters: []\n", minimal_scenes), ("[]\n", minimal_scenes)]
    vectors = []
    for retinue_text, scenes_text in runs:
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            (directory / "wolands_retinue.yaml").write_text(retinue_text, encoding="utf-8")
            (directory / "scenes.yaml").write_text(scenes_text, encoding="utf-8")
            try:
                assembled = load_woland_council_profile(directory)
                expected = {"ok": [v.to_dict() for v in assembled]}
            except (ValueError, TypeError, yaml.YAMLError) as exc:
                expected = {"error": {"type": type(exc).__name__, "message": str(exc)}}
        vectors.append({"retinue": retinue_text, "scenes": scenes_text, "expected": expected})
    path = crate / "tests/fixtures" / args.output
    path.write_text(
        json.dumps(
            {"freeze": "canonical-catalog-v2", "vectors": vectors}, ensure_ascii=False, indent=2
        )
        + "\n",
        encoding="utf-8",
    )
    print(
        f"Frozen {len(vectors)} council assemblies; sha256={hashlib.sha256(path.read_bytes()).hexdigest()}"
    )


if __name__ == "__main__":
    main()
