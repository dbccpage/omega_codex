"""Offline regression suite for CAMP-01..CAMP-124 catalog, coverage, and verifier (100% stdlib).

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

STATS_DIR = Path(__file__).resolve().parent
DOCS_DIR = STATS_DIR.parent
CAMPAIGNS_DIR = DOCS_DIR / "campaigns"
TAXONOMY_DIR = DOCS_DIR / "manipulation_taxonomy"

if str(STATS_DIR) not in sys.path:
    sys.path.insert(0, str(STATS_DIR))

import verify_cogwar_estate as verifier  # noqa: E402


def _slice_campaign_sections(markdown_text: str) -> dict[str, str]:
    """Return mapping from CAMP-XX / CAMP-XXX id to its dedicated markdown section body."""
    pattern = re.compile(r"^## `(CAMP-\d{2,3})`.*$", re.MULTILINE)
    matches = list(pattern.finditer(markdown_text))
    sections: dict[str, str] = {}
    for idx, match in enumerate(matches):
        start = match.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(markdown_text)
        if idx + 1 == len(matches):
            hygiene_idx = markdown_text.find("## Claim Hygiene Summary", start)
            if hygiene_idx != -1:
                end = min(end, hygiene_idx)
        sections[match.group(1)] = markdown_text[start:end]
    return sections


class CampaignsCatalogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = json.loads((CAMPAIGNS_DIR / "campaigns_catalog.json").read_text(encoding="utf-8"))
        cls.campaigns = cls.catalog["campaigns"]
        cls.taxonomy = json.loads((TAXONOMY_DIR / "taxonomy_registry.json").read_text(encoding="utf-8"))
        cls.basis = json.loads((DOCS_DIR / "basis_registry.json").read_text(encoding="utf-8"))
        cls.defenses = json.loads(
            (DOCS_DIR / "cognitive_warfare_defense_registry.json").read_text(encoding="utf-8")
        )
        cls.sf86_schema = json.loads(
            (STATS_DIR / "sf86_cross_substrate_schema.json").read_text(encoding="utf-8")
        )

    def test_catalog_header_and_sequential_ids(self) -> None:
        self.assertEqual(self.catalog["schema_version"], "omega.campaigns_catalog.v1")
        self.assertEqual(self.catalog["authority_effect"], "None")
        self.assertEqual(self.catalog["legacy_redcell_count"], 3)
        self.assertEqual(self.catalog["expanded_campaign_count"], 124)
        self.assertEqual(len(self.campaigns), 124)
        self.assertEqual(
            [c["campaign_id"] for c in self.campaigns],
            [f"CAMP-{i:02d}" for i in range(1, 125)],
        )
        for camp in self.campaigns[24:]:
            num = int(camp["campaign_id"].split("-")[1])
            self.assertTrue(
                camp["file"].startswith(f"camp_{num:03d}_"),
                f"{camp['campaign_id']} file {camp['file']!r} missing numbered prefix",
            )
        for camp in self.campaigns:
            self.assertEqual(camp["authority_effect"], "None")

    def test_campaign_markdown_files_headings_and_markers(self) -> None:
        required_markers = (
            "AuthorityEffect",
            "PRIME_00",
            "## Claim Hygiene Summary",
            "What it supports",
            "What it does not support",
            "The narrowest defensible claim",
            "The next test needed",
        )
        md_cache: dict[str, str] = {}
        sections_cache: dict[str, dict[str, str]] = {}
        for camp in self.campaigns:
            fname = camp["file"]
            fpath = CAMPAIGNS_DIR / fname
            self.assertTrue(fpath.is_file(), f"Missing campaign markdown file: {fpath}")
            if fname not in md_cache:
                text = fpath.read_text(encoding="utf-8")
                md_cache[fname] = text
                sections_cache[fname] = _slice_campaign_sections(text)
            text = md_cache[fname]
            cid = camp["campaign_id"]
            self.assertIn(f"## `{cid}`", text)
            for marker in required_markers:
                self.assertIn(marker, text, f"{fname} missing marker {marker!r}")

            section = sections_cache[fname].get(cid, "")
            self.assertTrue(section, f"Missing sliced section for {cid} in {fname}")
            self.assertIn(camp["minimum_audit_rung"], section)
            for op in camp["operators"]:
                self.assertIn(op, section, f"{cid} section missing operator {op}")
            for d_id in camp["directorates"]:
                self.assertIn(d_id, section, f"{cid} section missing directorate {d_id}")
            for b_id in camp["bureaus"]:
                self.assertIn(b_id, section, f"{cid} section missing bureau {b_id}")

        for camp in self.campaigns[16:]:
            cid = camp["campaign_id"]
            section = sections_cache[camp["file"]][cid]
            for chan in camp["interaction_channels"]:
                self.assertIn(chan, section, f"{cid} section missing channel {chan}")
            for defense_uid in camp["defense_uids"]:
                self.assertIn(defense_uid, section, f"{cid} section missing defense {defense_uid}")
            for sub in camp["substrates"]:
                self.assertIn(sub, section, f"{cid} section missing substrate {sub}")
            for domain in camp["basis_domains"]:
                self.assertIn(domain, section, f"{cid} section missing basis domain {domain}")

    def test_full_coverage_across_124_and_within_slices(self) -> None:
        expected_dirs = {f"d{i:02d}" for i in range(1, 11)}
        expected_burs = {f"b{i:02d}" for i in range(1, 13)}
        expected_ops = {
            op["id"]
            for lvl in self.taxonomy["levels"]
            for op in lvl["operators"]
        }
        expected_subs = set(self.sf86_schema["properties"]["substrate_class"]["enum"])
        expected_channels_all = {"H2H", "C2H", "H2C", "C2C"}
        expected_channels_17_24 = {"H2H", "C2H", "H2C"}
        expected_defenses = {d["uid"] for d in self.defenses["defenses"]}
        expected_domains = {b["domain"] for b in self.basis["basis_registry"]}

        self.assertEqual(len(expected_ops), 14)
        self.assertEqual(len(expected_subs), 4)
        self.assertEqual(len(expected_defenses), 6)
        self.assertEqual(len(expected_domains), 27)

        for label, subset, exp_chans in (
            ("all_124", self.campaigns, expected_channels_all),
            ("slice_17_24", self.campaigns[16:24], expected_channels_17_24),
            ("slice_25_124", self.campaigns[24:], expected_channels_all),
        ):
            dirs = {d for c in subset for d in c["directorates"]}
            burs = {b for c in subset for b in c["bureaus"]}
            ops = {o for c in subset for o in c["operators"]}
            subs = {s for c in subset for s in c["substrates"]}
            chans = {ch for c in subset for ch in c.get("interaction_channels", [])}
            defs = {du for c in subset for du in c.get("defense_uids", [])}
            doms = {bd for c in subset for bd in c.get("basis_domains", [])}

            self.assertEqual(dirs, expected_dirs, f"{label} directorate mismatch")
            self.assertEqual(burs, expected_burs, f"{label} bureau mismatch")
            self.assertEqual(ops, expected_ops, f"{label} operator mismatch")
            self.assertEqual(subs, expected_subs, f"{label} substrate mismatch")
            self.assertEqual(chans, exp_chans, f"{label} channel mismatch")
            self.assertEqual(defs, expected_defenses, f"{label} defense_uid mismatch")
            self.assertEqual(doms, expected_domains, f"{label} basis_domain mismatch")

    def test_verify_cogwar_estate_passes(self) -> None:
        self.assertEqual(verifier.check_taxonomy_and_campaigns(), [])
        self.assertEqual(verifier.check_claim_hygiene(), [])
        self.assertEqual(verifier.main(), 0)

    def _run_temp_custody_case(
        self,
        dossier0_bytes: bytes,
        sf86_mirror_bytes: bytes,
        manifest_bytes: bytes,
    ) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            stats = tmp_root / "documentation/councils_and_sf86_stats"
            dossiers = tmp_root / "documentation/special_access_programs/ana_000_forms_council_members"
            sf86 = tmp_root / "documentation/sf86"
            stats.mkdir(parents=True)
            dossiers.mkdir(parents=True)
            sf86.mkdir(parents=True)

            lf_default = b"actor_id: test_actor\nstatus: clean\n"
            crlf_default = b"actor_id: test_actor\r\nstatus: clean\r\n"

            entries = []
            for idx in range(317):
                if idx == 0:
                    fname = "actor_000_v1.0.yaml"
                    payload = dossier0_bytes
                    ref_bytes = manifest_bytes
                elif idx == 1:
                    fname = "cc_test_v1.0.yaml"
                    payload = crlf_default
                    ref_bytes = lf_default
                else:
                    fname = f"actor_{idx:03d}_v1.0.yaml"
                    payload = crlf_default
                    ref_bytes = lf_default
                target = dossiers / fname
                target.write_bytes(payload)
                entries.append(
                    {
                        "path": f"documentation/special_access_programs/ana_000_forms_council_members/{fname}",
                        "byte_length": len(ref_bytes),
                        "sha256": hashlib.sha256(ref_bytes).hexdigest(),
                    }
                )
            (sf86 / "cc_test_v1.0.yaml").write_bytes(sf86_mirror_bytes)
            (stats / "dossier_custody_manifest.json").write_text(
                json.dumps(
                    {
                        "dossier_count": 317,
                        "quarantined_offense_files_imported": 0,
                        "entries": entries,
                    }
                ),
                encoding="utf-8",
            )
            with (
                mock.patch.object(verifier, "REPO_ROOT", tmp_root),
                mock.patch.object(verifier, "STATS_DIR", stats),
                mock.patch.object(verifier, "DOSSIERS_DIR", dossiers),
                mock.patch.object(verifier, "SF86_DIR", sf86),
            ):
                return verifier.check_sf86_custody()

    def test_negative_control_crlf_custody_rejects_corrupted_buffer(self) -> None:
        lf_clean = b"actor_id: test_actor\nstatus: clean\n"
        crlf_clean = b"actor_id: test_actor\r\nstatus: clean\r\n"

        with self.subTest("benign_crlf_and_mirror_control"):
            errs = self._run_temp_custody_case(crlf_clean, crlf_clean, lf_clean)
            self.assertEqual(errs, [])

        tamper_cases = [
            ("length_changing_tamper", b"actor_id: test_actor\r\nstatus: TAMPER\r\n", crlf_clean, "actor_000_v1.0.yaml"),
            ("same_length_1_byte_lf_tamper", b"actor_id: test_actor\nstatus: clEan\n", crlf_clean, "actor_000_v1.0.yaml"),
            ("same_length_1_byte_crlf_tamper", b"actor_id: test_actor\r\nstatus: clEan\r\n", crlf_clean, "actor_000_v1.0.yaml"),
            ("double_cr_crlf_corruption", b"actor_id: test_actor\r\r\nstatus: clean\r\r\n", crlf_clean, "actor_000_v1.0.yaml"),
            ("bare_cr_corruption", b"actor_id: test_actor\rstatus: clean\r", crlf_clean, "actor_000_v1.0.yaml"),
            (
                "sf86_vs_ana000_same_length_1_byte_mirror_tamper",
                crlf_clean,
                b"actor_id: test_actor\r\nstatus: clEan\r\n",
                "Byte mismatch between cc_test_v1.0.yaml and ana_000/cc_test_v1.0.yaml",
            ),
        ]
        for label, dossier0_bytes, mirror_bytes, expected_token in tamper_cases:
            with self.subTest(label=label):
                errs = self._run_temp_custody_case(dossier0_bytes, mirror_bytes, lf_clean)
                self.assertEqual(len(errs), 1, f"{label} expected 1 error, got: {errs}")
                self.assertIn(expected_token, errs[0])

    def _run_temp_taxonomy_case(
        self,
        mutate_catalog_fn,
        mutate_md_fn=None,
    ) -> list[str]:
        mutated = json.loads(json.dumps(self.catalog))
        mutate_catalog_fn(mutated)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_campaigns = Path(tmp) / "campaigns"
            tmp_campaigns.mkdir(parents=True)
            for md_file in CAMPAIGNS_DIR.glob("*.md"):
                content = md_file.read_text(encoding="utf-8")
                if mutate_md_fn is not None:
                    content = mutate_md_fn(md_file.name, content)
                (tmp_campaigns / md_file.name).write_text(content, encoding="utf-8")
            (tmp_campaigns / "campaigns_catalog.json").write_text(
                json.dumps(mutated), encoding="utf-8"
            )
            with mock.patch.object(verifier, "CAMPAIGNS_DIR", tmp_campaigns):
                return verifier.check_taxonomy_and_campaigns()

    def test_negative_control_taxonomy_rejects_missing_campaign_or_unknown_operator(self) -> None:
        def _strip_news_domain(cat: dict) -> None:
            for c in cat["campaigns"]:
                if "basis_domains" in c:
                    c["basis_domains"] = [d for d in c["basis_domains"] if d != "news"] or ["government"]

        cases = [
            (
                "unknown_operator",
                lambda cat: cat["campaigns"][-1].__setitem__("operators", ["O_nonexistent"]),
                None,
                "O_nonexistent",
            ),
            (
                "missing_campaign_camp_124_removed",
                lambda cat: cat["campaigns"].pop(),
                None,
                "Expected 124 defensive campaigns",
            ),
            (
                "missing_heading_in_markdown",
                lambda _cat: None,
                lambda fname, txt: txt.replace("## `CAMP-24`", "## `CAMP-XX`")
                if fname == "06_h2c_and_cross_channel_apparatus_defense_campaigns.md"
                else txt,
                "heading '## `CAMP-24`' missing",
            ),
            (
                "duplicate_campaign_id",
                lambda cat: cat["campaigns"][-1].__setitem__("campaign_id", "CAMP-123"),
                None,
                "Campaign ID sequence mismatch",
            ),
            (
                "missing_basis_domain",
                _strip_news_domain,
                None,
                "Basis domain coverage incomplete",
            ),
            (
                "unknown_defense_uid",
                lambda cat: cat["campaigns"][-1].__setitem__(
                    "defense_uids", ["defense:nonexistent_gate"]
                ),
                None,
                "defense:nonexistent_gate",
            ),
            (
                "invalid_interaction_channel",
                lambda cat: cat["campaigns"][-1].__setitem__(
                    "interaction_channels", ["H2H", "C2H", "H2C", "M2M"]
                ),
                None,
                "invalid interaction_channels",
            ),
        ]
        for label, cat_mutator, md_mutator, expected_substr in cases:
            with self.subTest(label=label):
                errs = self._run_temp_taxonomy_case(cat_mutator, md_mutator)
                self.assertTrue(
                    any(expected_substr in e for e in errs),
                    f"{label}: expected {expected_substr!r} in errors, got: {errs}",
                )


if __name__ == "__main__":
    unittest.main()
