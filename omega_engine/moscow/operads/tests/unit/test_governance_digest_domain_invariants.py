"""Unit tests certifying domain invariants, defensive immutability, and structural contracts.

Tests P2 gaps 1-4 for the governance_digest domain models:
- Gap 1: Evidence pins requirement on RepairSpec
- Gap 2: Defensive immutability on all frozen collection fields
- Gap 3: Target snapshot conflict rejection on CorpusSnapshot
- Gap 4: Structural invariants on EditLocator, Proposal, and ApplyOutcome
"""

from __future__ import annotations

import unittest

from omega_engine.moscow.operads.application.governance_digest.textops import sha256_text
from omega_engine.moscow.operads.domain.governance_digest import (
    ApplyOutcome,
    CorpusSnapshot,
    EditLocator,
    Finding,
    GovernanceCorpus,
    IndexedFile,
    PatternDoc,
    PatternDocument,
    Proposal,
    RepairSpec,
    TextDoc,
    TextDocument,
)


class GovernanceDigestDomainInvariantTests(unittest.TestCase):
    def setUp(self) -> None:
        self.valid_hash = sha256_text("content")
        self.alt_hash = sha256_text("alternative content")
        self.locator_replace = EditLocator("replace", old_text="old")
        self.locator_insert = EditLocator("insert_before", anchor_text="anchor")

    # -------------------------------------------------------------------------
    # Gap 1: Evidence pins on RepairSpec
    # -------------------------------------------------------------------------
    def test_repair_spec_requires_pins_matching_declared_pattern_ids(self) -> None:
        # Declares pattern_ids=("p",) but pattern_sha256=() -> must reject
        with self.assertRaises(ValueError) as ctx:
            RepairSpec(
                repair_id="rep-1",
                edit_kind="cite_pattern",
                target_path=".agents/rules/test.md",
                target_section="Section",
                pattern_ids=("p",),
                locator=self.locator_insert,
                replacement_text="new",
                pre_fingerprint=self.valid_hash,
                post_fingerprint=self.valid_hash,
                pattern_sha256=(),
            )
        self.assertIn("pattern_sha256 keys", str(ctx.exception))

    def test_repair_spec_rejects_extra_pins_not_in_pattern_ids(self) -> None:
        with self.assertRaises(ValueError) as ctx:
            RepairSpec(
                repair_id="rep-1",
                edit_kind="cite_pattern",
                target_path=".agents/rules/test.md",
                target_section="Section",
                pattern_ids=("p",),
                locator=self.locator_insert,
                replacement_text="new",
                pre_fingerprint=self.valid_hash,
                post_fingerprint=self.valid_hash,
                pattern_sha256=(("p", self.valid_hash), ("extra", self.valid_hash)),
            )
        self.assertIn("pattern_sha256 keys", str(ctx.exception))

    def test_repair_spec_rejects_duplicate_pins(self) -> None:
        with self.assertRaises(ValueError) as ctx:
            RepairSpec(
                repair_id="rep-1",
                edit_kind="cite_pattern",
                target_path=".agents/rules/test.md",
                target_section="Section",
                pattern_ids=("p",),
                locator=self.locator_insert,
                replacement_text="new",
                pre_fingerprint=self.valid_hash,
                post_fingerprint=self.valid_hash,
                pattern_sha256=(("p", self.valid_hash), ("p", self.alt_hash)),
            )
        self.assertIn("Duplicate pattern_id in pattern_sha256", str(ctx.exception))

    def test_repair_spec_accepts_exact_pin_match(self) -> None:
        spec = RepairSpec(
            repair_id="rep-1",
            edit_kind="cite_pattern",
            target_path=".agents/rules/test.md",
            target_section="Section",
            pattern_ids=("p1", "p2"),
            locator=self.locator_insert,
            replacement_text="new",
            pre_fingerprint=self.valid_hash,
            post_fingerprint=self.valid_hash,
            pattern_sha256=(("p1", self.valid_hash), ("p2", self.alt_hash)),
        )
        self.assertEqual(len(spec.pattern_sha256), 2)
        self.assertEqual(spec.pattern_ids, ("p1", "p2"))

    # -------------------------------------------------------------------------
    # Gap 2: Defensive immutability on collection fields
    # -------------------------------------------------------------------------
    def test_corpus_snapshot_defensively_copies_rules_list(self) -> None:
        doc = TextDocument("rules", ".agents/rules/r.md", self.valid_hash, "text")
        mutable_rules = [doc]
        corpus = CorpusSnapshot(rules=mutable_rules)
        mutable_rules.clear()
        self.assertEqual(len(corpus.rules), 1)
        self.assertIsInstance(corpus.rules, tuple)
        self.assertEqual(corpus.rules[0], doc)

    def test_repair_spec_defensively_copies_collections(self) -> None:
        p_ids = ["p1", "p2"]
        pins = [("p1", self.valid_hash), ("p2", self.alt_hash)]
        spec = RepairSpec(
            repair_id="rep-1",
            edit_kind="cite_pattern",
            target_path=".agents/rules/test.md",
            target_section="Section",
            pattern_ids=p_ids,
            locator=self.locator_insert,
            replacement_text="new",
            pre_fingerprint=self.valid_hash,
            post_fingerprint=self.valid_hash,
            pattern_sha256=pins,
        )
        p_ids.clear()
        pins.clear()
        self.assertEqual(len(spec.pattern_ids), 2)
        self.assertEqual(len(spec.pattern_sha256), 2)

    def test_proposal_defensively_copies_collections(self) -> None:
        ev_list = ["ev1", "ev2"]
        p_list = ["p1"]
        prop = Proposal(
            proposal_id="prop-1",
            repair_id="rep-1",
            target_path=".agents/rules/test.md",
            target_section="Section",
            edit_kind="cite_pattern",
            expected_target_hash=self.valid_hash,
            replacement_text="new",
            evidence_ids=ev_list,
            locator=self.locator_insert,
            pattern_ids=p_list,
        )
        ev_list.clear()
        p_list.clear()
        self.assertEqual(len(prop.evidence_ids), 2)
        self.assertEqual(len(prop.pattern_ids), 1)

    def test_finding_defensively_copies_collections(self) -> None:
        paths = ["path1", "path2"]
        evidence = [("key", "val")]
        finding = Finding(
            finding_id="f-1",
            disposition="test",
            corpus="rules",
            source_paths=paths,
            target_path="target",
            target_section="section",
            reason="reason",
            evidence=evidence,
        )
        paths.clear()
        evidence.clear()
        self.assertEqual(len(finding.source_paths), 2)
        self.assertEqual(len(finding.evidence), 1)

    def test_apply_outcome_defensively_copies_mirrors(self) -> None:
        mirrors = [(".claude", "copied")]
        outcome = ApplyOutcome(
            proposal_id="prop-1",
            status="applied",
            reason="wrote_once",
            before_hash=self.valid_hash,
            after_hash=self.alt_hash,
            mirrors=mirrors,
        )
        mirrors.clear()
        self.assertEqual(len(outcome.mirrors), 1)
        self.assertEqual(outcome.mirrors[0], (".claude", "copied"))

    # -------------------------------------------------------------------------
    # Gap 3: Conflicting target snapshots rejection on CorpusSnapshot
    # -------------------------------------------------------------------------
    def test_corpus_snapshot_rejects_conflicting_target_snapshots(self) -> None:
        doc1 = TextDocument("rules", ".agents/rules/same.md", self.valid_hash, "version 1")
        doc2 = TextDocument("rules", ".agents/rules/same.md", self.alt_hash, "version 2")
        with self.assertRaises(ValueError) as ctx:
            CorpusSnapshot(rules=(doc1, doc2))
        self.assertIn("Conflicting target snapshots for '.agents/rules/same.md'", str(ctx.exception))

    def test_corpus_snapshot_accepts_identical_target_snapshots(self) -> None:
        doc1 = TextDocument("rules", ".agents/rules/same.md", self.valid_hash, "identical")
        doc2 = TextDocument("rules", ".agents/rules/same.md", self.valid_hash, "identical")
        corpus = CorpusSnapshot(rules=(doc1, doc2))
        self.assertEqual(len(corpus.rules), 2)

    def test_corpus_snapshot_preserves_duplicate_pattern_observations(self) -> None:
        p1 = PatternDocument(
            relative_path=".agents/patterns/AP_A.md",
            sha256=self.valid_hash,
            pattern_id="AP_A",
            name="name",
            category="anti_pattern",
            language="python",
            dual_pattern="HP_A",
            frontmatter_keys=("pattern_id",),
            detection_text="detect",
        )
        p2 = PatternDocument(
            relative_path=".agents/patterns/AP_A_duplicate.md",
            sha256=self.alt_hash,
            pattern_id="AP_A",
            name="name2",
            category="anti_pattern",
            language="python",
            dual_pattern="HP_A",
            frontmatter_keys=("pattern_id",),
            detection_text="detect2",
        )
        corpus = CorpusSnapshot(patterns=(p1, p2))
        self.assertEqual(len(corpus.patterns), 2)

    # -------------------------------------------------------------------------
    # Gap 4: Structural invariants on EditLocator, Proposal, ApplyOutcome
    # -------------------------------------------------------------------------
    def test_edit_locator_rejects_replace_without_old_text(self) -> None:
        with self.assertRaises(ValueError) as ctx:
            EditLocator("replace")
        self.assertIn("mode 'replace' requires non-empty old_text", str(ctx.exception))

    def test_edit_locator_rejects_insert_without_anchor(self) -> None:
        with self.assertRaises(ValueError) as ctx:
            EditLocator("insert_before")
        self.assertIn("mode 'insert_before' requires non-empty anchor_text", str(ctx.exception))

        with self.assertRaises(ValueError) as ctx:
            EditLocator("insert_after")
        self.assertIn("mode 'insert_after' requires non-empty anchor_text", str(ctx.exception))

    def test_edit_locator_rejects_unknown_mode(self) -> None:
        with self.assertRaises(ValueError) as ctx:
            EditLocator("delete_everything", old_text="x")
        self.assertIn("Invalid locator mode", str(ctx.exception))

    def test_proposal_rejects_invalid_digest_syntax(self) -> None:
        with self.assertRaises(ValueError) as ctx:
            Proposal(
                proposal_id="prop-1",
                repair_id="rep-1",
                target_path=".agents/rules/test.md",
                target_section="Section",
                edit_kind="cite_pattern",
                expected_target_hash="not-a-sha256",
                replacement_text="new",
                evidence_ids=(),
                locator=self.locator_insert,
                pattern_ids=(),
            )
        self.assertIn("must be a valid 64-character hex SHA-256 digest", str(ctx.exception))

    def test_apply_outcome_rejects_applied_with_failed_mirror(self) -> None:
        with self.assertRaises(ValueError) as ctx:
            ApplyOutcome(
                proposal_id="prop-1",
                status="applied",
                reason="wrote_once",
                before_hash=self.valid_hash,
                after_hash=self.alt_hash,
                mirrors=((".claude", "failed"),),
            )
        self.assertIn("status 'applied' cannot contain failed mirror outcomes", str(ctx.exception))

    def test_apply_outcome_rejects_partial_without_failed_mirror(self) -> None:
        with self.assertRaises(ValueError) as ctx:
            ApplyOutcome(
                proposal_id="prop-1",
                status="partial",
                reason="wrote_once",
                before_hash=self.valid_hash,
                after_hash=self.alt_hash,
                mirrors=((".claude", "copied"),),
            )
        self.assertIn("status 'partial' requires at least one failed mirror outcome", str(ctx.exception))

    def test_apply_outcome_rejects_invalid_digest(self) -> None:
        with self.assertRaises(ValueError) as ctx:
            ApplyOutcome(
                proposal_id="prop-1",
                status="failed",
                reason="stale",
                before_hash="bad-hash",
                after_hash=self.alt_hash,
            )
        self.assertIn("before_hash must be empty or a valid", str(ctx.exception))

    # -------------------------------------------------------------------------
    # Facade and Alias parity
    # -------------------------------------------------------------------------
    def test_facade_and_alias_parity(self) -> None:
        self.assertIs(TextDoc, TextDocument)
        self.assertIs(PatternDoc, PatternDocument)
        self.assertIs(GovernanceCorpus, CorpusSnapshot)


if __name__ == "__main__":
    unittest.main()
