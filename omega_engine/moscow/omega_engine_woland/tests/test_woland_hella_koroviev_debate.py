"""Candidate YAML and caller danger flags cannot activate Hella learned vetoes."""

import pytest
import yaml

from omega_engine_woland.domain.debate.hella import HellaDebateRole, HellaObjectionV1
from omega_engine_woland.domain.debate.koroviev import KorovievDebateRole, KorovievProsecutionV1
from omega_engine_woland.domain.evidence import CritiqueStatus


@pytest.fixture
def specs(tmp_path):
    directory = tmp_path / "specs"
    directory.mkdir()
    (directory / "fixture.yaml").write_text(
        yaml.safe_dump(
            {
                "schema_version": "omega.immune.antibody-spec.v1",
                "antibody_id": "candidate-guard",
                "canonical_name": "Candidate diagnostic",
                "failure_class": "fixture_guard",
                "target_pattern": "HOSTILE",
                "pharmacy_status": "candidate",
                "authority_effect": "None",
                "governing_invariants": [],
                "adversarial_mutation_fixture": "HOSTILE",
                "repaired_invariant_fixture": "clean",
                "severity": "P1",
            }
        ),
        encoding="utf-8",
    )
    return directory


class TestHellaDebateRole:
    def test_candidate_metadata_is_not_loaded_as_admitted(self, specs):
        assert HellaDebateRole(specs_dir=specs).load_admitted_specs() == ()

    @pytest.mark.parametrize(
        "danger,context",
        [
            (True, None),
            (False, {"danger_signal": True}),
            (False, {"adversarial_zero_claim": True}),
            (False, {"open_defect_count": 10}),
        ],
    )
    def test_model_and_caller_danger_bits_cannot_block_candidate_specs(
        self, specs, danger, context
    ):
        objection = HellaDebateRole(specs_dir=specs).evaluate_candidate_patch(
            "candidate-fixture",
            b"HOSTILE",
            host_danger_signal=danger,
            carrier_context=context,
        )
        assert isinstance(objection, HellaObjectionV1)
        assert objection.blocking is False
        assert objection.danger_signal_present is False
        assert objection.cause_of_death == ""
        assert objection.structured_critique.blocking is False

    def test_bare_admitted_yaml_label_cannot_block(self, specs):
        path = specs / "fixture.yaml"
        data = yaml.safe_load(path.read_bytes())
        data["pharmacy_status"] = "admitted"
        path.write_text(yaml.safe_dump(data), encoding="utf-8")
        objection = HellaDebateRole(specs_dir=specs).evaluate_candidate_patch(
            "candidate-fixture",
            "HOSTILE",
            host_danger_signal=True,
        )
        assert objection.blocking is False

    def test_empty_spec_directory_does_not_claim_clearance(self, tmp_path):
        objection = HellaDebateRole(specs_dir=tmp_path).evaluate_candidate_patch(
            "candidate-fixture", "clean"
        )
        assert objection.blocking is False
        assert "Passed" not in objection.statement
        assert "NOT_MEASURED" in objection.statement

    def test_malformed_candidate_yaml_is_diagnostic_not_a_learned_veto(self, specs):
        (specs / "fixture.yaml").write_text("[unclosed", encoding="utf-8")
        objection = HellaDebateRole(specs_dir=specs).evaluate_candidate_patch(
            "candidate-fixture",
            "HOSTILE",
            host_danger_signal=True,
        )
        assert objection.blocking is False
        assert "diagnostic" in objection.statement.lower()


class TestKorovievDebateRole:
    """Verifies Koroviev's structural critic role prosecuting diffs with OEWAS anti-skill AST checkers."""

    @pytest.fixture
    def koroviev(self) -> KorovievDebateRole:
        return KorovievDebateRole()

    def test_koroviev_blocks_bare_except_and_swallowed_exception(
        self, koroviev: KorovievDebateRole
    ) -> None:
        diff_bare_except = (
            "def compute_gauge():\n"
            "    try:\n"
            "        x = 1 / 0\n"
            "    except:\n"
            "        pass\n"
            "    return None\n"
        )

        prosecution = koroviev.prosecute_candidate_diff(
            candidate_id="cand_bare_except_001",
            candidate_diff_or_code=diff_bare_except,
        )

        assert isinstance(prosecution, KorovievProsecutionV1)
        assert prosecution.blocking is True
        assert prosecution.passed_to_old_man is False
        assert (
            "ANTI-BARE-EXCEPT" in prosecution.cause_of_death
            or "ANTI-SWALLOWED-EXCEPTION" in prosecution.cause_of_death
        )
        assert "Koroviev Prosecution Kill" in prosecution.statement
        assert prosecution.structured_critique.status is CritiqueStatus.STRUCTURED
        assert prosecution.structured_critique.blocking is True

    def test_koroviev_blocks_mutable_default_argument(self, koroviev: KorovievDebateRole) -> None:
        diff_mutable_default = (
            "def accumulate_cycles(cycle, accumulator=[]):\n"
            "    accumulator.append(cycle)\n"
            "    return accumulator\n"
        )

        prosecution = koroviev.prosecute_candidate_diff(
            candidate_id="cand_mutable_default_001",
            candidate_diff_or_code=diff_mutable_default,
        )

        assert prosecution.blocking is True
        assert prosecution.passed_to_old_man is False
        assert prosecution.cause_of_death == "KILLED_BY_KOROVIEV: ANTI-MUTABLE-DEFAULT"
        assert "line 1" in prosecution.statement

    def test_koroviev_blocks_uncontracted_io_eval(self, koroviev: KorovievDebateRole) -> None:
        diff_eval = "def evaluate_polynomial(expr: str):\n    return eval(expr)\n"

        prosecution = koroviev.prosecute_candidate_diff(
            candidate_id="cand_eval_001",
            candidate_diff_or_code=diff_eval,
        )

        assert prosecution.blocking is True
        assert prosecution.passed_to_old_man is False
        assert "ANTI-UNCONTRACTED-IO" in prosecution.cause_of_death

    def test_koroviev_clears_clean_candidate_and_passes_to_old_man(
        self, koroviev: KorovievDebateRole
    ) -> None:
        clean_diff = (
            "from fractions import Fraction\n"
            "def accumulate_cycles(cycle: Fraction, accumulator: list[Fraction] | None = None) -> list[Fraction]:\n"
            "    acc = list(accumulator) if accumulator is not None else []\n"
            "    acc.append(cycle)\n"
            "    return acc\n"
        )

        prosecution = koroviev.prosecute_candidate_diff(
            candidate_id="cand_clean_001",
            candidate_diff_or_code=clean_diff,
        )

        assert prosecution.blocking is False
        assert prosecution.passed_to_old_man is True
        assert prosecution.cause_of_death == ""
        assert "Koroviev Prosecution Passed" in prosecution.statement
        assert "Passed to Old Man" in prosecution.statement
        assert prosecution.structured_critique.blocking is False
