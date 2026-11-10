"""
Tests for purdue_001_crystal.py — 100% coverage target.

Run:  pytest test_purdue_001_crystal.py -v --cov=purdue_001_crystal --cov-report=term-missing
"""

import os
from unittest.mock import patch

import pytest
from purdue_001_crystal import (
    CONFIG,
    CellularState,
    MolecularState,
    ReportGenerator,
    SOTModels,
    TissueState,
    _l1_norm,
    compute_obstructions,
    main,
)

# ─────────────────────────────────────────────────────────────────────────────
#  Dataclass construction
# ─────────────────────────────────────────────────────────────────────────────

class TestStateDataclasses:
    def test_molecular_state_fields(self):
        s = MolecularState(age_concentration=5.0, crosslink_density=1.1)
        assert s.age_concentration == 5.0
        assert s.crosslink_density == 1.1

    def test_cellular_state_fields(self):
        s = CellularState(proliferation_rate=0.4, migration_velocity=0.5, atp_output=0.6)
        assert s.proliferation_rate == 0.4
        assert s.migration_velocity == 0.5
        assert s.atp_output == 0.6

    def test_tissue_state_fields(self):
        s = TissueState(stiffness=0.85, modulus=0.9, failure_strain=0.7)
        assert s.stiffness == 0.85
        assert s.modulus == 0.9
        assert s.failure_strain == 0.7


# ─────────────────────────────────────────────────────────────────────────────
#  Sigmoid response
# ─────────────────────────────────────────────────────────────────────────────

class TestSigmoidResponse:
    def test_midpoint_returns_halfway(self):
        """At x = x0, inhibition should be 50% of (y_max - y_min)."""
        result = SOTModels._sigmoid_response(x=3.0, x0=3.0, k=2.0, y_min=0.0, y_max=1.0)
        assert result == pytest.approx(0.5, abs=1e-6)

    def test_low_x_returns_near_max(self):
        result = SOTModels._sigmoid_response(x=0.0, x0=3.0, k=2.0, y_min=0.0, y_max=1.0)
        assert result > 0.95

    def test_high_x_returns_near_min(self):
        result = SOTModels._sigmoid_response(x=10.0, x0=3.0, k=2.0, y_min=0.0, y_max=1.0)
        assert result < 0.05

    def test_overflow_returns_y_min(self):
        """Extreme negative x with large k → huge positive exponent → OverflowError → y_min."""
        result = SOTModels._sigmoid_response(x=-1000.0, x0=0.0, k=1000.0, y_min=0.3, y_max=1.0)
        assert result == pytest.approx(0.3)

    def test_custom_y_max(self):
        result = SOTModels._sigmoid_response(x=3.0, x0=3.0, k=2.0, y_min=0.2, y_max=0.8)
        assert result == pytest.approx(0.5, abs=1e-6)


# ─────────────────────────────────────────────────────────────────────────────
#  s_XL ansatz
# ─────────────────────────────────────────────────────────────────────────────

class TestXLAnsatz:
    def test_predict_molecular_crosslink_scales_with_age(self):
        mol = SOTModels.s_XL_predict_molecular(5.0)
        expected_xl = CONFIG["healthy_baseline"]["molecular"]["crosslink_density"] + 5.0 * 0.5
        assert mol.crosslink_density == pytest.approx(expected_xl)
        assert mol.age_concentration == 5.0

    def test_predict_molecular_zero_age(self):
        mol = SOTModels.s_XL_predict_molecular(0.0)
        assert mol.crosslink_density == CONFIG["healthy_baseline"]["molecular"]["crosslink_density"]

    def test_R_mol_to_cell_xl_returns_healthy(self):
        mol = MolecularState(age_concentration=99.0, crosslink_density=99.0)
        cell = SOTModels.R_mol_to_cell_xl(mol)
        hb = CONFIG["healthy_baseline"]["cellular"]
        assert cell.proliferation_rate == hb["proliferation_rate"]
        assert cell.migration_velocity == hb["migration_velocity"]
        assert cell.atp_output == hb["atp_output"]

    def test_R_cell_to_tissue_xl_stiffness_increases(self):
        mol = SOTModels.s_XL_predict_molecular(5.0)
        tissue = SOTModels.R_cell_to_tissue_xl(mol)
        assert tissue.stiffness > CONFIG["healthy_baseline"]["tissue"]["stiffness"]

    def test_R_cell_to_tissue_xl_failure_strain_decreases(self):
        """More cross-linking → more brittle → lower failure strain."""
        mol = SOTModels.s_XL_predict_molecular(5.0)
        tissue = SOTModels.R_cell_to_tissue_xl(mol)
        assert tissue.failure_strain < CONFIG["healthy_baseline"]["tissue"]["failure_strain"]

    def test_R_cell_to_tissue_xl_exact_values(self):
        mol = SOTModels.s_XL_predict_molecular(5.0)
        tissue = SOTModels.R_cell_to_tissue_xl(mol)
        delta_xl = mol.crosslink_density - CONFIG["healthy_baseline"]["molecular"]["crosslink_density"]
        xlm = CONFIG["xl_model"]
        hb = CONFIG["healthy_baseline"]["tissue"]
        assert tissue.stiffness == pytest.approx(hb["stiffness"] + delta_xl * xlm["stiffness_sensitivity_to_crosslink"])
        assert tissue.modulus == pytest.approx(hb["modulus"] + delta_xl * xlm["modulus_sensitivity_to_crosslink"])
        assert tissue.failure_strain == pytest.approx(hb["failure_strain"] + delta_xl * xlm["failure_strain_sensitivity_to_crosslink"])


# ─────────────────────────────────────────────────────────────────────────────
#  s_RAGE ansatz
# ─────────────────────────────────────────────────────────────────────────────

class TestRAGEAnsatz:
    def test_predict_molecular_uses_ground_truth_xl(self):
        mol = SOTModels.s_RAGE_predict_molecular(5.0)
        assert mol.crosslink_density == CONFIG["ground_truth"]["molecular"]["crosslink_density"]
        assert mol.age_concentration == 5.0

    def test_R_mol_to_cell_rage_suppresses_all(self):
        """At high AGE, all cellular metrics should be below healthy baseline."""
        mol = MolecularState(age_concentration=5.0, crosslink_density=1.1)
        cell = SOTModels.R_mol_to_cell_rage(mol)
        hb = CONFIG["healthy_baseline"]["cellular"]
        assert cell.proliferation_rate < hb["proliferation_rate"]
        assert cell.migration_velocity < hb["migration_velocity"]
        assert cell.atp_output < hb["atp_output"]

    def test_R_mol_to_cell_rage_low_age_near_healthy(self):
        mol = MolecularState(age_concentration=0.0, crosslink_density=1.0)
        cell = SOTModels.R_mol_to_cell_rage(mol)
        hb = CONFIG["healthy_baseline"]["cellular"]
        assert cell.proliferation_rate > 0.95 * hb["proliferation_rate"]

    def test_R_cell_to_tissue_rage_returns_tissue(self):
        cell = CellularState(proliferation_rate=0.4, migration_velocity=0.5, atp_output=0.6)
        tissue = SOTModels.R_cell_to_tissue_rage(cell)
        assert isinstance(tissue, TissueState)

    def test_R_cell_to_tissue_rage_exact_values(self):
        cell = CellularState(proliferation_rate=0.4, migration_velocity=0.5, atp_output=0.6)
        tissue = SOTModels.R_cell_to_tissue_rage(cell)
        tm = CONFIG["tissue_model"]
        expected_stiff = tm["base_stiffness"] + 0.4 * tm["prolif_weight_stiffness"] + 0.6 * tm["atp_weight_stiffness"]
        expected_mod = tm["base_modulus"] + 0.5 * tm["migr_weight_modulus"] + 0.6 * tm["atp_weight_modulus"]
        expected_fs = tm["base_failure_strain"] + 0.4 * tm["prolif_weight_strain"] + 0.6 * tm["atp_weight_strain"]
        assert tissue.stiffness == pytest.approx(expected_stiff)
        assert tissue.modulus == pytest.approx(expected_mod)
        assert tissue.failure_strain == pytest.approx(expected_fs)


# ─────────────────────────────────────────────────────────────────────────────
#  L1 norm
# ─────────────────────────────────────────────────────────────────────────────

class TestL1Norm:
    def test_identical_states_zero(self):
        s = CellularState(proliferation_rate=1.0, migration_velocity=1.0, atp_output=1.0)
        assert _l1_norm(s, s) == 0.0

    def test_known_distance(self):
        a = CellularState(proliferation_rate=1.0, migration_velocity=1.0, atp_output=1.0)
        b = CellularState(proliferation_rate=0.0, migration_velocity=0.0, atp_output=0.0)
        assert _l1_norm(a, b) == pytest.approx(3.0)

    def test_molecular_norm(self):
        a = MolecularState(age_concentration=5.0, crosslink_density=3.5)
        b = MolecularState(age_concentration=5.0, crosslink_density=1.1)
        assert _l1_norm(a, b) == pytest.approx(2.4)

    def test_tissue_norm(self):
        a = TissueState(stiffness=1.0, modulus=1.0, failure_strain=1.0)
        b = TissueState(stiffness=0.5, modulus=0.5, failure_strain=0.5)
        assert _l1_norm(a, b) == pytest.approx(1.5)

    def test_type_mismatch_raises(self):
        mol = MolecularState(age_concentration=5.0, crosslink_density=1.1)
        cell = CellularState(proliferation_rate=0.4, migration_velocity=0.5, atp_output=0.6)
        with pytest.raises(TypeError, match="same type"):
            _l1_norm(mol, cell)


# ─────────────────────────────────────────────────────────────────────────────
#  compute_obstructions (integration)
# ─────────────────────────────────────────────────────────────────────────────

class TestComputeObstructions:
    @pytest.fixture
    def results(self):
        return compute_obstructions()

    def test_returns_all_keys(self, results):
        assert set(results.keys()) == {"s_XL", "s_RAGE", "ground_truth"}

    def test_xl_keys(self, results):
        expected = {"molecular_pred", "cellular_pred", "tissue_pred",
                    "obstruction_mol_cell", "obstruction_cell_tissue"}
        assert set(results["s_XL"].keys()) == expected

    def test_rage_keys(self, results):
        expected = {"molecular_pred", "cellular_pred", "tissue_pred",
                    "obstruction_mol_cell", "obstruction_cell_tissue"}
        assert set(results["s_RAGE"].keys()) == expected

    def test_ground_truth_keys(self, results):
        assert set(results["ground_truth"].keys()) == {"molecular", "cellular", "tissue"}

    def test_xl_obstruction_larger_than_rage(self, results):
        """Core thesis: s_XL has higher obstruction at mol→cell than s_RAGE."""
        assert results["s_XL"]["obstruction_mol_cell"] > results["s_RAGE"]["obstruction_mol_cell"]

    def test_obstructions_are_nonnegative(self, results):
        for key in ("s_XL", "s_RAGE"):
            assert results[key]["obstruction_mol_cell"] >= 0
            assert results[key]["obstruction_cell_tissue"] >= 0

    def test_xl_cellular_pred_is_healthy_baseline(self, results):
        cell = results["s_XL"]["cellular_pred"]
        hb = CONFIG["healthy_baseline"]["cellular"]
        assert cell.proliferation_rate == hb["proliferation_rate"]

    def test_rage_molecular_uses_gt_crosslink(self, results):
        mol = results["s_RAGE"]["molecular_pred"]
        assert mol.crosslink_density == CONFIG["ground_truth"]["molecular"]["crosslink_density"]


# ─────────────────────────────────────────────────────────────────────────────
#  ReportGenerator
# ─────────────────────────────────────────────────────────────────────────────

class TestReportGenerator:
    @pytest.fixture
    def report_text(self):
        results = compute_obstructions()
        gen = ReportGenerator(results)
        return gen.generate()

    def test_report_is_string(self, report_text):
        assert isinstance(report_text, str)

    def test_report_contains_title(self, report_text):
        assert CONFIG["report_title"] in report_text

    def test_report_contains_date(self, report_text):
        assert CONFIG["generation_date"] in report_text

    def test_report_contains_obstruction_values(self, report_text):
        assert "||δ(s_XL)_cell||₁" in report_text
        assert "||δ(s_RAGE)_cell||₁" in report_text

    def test_report_contains_conclusion_keywords(self, report_text):
        assert "factorized approximation fails" in report_text
        assert "signaling model is a valid approximation" in report_text

    def test_fmt_formats_all_fields(self):
        results = compute_obstructions()
        gen = ReportGenerator(results)
        mol = MolecularState(age_concentration=5.0, crosslink_density=1.1)
        formatted = gen._fmt(mol)
        assert "age_concentration" in formatted
        assert "crosslink_density" in formatted
        assert "5.000" in formatted
        assert "1.100" in formatted

    def test_report_sections_count(self, report_text):
        """Report should have at least 5 sections (header, date, setup, ansatze, computation, conclusion)."""
        # Split by double-newline, filter empties
        sections = [s for s in report_text.split("\n\n") if s.strip()]
        assert len(sections) >= 5


# ─────────────────────────────────────────────────────────────────────────────
#  main() — file I/O paths
# ─────────────────────────────────────────────────────────────────────────────

class TestMain:
    def test_main_success(self, tmp_path, capsys):
        """Happy path: main() writes file and prints success."""
        test_dir = str(tmp_path / "output")
        with patch.dict(CONFIG, {"output_dir": test_dir}):
            main()
        captured = capsys.readouterr()
        assert "✓ Report saved" in captured.out
        output_file = os.path.join(test_dir, CONFIG["output_filename"])
        assert os.path.exists(output_file)
        with open(output_file, "r", encoding="utf-8") as f:
            content = f.read()
        assert CONFIG["report_title"] in content

    def test_main_oserror(self, capsys):
        """When file write fails, main() prints error + report to stdout."""
        with patch("builtins.open", side_effect=OSError("disk full")):
            with patch("os.makedirs"):
                main()
        captured = capsys.readouterr()
        assert "✗ Write failed" in captured.out
        assert "REPORT CONTENT" in captured.out


# ─────────────────────────────────────────────────────────────────────────────
#  CONFIG sanity checks
# ─────────────────────────────────────────────────────────────────────────────

class TestConfig:
    def test_ground_truth_keys(self):
        assert set(CONFIG["ground_truth"].keys()) == {"molecular", "cellular", "tissue"}

    def test_healthy_baseline_keys(self):
        assert set(CONFIG["healthy_baseline"].keys()) == {"molecular", "cellular", "tissue"}

    def test_all_healthy_baselines_are_one(self):
        """Healthy cellular baseline should all be 1.0 (normalized)."""
        for v in CONFIG["healthy_baseline"]["cellular"].values():
            assert v == 1.0

    def test_rage_model_has_required_keys(self):
        required = {"midpoint_ec50", "steepness_k", "min_proliferation", "min_migration", "min_atp"}
        assert required.issubset(CONFIG["rage_model"].keys())

    def test_failure_strain_sensitivity_is_negative(self):
        """More cross-links → more brittle → negative sensitivity."""
        assert CONFIG["xl_model"]["failure_strain_sensitivity_to_crosslink"] < 0


# ─────────────────────────────────────────────────────────────────────────────
#  __main__ guard
# ─────────────────────────────────────────────────────────────────────────────

class TestMainGuard:
    def test_main_guard_executes(self, tmp_path):
        """Cover the `if __name__ == '__main__'` block via runpy."""
        import runpy
        test_dir = str(tmp_path / "output")
        with patch.dict(CONFIG, {"output_dir": test_dir}):
            runpy.run_module("purdue_001_crystal", run_name="__main__", alter_sys=False)
