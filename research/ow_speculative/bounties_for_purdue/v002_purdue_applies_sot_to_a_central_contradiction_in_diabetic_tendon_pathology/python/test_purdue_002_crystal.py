"""
Tests for purdue_002_crystal.py -- 100% coverage target.

Run:  pytest test_purdue_002_crystal.py -v --cov=purdue_002_crystal --cov-report=term-missing
"""

import types
from pathlib import Path
from unittest.mock import MagicMock, patch

import numpy as np
import pandas as pd
import pytest
from purdue_002_crystal import TendinopathySOTAnalyzer, main

# ---------------------------------------------------------------------------
#  Construction and parameters
# ---------------------------------------------------------------------------

class TestInit:
    def test_hill_params_keys(self):
        a = TendinopathySOTAnalyzer()
        assert set(a.hill_params.keys()) == {"top", "bottom", "ec50", "n"}

    def test_hill_params_values(self):
        a = TendinopathySOTAnalyzer()
        assert a.hill_params["top"] == 1.0
        assert a.hill_params["bottom"] == 0.3
        assert a.hill_params["ec50"] == 85.0
        assert a.hill_params["n"] == 2.0

    def test_cell_tissue_map_params(self):
        a = TendinopathySOTAnalyzer()
        assert a.cell_tissue_map_params == {"A": -0.5, "B": 1.5}

    def test_age_doses_array(self):
        a = TendinopathySOTAnalyzer()
        expected = [0, 25, 50, 75, 100, 150, 200, 300]
        np.testing.assert_array_equal(a.age_doses, expected)


# ---------------------------------------------------------------------------
#  R_mol_cell (Hill equation restriction map)
# ---------------------------------------------------------------------------

class TestRMolCell:
    def test_zero_dose_returns_top(self):
        """Zero AGE -> no suppression -> proliferation = top (1.0)."""
        a = TendinopathySOTAnalyzer()
        assert a.R_mol_cell(0.0) == pytest.approx(1.0)

    def test_ec50_returns_midpoint(self):
        """At ec50 dose, suppression should be exactly half of (top - bottom)."""
        a = TendinopathySOTAnalyzer()
        result = a.R_mol_cell(85.0)
        expected = 1.0 - (1.0 - 0.3) / 2.0  # top - half suppression = 0.65
        assert result == pytest.approx(expected)

    def test_very_high_dose_approaches_bottom(self):
        """Very high AGE should suppress proliferation close to bottom."""
        a = TendinopathySOTAnalyzer()
        result = a.R_mol_cell(10000.0)
        assert result == pytest.approx(0.3, abs=0.01)

    def test_moderate_dose_between_top_and_bottom(self):
        a = TendinopathySOTAnalyzer()
        result = a.R_mol_cell(50.0)
        assert 0.3 < result < 1.0

    def test_monotonically_decreasing(self):
        """Higher dose -> lower proliferation."""
        a = TendinopathySOTAnalyzer()
        doses = [0, 25, 50, 100, 200, 300]
        values = [a.R_mol_cell(d) for d in doses]
        for i in range(len(values) - 1):
            assert values[i] >= values[i + 1]


# ---------------------------------------------------------------------------
#  R_cell_tissue (linear restriction map)
# ---------------------------------------------------------------------------

class TestRCellTissue:
    def test_healthy_proliferation(self):
        """Proliferation=1.0 -> stiffness = -0.5*1.0 + 1.5 = 1.0."""
        a = TendinopathySOTAnalyzer()
        assert a.R_cell_tissue(1.0) == pytest.approx(1.0)

    def test_zero_proliferation(self):
        """Proliferation=0.0 -> stiffness = 1.5 (pathological)."""
        a = TendinopathySOTAnalyzer()
        assert a.R_cell_tissue(0.0) == pytest.approx(1.5)

    def test_midpoint_proliferation(self):
        a = TendinopathySOTAnalyzer()
        assert a.R_cell_tissue(0.5) == pytest.approx(1.25)

    def test_linearity(self):
        """R_cell_tissue should be linear: R(a+b) ~ R(a) + R(b) - B."""
        a = TendinopathySOTAnalyzer()
        # f(x) = Ax + B is affine; check two points determine it
        r0 = a.R_cell_tissue(0.0)
        r1 = a.R_cell_tissue(1.0)
        slope = r1 - r0  # should be A = -0.5
        assert slope == pytest.approx(-0.5)


# ---------------------------------------------------------------------------
#  s_XL ansatz predictions
# ---------------------------------------------------------------------------

class TestPredictionsXL:
    def test_always_returns_one(self):
        """s_XL assumes cells are unaffected, always predicts 1.0."""
        a = TendinopathySOTAnalyzer()
        for dose in [0, 50, 100, 300, 10000]:
            pred = a.get_predictions_s_XL(dose)
            assert pred == {"predicted_cell_state": 1.0}

    def test_return_type(self):
        a = TendinopathySOTAnalyzer()
        pred = a.get_predictions_s_XL(100.0)
        assert isinstance(pred, dict)
        assert "predicted_cell_state" in pred


# ---------------------------------------------------------------------------
#  s_RAGE ansatz predictions
# ---------------------------------------------------------------------------

class TestPredictionsRAGE:
    def test_zero_dose_matches_healthy(self):
        a = TendinopathySOTAnalyzer()
        pred = a.get_predictions_s_RAGE(0.0)
        assert pred["predicted_cell_state"] == pytest.approx(1.0)

    def test_high_dose_suppressed(self):
        a = TendinopathySOTAnalyzer()
        pred = a.get_predictions_s_RAGE(300.0)
        assert pred["predicted_cell_state"] < 0.5

    def test_matches_R_mol_cell(self):
        """s_RAGE prediction should exactly match the ground truth map."""
        a = TendinopathySOTAnalyzer()
        for dose in [0, 25, 75, 150]:
            pred = a.get_predictions_s_RAGE(dose)
            assert pred["predicted_cell_state"] == pytest.approx(a.R_mol_cell(dose))


# ---------------------------------------------------------------------------
#  calculate_obstructions_for_dose
# ---------------------------------------------------------------------------

class TestCalculateObstructions:
    def test_zero_dose_obstructions_are_zero(self):
        """At dose=0, both models predict healthy -> obstruction = 0."""
        a = TendinopathySOTAnalyzer()
        obs = a.calculate_obstructions_for_dose(0.0)
        assert obs[a._OBSTRUCTION_XL_MC] == pytest.approx(0.0)
        assert obs[a._OBSTRUCTION_XL_CT] == pytest.approx(0.0)
        assert obs[a._OBSTRUCTION_RAGE_MC] == pytest.approx(0.0)
        assert obs[a._OBSTRUCTION_RAGE_CT] == pytest.approx(0.0)

    def test_zero_dose_ratio_is_nan(self):
        """At dose=0, cell→tissue obstruction is 0 → ratio is NaN."""
        a = TendinopathySOTAnalyzer()
        obs = a.calculate_obstructions_for_dose(0.0)
        assert np.isnan(obs[a._RATIO_XL])

    def test_nonzero_dose_xl_obstruction_positive(self):
        """At nonzero dose, s_XL should have positive obstruction."""
        a = TendinopathySOTAnalyzer()
        obs = a.calculate_obstructions_for_dose(100.0)
        assert obs[a._OBSTRUCTION_XL_MC] > 0
        assert obs[a._OBSTRUCTION_XL_CT] > 0

    def test_nonzero_dose_rage_obstruction_near_zero(self):
        """s_RAGE is the correct model, so its obstruction should be ~0."""
        a = TendinopathySOTAnalyzer()
        obs = a.calculate_obstructions_for_dose(100.0)
        assert obs[a._OBSTRUCTION_RAGE_MC] == pytest.approx(0.0, abs=1e-10)
        assert obs[a._OBSTRUCTION_RAGE_CT] == pytest.approx(0.0, abs=1e-10)

    def test_result_has_all_keys(self):
        a = TendinopathySOTAnalyzer()
        obs = a.calculate_obstructions_for_dose(50.0)
        expected_keys = {
            a._AGE_DOSE, a._OBS_PROLIF, a._OBS_STIFF,
            a._OBSTRUCTION_XL_MC, a._OBSTRUCTION_XL_CT, a._RATIO_XL,
            a._OBSTRUCTION_RAGE_MC, a._OBSTRUCTION_RAGE_CT,
        }
        assert set(obs.keys()) == expected_keys

    def test_observed_values_match_ground_truth(self):
        """Observed proliferation and stiffness should come from ground truth maps."""
        a = TendinopathySOTAnalyzer()
        obs = a.calculate_obstructions_for_dose(100.0)
        expected_prolif = a.R_mol_cell(100.0)
        expected_stiff = a.R_cell_tissue(expected_prolif)
        assert obs[a._OBS_PROLIF] == pytest.approx(expected_prolif)
        assert obs[a._OBS_STIFF] == pytest.approx(expected_stiff)

    def test_ratio_is_two_for_nonzero_dose(self):
        """For linear R_cell_tissue with A=-0.5, ratio = 1/|A| = 2.0."""
        a = TendinopathySOTAnalyzer()
        obs = a.calculate_obstructions_for_dose(100.0)
        assert obs[a._RATIO_XL] == pytest.approx(2.0)


# ---------------------------------------------------------------------------
#  run_simulation
# ---------------------------------------------------------------------------

class TestRunSimulation:
    def test_returns_list(self):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        assert isinstance(results, list)

    def test_length_matches_doses(self):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        assert len(results) == len(a.age_doses)

    def test_each_result_is_dict(self):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        for r in results:
            assert isinstance(r, dict)

    def test_doses_in_results_match_input(self):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        result_doses = [r[a._AGE_DOSE] for r in results]
        np.testing.assert_array_equal(result_doses, a.age_doses)


# ---------------------------------------------------------------------------
#  get_results_dataframe
# ---------------------------------------------------------------------------

class TestGetResultsDataframe:
    def test_returns_styler(self):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        styled = a.get_results_dataframe(results)
        assert isinstance(styled, pd.io.formats.style.Styler)

    def test_underlying_dataframe_shape(self):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        styled = a.get_results_dataframe(results)
        df = styled.data
        assert df.shape == (8, 8)  # 8 doses x 8 columns

    def test_caption_set(self):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        styled = a.get_results_dataframe(results)
        # Styler stores captions; verify it was set
        assert styled.caption is not None


# ---------------------------------------------------------------------------
#  perform_ratio_invariance_check
# ---------------------------------------------------------------------------

class TestRatioInvarianceCheck:
    def test_is_invariant_with_default_data(self):
        """With linear R_cell_tissue, ratio should be constant (invariant)."""
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        is_invariant, verdict = a.perform_ratio_invariance_check(results)
        assert is_invariant is True

    def test_verdict_contains_constant(self):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        _, verdict = a.perform_ratio_invariance_check(results)
        assert "CONSTANT" in verdict
        assert "CONFIRMS" in verdict

    def test_empty_positive_doses(self):
        """If no dose > 0, ratios list is empty -> is_invariant=True."""
        a = TendinopathySOTAnalyzer()
        results = [a.calculate_obstructions_for_dose(0.0)]
        is_invariant, _ = a.perform_ratio_invariance_check(results)
        assert is_invariant is True

    def test_not_invariant_with_tampered_data(self):
        """If ratios differ, should report NOT CONSTANT."""
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        # Tamper one ratio to break invariance
        for r in results:
            if r[a._AGE_DOSE] == 100:
                r[a._RATIO_XL] = 999.0
        is_invariant, verdict = a.perform_ratio_invariance_check(results)
        assert is_invariant is False
        assert "NOT CONSTANT" in verdict
        assert "CONTRADICTS" in verdict

    def test_verdict_is_dedented_string(self):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        _, verdict = a.perform_ratio_invariance_check(results)
        assert isinstance(verdict, str)
        # Dedented text should not start with excessive whitespace
        lines = verdict.strip().split("\n")
        assert not lines[0].startswith("        ")


# ---------------------------------------------------------------------------
#  generate_markdown_report
# ---------------------------------------------------------------------------

class TestGenerateMarkdownReport:
    @staticmethod
    def _read(path: Path) -> str:
        return path.read_text(encoding="utf-8")

    def test_creates_file(self, tmp_path):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        out = tmp_path / "report.md"
        a.generate_markdown_report(results, out)
        assert out.exists()

    def test_creates_parent_dirs(self, tmp_path):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        out = tmp_path / "deep" / "nested" / "report.md"
        a.generate_markdown_report(results, out)
        assert out.exists()

    def test_report_contains_table(self, tmp_path):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        out = tmp_path / "report.md"
        a.generate_markdown_report(results, out)
        content = self._read(out)
        # Markdown table has pipe-delimited rows
        assert "|" in content

    def test_report_contains_ratio_verdict(self, tmp_path):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        out = tmp_path / "report.md"
        a.generate_markdown_report(results, out)
        content = self._read(out)
        assert "Ratio Invariance Check" in content

    def test_report_contains_conclusion(self, tmp_path):
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        out = tmp_path / "report.md"
        a.generate_markdown_report(results, out)
        content = self._read(out)
        assert "Carroll Lab" in content

    def test_report_column_renames(self, tmp_path):
        """Report renames internal column names to shorter display names."""
        a = TendinopathySOTAnalyzer()
        results = a.run_simulation()
        out = tmp_path / "report.md"
        a.generate_markdown_report(results, out)
        content = self._read(out)
        assert "Ratio (s_XL)" in content


# ---------------------------------------------------------------------------
#  main() -- CLI entry point
# ---------------------------------------------------------------------------

class TestMain:
    def test_main_writes_report(self, tmp_path, capsys):
        out = tmp_path / "out.md"
        with patch("sys.argv", ["prog", "-o", str(out)]):
            main()
        captured = capsys.readouterr()
        assert "Initialized Tendinopathy SOT Analyzer" in captured.out
        assert "Generated Markdown report" in captured.out
        assert out.exists()

    def test_main_default_output(self, tmp_path, capsys, begemotpatch):
        """Without -o, uses default path. Patch cwd to tmp_path for safety."""
        begemotpatch.chdir(tmp_path)
        with patch("sys.argv", ["prog"]):
            main()
        captured = capsys.readouterr()
        assert "Generated Markdown report" in captured.out
        assert (tmp_path / "output" / "example_4_tendon_biology.md").exists()

    def test_main_prints_hill_params(self, tmp_path, capsys):
        out = tmp_path / "out.md"
        with patch("sys.argv", ["prog", "-o", str(out)]):
            main()
        captured = capsys.readouterr()
        assert "Hill Model" in captured.out
        assert "ec50" in captured.out

    def test_main_prints_doses(self, tmp_path, capsys):
        out = tmp_path / "out.md"
        with patch("sys.argv", ["prog", "-o", str(out)]):
            main()
        captured = capsys.readouterr()
        assert "AGE doses" in captured.out

    def test_main_with_ipython_display(self, tmp_path, capsys):
        """When IPython is available, main() calls display()."""
        out = tmp_path / "out.md"

        # Create a fake IPython.display module with a mock display function
        mock_display_fn = MagicMock()
        fake_ipython_display = types.ModuleType("IPython.display")
        fake_ipython_display.display = mock_display_fn
        fake_ipython = types.ModuleType("IPython")
        fake_ipython.display = fake_ipython_display

        with patch("sys.argv", ["prog", "-o", str(out)]):
            with patch.dict("sys.modules", {
                "IPython": fake_ipython,
                "IPython.display": fake_ipython_display,
            }):
                main()

        mock_display_fn.assert_called_once()
        assert out.exists()

    def test_main_without_ipython_prints_dataframe(self, tmp_path, capsys):
        """When IPython is not available, main() prints the DataFrame."""
        out = tmp_path / "out.md"

        # Ensure IPython import fails
        original_import = __builtins__.__import__ if hasattr(__builtins__, '__import__') else __import__

        def fake_import(name, *args, **kwargs):
            if name == "IPython.display":
                raise ImportError("No IPython")
            return original_import(name, *args, **kwargs)

        with patch("sys.argv", ["prog", "-o", str(out)]):
            with patch("builtins.__import__", side_effect=fake_import):
                main()

        captured = capsys.readouterr()
        # Should print the dataframe content
        assert "AGE_Dose" in captured.out or "Obstruction" in captured.out
        assert out.exists()

    def test_main_prints_ratio_verdict(self, tmp_path, capsys):
        out = tmp_path / "out.md"
        with patch("sys.argv", ["prog", "-o", str(out)]):
            main()
        captured = capsys.readouterr()
        assert "Ratio Invariance Check" in captured.out


# ---------------------------------------------------------------------------
#  Class attribute constants
# ---------------------------------------------------------------------------

class TestClassAttributes:
    def test_column_name_constants(self):
        a = TendinopathySOTAnalyzer()
        assert a._AGE_DOSE == "AGE_Dose (ug/mL)"
        assert a._OBS_PROLIF == "Observed_Proliferation"
        assert a._OBS_STIFF == "Observed_Stiffness"
        assert "s_XL" in a._OBSTRUCTION_XL_MC
        assert "s_XL" in a._OBSTRUCTION_XL_CT
        assert "Ratio" in a._RATIO_XL
        assert "s_RAGE" in a._OBSTRUCTION_RAGE_MC
        assert "s_RAGE" in a._OBSTRUCTION_RAGE_CT


# ---------------------------------------------------------------------------
#  __main__ guard
# ---------------------------------------------------------------------------

class TestMainGuard:
    def test_main_guard_executes(self, tmp_path):
        import runpy
        out = tmp_path / "out.md"
        with patch("sys.argv", ["prog", "-o", str(out)]):
            runpy.run_module("purdue_002_crystal", run_name="__main__", alter_sys=False)
        assert out.exists()
