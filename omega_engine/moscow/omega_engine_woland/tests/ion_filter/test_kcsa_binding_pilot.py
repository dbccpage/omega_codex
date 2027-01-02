import os, subprocess, sys, time
import numpy as np
import pytest

pytest.importorskip("gemmi", reason="Optional gemmi is absent from the default environment")
pytest.importorskip("openmm", reason="Optional openmm is absent from the default environment")
from omega_engine_woland.infrastructure.ion_filter.common import (
    ROOT,
    EXPERIMENT,
    canonical,
    digest,
    write,
)
from omega_engine_woland.infrastructure.ion_filter.chemistry import (
    extract,
    build_cluster,
    IONS,
)
from omega_engine_woland.infrastructure.ion_filter.budget import Budget, BudgetRefusal
from omega_engine_woland.infrastructure.ion_filter.runner import native, PROTOCOL
from omega_engine_woland.infrastructure.ion_filter.report import (
    kabsch,
    check_receipt,
    candidate_rows,
)
from omega_engine_woland.infrastructure.ion_filter.process import run_worker


@pytest.fixture(scope="module")
def binary():
    path = ROOT / "scratch/kcsa-native/ion_filter_native.exe"
    assert path.exists(), "Compile the actual Rust kernel before running these focused tests."
    return path


@pytest.mark.parametrize("geometry,water_count", [("1K4C", 44), ("1K4D", 56)])
def test_original_assembly_has_four_complete_filters_and_fixed_water_inventory(
    geometry, water_count
):
    data = extract(EXPERIMENT / "sources" / f"{geometry}.cif")
    assert len(data["residues"]) == 28
    assert len({r["chain"] for r in data["residues"]}) == 4
    assert len(data["waters"]) == water_count
    assert all("OG1" in r["coordinates_angstrom"] for r in data["residues"] if r["number"] == 75)
    assert all(r["name"] not in IONS for r in data["residues"])
    assert len(data["assembly_transforms"][0]["operators"]) == 4


@pytest.mark.parametrize("ion", list(IONS))
def test_published_parameters_caps_charge_and_angstrom_conversion(ion):
    data = extract(EXPERIMENT / "sources/1K4C.cif")
    system, prepared = build_cluster(data, ion)
    assert system.getNumParticles() == 958
    assert prepared["ion_charge"] == IONS[ion][2]
    assert abs(prepared["system_charge"] - (-4 + IONS[ion][2])) < 1e-8
    atoms = prepared["atoms"]
    positions = np.array(prepared["positions_nm"])
    for residue in data["residues"]:
        for name, expected in residue["coordinates_angstrom"].items():
            a = next(
                a
                for a in atoms
                if a["chain"] == residue["chain"]
                and a["residue"] == str(residue["number"])
                and a["name"] == name
            )
            assert np.allclose(positions[a["index"]] * 10, expected, atol=1e-10)
            assert a["index"] in prepared["fixed_indices"]
    assert prepared["ion_index"] in prepared["fixed_indices"]
    assert prepared["drude_pairs"]


def test_missing_required_heavy_atom_refuses():
    data = extract(EXPERIMENT / "sources/1K4C.cif")
    del data["residues"][0]["coordinates_angstrom"]["CG2"]
    with pytest.raises((ValueError, KeyError)):
        build_cluster(data, "K")


def test_native_grid_and_query_policies_do_not_get_scoring_data(binary):
    grid = native(binary, "grid", "0 0 0 0 0 10 1 0 0")
    assert len(grid) == 160 and grid[0]["position_angstrom"] == [0, 0, -2]
    lines = [
        " ".join(
            map(
                str,
                [r["id"], *r["position_angstrom"], 1, "NA" if r["id"] == 3 else abs(r["id"] - 45)],
            )
        )
        for r in grid
    ]
    result = native(binary, "search", "\n".join(lines))
    assert len(result["runs"]) == 80
    for trace in result["runs"]:
        assert sorted(trace["queries"]) == list(range(160))
        assert 3 in trace["queries"]
    assert result == native(binary, "search", "\n".join(lines))


def test_alignment_is_protein_only_and_rotations_preserve_handedness():
    points = np.array([[0.0, 0.0, 0.0], [1, 0, 0], [0, 1, 0], [0, 0, 2]])
    rot = np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 1]])
    r, t, rms = kabsch(points @ rot + 3, points)
    assert rms < 1e-12 and np.linalg.det(r) > 0
    assert np.allclose((points @ rot + 3) @ r + t, points)


def test_budget_is_durable_and_no_reset_on_reopen(tmp_path):
    path = tmp_path / "budget.sqlite"
    b = Budget(path, seconds=60, evaluations=2)
    with b.session():
        b.debit()
        b.debit()
        with pytest.raises(BudgetRefusal, match="EXHAUSTED"):
            b.debit()
        with pytest.raises(BudgetRefusal, match="ACTIVE"):
            b.session().__enter__()
    b.close()
    b = Budget(path, seconds=60, evaluations=2)
    assert b.snapshot()["evaluations"] == 2
    with pytest.raises(BudgetRefusal, match="EXHAUSTED"):
        with b.session():
            pass
    b.close()
    with pytest.raises(BudgetRefusal, match="LIMIT_CHANGE"):
        Budget(path, seconds=61, evaluations=2)


def test_deadline_refuses_next_evaluation(tmp_path, monkeypatch):
    b = Budget(tmp_path / "b.sqlite", seconds=1, evaluations=5)
    with b.session():
        b.db.execute("UPDATE budget SET active_since=active_since-2")
        b.db.commit()
        with pytest.raises(BudgetRefusal, match="EXHAUSTED"):
            b.debit()
    assert b.snapshot()["evaluations"] == 0
    b.close()


def test_supervisor_kills_an_overdue_worker(tmp_path):
    with (tmp_path / "out").open("wb") as stream:
        start = time.monotonic()
        with pytest.raises(subprocess.TimeoutExpired):
            run_worker(
                [sys.executable, "-c", "import time;time.sleep(30)"],
                cwd=tmp_path,
                env=os.environ.copy(),
                stream=stream,
                timeout=0.2,
            )
        assert time.monotonic() - start < 5


def test_receipt_detects_changed_scoring_coordinates():
    row = {"position_angstrom": [1, 2, 3]}
    row["receipt_digest"] = digest(canonical(row))
    check_receipt(row)
    row["position_angstrom"][0] += 10
    with pytest.raises(ValueError, match="DIGEST"):
        check_receipt(row)


def test_manifest_binding_detects_swapped_ion_labels_and_missing_values(tmp_path):
    candidates = [{"id": 0, "position_angstrom": [0, 0, 0], "admissible": True}]
    for geometry in ("1K4C", "1K4D"):
        write(tmp_path / f"{geometry}-candidates.json", candidates)
        for ion in IONS:
            write(tmp_path / f"{geometry}-{ion}-prepared.json", {"ion": ion})
    manifest = {"manifest_digest": "frozen"}
    empty = candidate_rows(tmp_path, manifest)
    assert all(values == [None] for values in empty.values())
    row = {
        "geometry": "1K4C",
        "ion": "Na",
        "ion_charge": 1,
        "candidate": candidates[0],
        "manifest_digest": "frozen",
        "prepared_sha256": digest((tmp_path / "1K4C-K-prepared.json").read_bytes()),
        "status": "CONVERGED",
        "energy_kj_mol": 0,
    }
    row["receipt_digest"] = digest(canonical(row))
    write(tmp_path / "candidates/1K4C-K-000.json", row)
    with pytest.raises(ValueError, match="BINDING"):
        candidate_rows(tmp_path, manifest)


def test_protocol_bounds_and_scope():
    assert PROTOCOL["limits"] == {
        "active_seconds": 28800,
        "backend_evaluations": 1000000,
        "workers": 1,
        "cpu_threads": 4,
    }
    assert PROTOCOL["optimizer"]["max_evaluations_per_candidate"] == 500
    assert set(PROTOCOL["inputs"]).isdisjoint(PROTOCOL["scoring_structures"])
    assert PROTOCOL["reference_used_in_forcefield_fit"] is True


def test_stale_forcefield_and_source_cache_refused(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure.ion_filter import common

    monkeypatch.setattr(common, "source_hashes", lambda: {"source": "fixed"})
    ff = tmp_path / "forcefield.xml"
    ff.write_bytes(b"published forcefield")
    manifest = {
        "sources": {"source": "fixed"},
        "artifacts": {"forcefield.xml": digest(ff.read_bytes())},
    }
    manifest["manifest_digest"] = digest(canonical(manifest))
    write(tmp_path / "manifest.json", manifest)
    assert common.verify_frozen(tmp_path)["manifest_digest"] == manifest["manifest_digest"]
    ff.write_bytes(b"altered forcefield")
    with pytest.raises(ValueError, match="ARTIFACT_BINDING"):
        common.verify_frozen(tmp_path)
    monkeypatch.setattr(common, "source_hashes", lambda: {"source": "changed"})
    with pytest.raises(ValueError, match="SOURCE_BINDING"):
        common.verify_frozen(tmp_path)


def test_actual_worker_cli_is_importable():
    result = subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "omega_engine_woland.infrastructure.ion_filter.runner",
            "--help",
        ],
        cwd=ROOT,
        capture_output=True,
        timeout=30,
    )
    assert result.returncode == 0, result.stderr.decode()
    assert b"prepare" in result.stdout and b"replay" in result.stdout


def test_platform_probe_receipt_is_json_safe(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure.ion_filter import runner
    class Probe:
        def __init__(self, system, platform, properties, debit, deadline):
            if platform == "OpenCL":
                raise RuntimeError("GPU unavailable in this test")
        def evaluate(self, positions):
            return 2.0, np.array([[-20.0, 0, 0]])
        def close(self):
            pass
    monkeypatch.setattr(runner, "Oracle", Probe)
    b=Budget(tmp_path / "budget.sqlite")
    platform, properties, probes=runner.choose_platform(b)
    assert platform == "CPU"
    canonical(probes)
    b.close()


def test_shifted_barium_changes_score_but_not_protein_alignment(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure.ion_filter import report as reporting
    ext=extract(EXPERIMENT / "sources/1K4D.cif")
    proteins={ch: np.array([a["position"] for a in ext["backbone"] if a["chain"] == ch]) for ch in sorted({a["chain"] for a in ext["backbone"]})}
    center=np.mean(ext["planes"]["inner"],axis=0)
    for geometry in ("1K4C","1K4D"):
        write(tmp_path / f"{geometry}-geometry.json",ext)
    (tmp_path / "scoring").mkdir()
    for name in ("6W0A","6W0B","6W0C","6W0D","6W0E"):
        (tmp_path / "scoring" / f"{name}.cif").write_text("synthetic test sentinel, not a scoring structure")
    shift=np.zeros(3)
    def observed(path):
        return proteins,[{"site":"S4","position_angstrom":(center+shift).tolist(),"occupancy":1}],"synthetic"
    monkeypatch.setattr(reporting,"observed_sites",observed)
    search={g+"-Ba":{"basins":[{"position_angstrom":center.tolist()}]} for g in ("1K4C","1K4D")}
    first=reporting.score_structures(tmp_path,search)
    shift[0]=10
    second=reporting.score_structures(tmp_path,search)
    assert first["primary_geometry_target_met"]
    assert not second["primary_geometry_target_met"]
    assert second["primary_median_distance_angstrom"] == pytest.approx(10)
    for a,b in zip(first["rows"],second["rows"]):
        assert a["rotation"] == b["rotation"]
        assert a["translation"] == b["translation"]
        assert a["protein_alignment_rmsd_angstrom"] == b["protein_alignment_rmsd_angstrom"]


def test_opencl_identity_survives_reordered_platform_indices(monkeypatch):
    from omega_engine_woland.infrastructure.ion_filter import opencl
    identity={"DeviceName":"RTX 3050","OpenCLPlatformName":"NVIDIA CUDA","Precision":"double"}
    rows=[{"platform_index":0,"platform_name":"NVIDIA CUDA","device_index":0,"device_name":"RTX 3050"}]
    monkeypatch.setattr(opencl,"inventory",lambda:rows)
    assert opencl.resolve(identity)["OpenCLPlatformIndex"] == "0"
    rows[0]["platform_index"]=1
    assert opencl.resolve(identity)["OpenCLPlatformIndex"] == "1"
    rows[0]["device_name"]="Intel graphics"
    with pytest.raises(ValueError,match="UNAVAILABLE"):
        opencl.resolve(identity)
