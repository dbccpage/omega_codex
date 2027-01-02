"""prepare/run/replay for the local KcsA pilot; no model-provider capability."""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import numpy as np
import openmm as mm
from .common import ROOT, EXPERIMENT, canonical, digest, read, write, source_hashes, verify_frozen
from .budget import Budget, BudgetRefusal
from .chemistry import (
    extract,
    build_cluster,
    forcefield_path,
    IONS,
    REFERENCES,
    REFERENCE_SOURCE,
    Oracle,
    minimize_candidate,
    dimer_system,
)

PROTOCOL = {
    "schema_version": "woland.kcsa-binding-protocol.v1",
    "authority_effect": "None",
    "admission": "Unadmitted",
    "inputs": ["1K4C", "1K4D"],
    "ions": ["K", "Na", "Ba"],
    "scoring_structures": ["6W0A", "6W0B", "6W0C", "6W0D", "6W0E"],
    "axial_points": 32,
    "transverse_offsets_angstrom": [[0, 0], [1, 0], [-1, 0], [0, 1], [0, -1]],
    "axial_extension_angstrom": 2,
    "residues": [74, 75, 76, 77, 78, 79, 80],
    "waters_within_angstrom": 6,
    "domain_min_heavy_distance_angstrom": 0.75,
    "optimizer": {
        "method": "L-BFGS-B",
        "ftol": 1e-12,
        "gtol_scaled": 0.05,
        "maxcor": 20,
        "maxls": 30,
        "max_evaluations_per_candidate": 500,
        "rms_force_limit_kj_mol_nm": 10,
        "max_drude_displacement_nm": 0.02,
    },
    "seeds": list(range(20)),
    "query_budgets": [8, 16, 32, 64, 128, 160],
    "energy_target_kj_mol": 1,
    "efficiency_reduction_target": 0.25,
    "basin_separation_angstrom": 1,
    "primary_geometry": "1K4D",
    "primary_site": "S4",
    "primary_tolerance_angstrom": 1.5,
    "sensitivity_tolerances_angstrom": [1, 2],
    "dimer_reference": REFERENCES,
    "dimer_reference_source": REFERENCE_SOURCE,
    "reference_used_in_forcefield_fit": True,
    "dimer_distance_tolerance_angstrom": 0.2,
    "dimer_energy_tolerance_kcal_mol": {"absolute": 2, "relative": 0.15},
    "limits": {
        "active_seconds": 28800,
        "backend_evaluations": 1000000,
        "workers": 1,
        "cpu_threads": 4,
    },
    "energy_scope": "conditional isolated-cluster potential energy; not free energy or transport",
    "search_scope": "finite table oracle queries; not end-to-end runtime acceleration",
}


def native(binary, command, text):
    result = subprocess.run(
        [str(binary), command], input=text.encode(), capture_output=True, check=True, timeout=60
    )
    return json.loads(result.stdout)


def build_native(directory):
    binary = directory / "ion_filter_native.exe"
    source = ROOT / "omega_engine/crates_rs/omega_chemistry/src/ion_filter_cli.rs"
    result = subprocess.run(
        ["rustc", "--edition=2021", "-O", str(source), "-o", str(binary)],
        capture_output=True,
        text=True,
        timeout=180,
    )
    (directory / "native-build.txt").write_text(result.stdout + result.stderr, encoding="utf8")
    if result.returncode:
        raise ValueError("NATIVE_BUILD_FAILED")
    return binary


def choose_platform(budget):
    probes = []
    # Independent analytic harmonic potential: 0.5*100*(0.2)^2 = 2 kJ/mol.
    for platform, properties in [
        ("OpenCL", {"Precision": "double", "DeviceName": "NVIDIA GeForce RTX 3050 Laptop GPU", "OpenCLPlatformName": "NVIDIA CUDA"}),
        ("CPU", {"Threads": "4", "DeterministicForces": "true"}),
    ]:
        system = mm.System()
        system.addParticle(1)
        force = mm.CustomExternalForce("50*x*x")
        force.addParticle(0, [])
        system.addForce(force)
        try:
            oracle = Oracle(
                system,
                platform,
                properties,
                budget.debit,
                time.monotonic() + min(60, budget.snapshot()["remaining_seconds"]),
            )
            energy, forces = oracle.evaluate(np.array([[0.2, 0, 0]]))
            device = (
                mm.Platform.getPlatformByName(platform).getPropertyValue(
                    oracle.context, "DeviceName"
                )
                if platform == "OpenCL"
                else "CPU"
            )
            oracle.close()
            passed = bool(abs(energy - 2) < 1e-6 and abs(forces[0, 0] + 20) < 1e-5)
            if platform == "OpenCL" and "3050" not in device:
                passed = False
            probes.append(
                {
                    "platform": platform,
                    "device": device,
                    "properties": properties,
                    "energy_kj_mol": energy,
                    "force_x": float(forces[0, 0]),
                    "passed": passed,
                }
            )
            if passed:
                return platform, properties, probes
        except Exception as error:
            probes.append(
                {
                    "platform": platform,
                    "passed": False,
                    "failure": type(error).__name__ + ":" + str(error),
                }
            )
    raise ValueError("NO_VALIDATED_PLATFORM:" + str(probes))


def prepare(run, previous_run=None):
    if run.exists():
        raise ValueError("RUN_ALREADY_EXISTS")
    run.mkdir(parents=True)
    if previous_run is not None:
        previous = Budget(previous_run / "budget.sqlite")
        snapshot = previous.snapshot()
        if snapshot["active_since"] is not None:
            previous.close()
            raise BudgetRefusal("PREVIOUS_RUN_ACTIVE")
        previous.close()
        shutil.copyfile(previous_run / "budget.sqlite", run / "budget.sqlite")
        write(run / "budget-inheritance.json", {
            "previous_run": str(previous_run), "previous_budget_sha256": digest((previous_run / "budget.sqlite").read_bytes()),
            "inherited_budget": snapshot, "reason": "retain cumulative limits across identified experiment attempts",
        })
    budget = Budget(run / "budget.sqlite")
    try:
        with budget.session():
            binary = build_native(run)
            write(run / "protocol.json", PROTOCOL)
            write(
                run / "references.json",
                {
                    "source": REFERENCE_SOURCE,
                    "values": REFERENCES,
                    "used_in_parameterization": True,
                    "extraction": "Table 2 parenthesized reference potential energies, not binding enthalpies; manually transcribed from primary publication.",
                },
            )
            shutil.copyfile(forcefield_path(), run / "forcefield.xml")
            environment = subprocess.check_output(
                [sys.executable, "-m", "pip", "freeze"], text=True
            )
            (run / "environment.lock").write_text(environment, encoding="utf8")
            from importlib.metadata import distribution

            packages = {}
            for name in ("openmm", "numpy", "scipy", "gemmi", "matplotlib"):
                dist = distribution(name)
                files = {}
                for item in dist.files or []:
                    if item.name in ("RECORD", "METADATA", "WHEEL") or (
                        name == "openmm" and item.suffix in (".pyd", ".dll", ".xml")
                    ):
                        installed = Path(dist.locate_file(item))
                        if installed.is_file():
                            files[str(item)] = digest(installed.read_bytes())
                packages[name] = {"version": dist.version, "installed_file_hashes": files}
            write(run / "package-hashes.json", packages)
            for name in PROTOCOL["inputs"]:
                source = EXPERIMENT / "sources" / f"{name}.cif"
                shutil.copyfile(source, run / f"{name}.cif")
                ext = extract(source)
                write(run / f"{name}-geometry.json", ext)
                inner = np.mean(ext["planes"]["inner"], axis=0)
                outer = np.mean(ext["planes"]["outer"], axis=0)
                ref = np.array(ext["planes"]["inner"][0])
                candidates = native(
                    binary, "grid", " ".join(map(str, np.concatenate([inner, outer, ref])))
                )
                heavy = np.array(
                    [p for r in ext["residues"] for p in r["coordinates_angstrom"].values()]
                )
                for row in candidates:
                    separation = float(
                        np.linalg.norm(heavy - np.array(row["position_angstrom"]), axis=1).min()
                    )
                    row["minimum_heavy_distance_angstrom"] = separation
                    row["admissible"] = separation >= PROTOCOL["domain_min_heavy_distance_angstrom"]
                    row["constraint_witness"] = (
                        None
                        if row["admissible"]
                        else {
                            "constraint": "declared ion-heavy separation >=0.75A",
                            "observed_angstrom": separation,
                            "scope": "candidate only; not physical impossibility",
                        }
                    )
                write(run / f"{name}-candidates.json", candidates)
                for ion in PROTOCOL["ions"]:
                    system, prepared = build_cluster(ext, ion)
                    (run / f"{name}-{ion}-system.xml").write_text(
                        mm.XmlSerializer.serialize(system), encoding="utf8"
                    )
                    write(run / f"{name}-{ion}-prepared.json", prepared)
            platform, properties, probes = choose_platform(budget)
            write(run / "platform-probes.json", probes)
            manifest = {
                "schema_version": "woland.kcsa-binding-manifest.v1",
                "authority_effect": "None",
                "admission": "Unadmitted",
                "created_at_utc": datetime.now(timezone.utc).isoformat(),
                "source_revision": subprocess.check_output(
                    ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
                ).strip(),
                "sources": source_hashes(),
                "platform": platform,
                "platform_properties": properties,
                "openmm_version": mm.__version__,
                "forcefield_sha256": digest(forcefield_path().read_bytes()),
                "protocol_digest": digest(canonical(PROTOCOL)),
                "native_build": "standalone compilation of the same dependency-free Rust module; full Cargo target separately checked",
                "artifacts": {
                    p.name: digest(p.read_bytes())
                    for p in sorted(run.iterdir())
                    if p.is_file()
                    and p.suffix not in (".sqlite",)
                    and "budget.sqlite" not in p.name
                },
            }
            manifest["manifest_digest"] = digest(canonical(manifest))
            write(run / "manifest.json", manifest)
    finally:
        budget.close()
    return {
        "status": "PREPARED",
        "run": str(run),
        "platform": platform,
        "candidates": 960,
        "manifest_digest": manifest["manifest_digest"],
    }


def calibrate(run, manifest, budget):
    if (run / "calibration.json").exists():
        return read(run / "calibration.json")
    rows = []
    for ion in PROTOCOL["ions"]:
        system, prepared = dimer_system(ion)
        oracle = Oracle(
            system,
            manifest["platform"],
            manifest["platform_properties"],
            budget.debit,
            time.monotonic() + budget.snapshot()["remaining_seconds"],
        )
        calls = []
        gradient_error, gradient_pass = None, False

        def at(distance):
            result = minimize_candidate(oracle, prepared, [0, 0, -distance], limit=500)
            calls.append(
                {
                    "distance_angstrom": distance,
                    **{k: v for k, v in result.items() if k != "final_positions_nm"},
                }
            )
            if result["status"] != "CONVERGED":
                raise ValueError("DIMER_NONCONVERGED")
            return result["energy_kj_mol"]

        try:
            from scipy.optimize import minimize_scalar

            # Gradient check of a free Drude coordinate, using independent central differences.
            positions = np.array(prepared["positions_nm"])
            positions[prepared["ion_index"]] = [0, 0, -0.27]
            d = prepared["drude_pairs"][0][0]
            h = 1e-6
            positions[d, 2] += 0.002
            _, force = oracle.evaluate(positions)
            plus = positions.copy()
            minus = positions.copy()
            plus[d, 2] += h
            minus[d, 2] -= h
            ep, _ = oracle.evaluate(plus)
            em, _ = oracle.evaluate(minus)
            fd = (ep - em) / (2 * h)
            gradient_error = abs(fd + force[d, 2])
            gradient_pass = gradient_error <= max(0.05, 1e-4 * abs(fd))
            separated = at(10000.0)
            minimum = minimize_scalar(
                at, bounds=(1.8, 3.6), method="bounded", options={"xatol": 1e-5, "maxiter": 40}
            )
            distance = float(minimum.x)
            energy = (float(minimum.fun) - separated) / 4.184
            target = REFERENCES[ion]
            distance_error = abs(distance - target["distance_angstrom"])
            energy_error = abs(energy - target["energy_kcal_mol"])
            passed = bool(
                minimum.success
                and distance_error <= 0.2
                and energy_error <= max(2, 0.15 * abs(target["energy_kcal_mol"]))
            )
            rows.append(
                {
                    "ion": ion,
                    "distance_angstrom": distance,
                    "interaction_energy_kcal_mol": energy,
                    "reference": target,
                    "distance_error_angstrom": distance_error,
                    "energy_error_kcal_mol": energy_error,
                    "gradient_error_kj_mol_nm": gradient_error,
                    "gradient_pass": bool(gradient_pass),
                    "passed": passed and bool(gradient_pass),
                    "evaluations": oracle.evaluations,
                    "observations": calls,
                }
            )
        except Exception as error:
            rows.append(
                {
                    "ion": ion,
                    "passed": False,
                    "failure": type(error).__name__ + ":" + str(error),
                    "gradient_error_kj_mol_nm": gradient_error,
                    "gradient_pass": bool(gradient_pass),
                    "evaluations": oracle.evaluations,
                    "observations": calls,
                }
            )
        finally:
            oracle.close()
    result = {
        "status": "MODEL_SCREEN_PASSED" if all(r["passed"] for r in rows) else "MODEL_UNVALIDATED",
        "reference_source": REFERENCE_SOURCE,
        "reference_used_in_parameterization": True,
        "rows": rows,
        "manifest_digest": manifest["manifest_digest"],
    }
    result["receipt_digest"] = digest(canonical(result))
    write(run / "calibration.json", result)
    return result


def worker(run, geometry, ion):
    manifest = verify_frozen(run)
    if digest(forcefield_path().read_bytes()) != manifest["forcefield_sha256"]:
        raise ValueError("INSTALLED_FORCEFIELD_CHANGED")
    from .report import candidate_rows

    candidate_rows(run, manifest)
    budget = Budget(run / "budget.sqlite")
    prepared = read(run / f"{geometry}-{ion}-prepared.json")
    if prepared["ion"] != ion or prepared["ion_charge"] != IONS[ion][2]:
        raise ValueError("ION_BINDING_MISMATCH")
    candidates = read(run / f"{geometry}-candidates.json")
    system = mm.XmlSerializer.deserialize((run / f"{geometry}-{ion}-system.xml").read_text())
    oracle = Oracle(
        system,
        manifest["platform"],
        manifest["platform_properties"],
        budget.debit,
        time.monotonic() + budget.snapshot()["remaining_seconds"],
    )
    try:
        for candidate in candidates:
            name = f"{geometry}-{ion}-{candidate['id']:03d}"
            destination = run / "candidates" / f"{name}.json"
            if destination.exists():
                continue
            if budget.snapshot()["remaining_seconds"] <= 1:
                raise BudgetRefusal("BUDGET_EXHAUSTED")
            if candidate["admissible"]:
                result = minimize_candidate(oracle, prepared, candidate["position_angstrom"])
                final = result.pop("final_positions_nm")
                positions = run / "positions" / f"{name}.npz"
                positions.parent.mkdir(exist_ok=True)
                if positions.exists():
                    orphan = run / "orphaned" / f"{name}-{time.time_ns()}.npz"
                    orphan.parent.mkdir(exist_ok=True)
                    positions.rename(orphan)
                np.savez_compressed(positions, positions_nm=np.array(final))
                result["positions_file"] = positions.relative_to(run).as_posix()
                result["positions_sha256"] = digest(positions.read_bytes())
            else:
                result = {
                    "status": "DOMAIN_EXCLUDED",
                    "energy_kj_mol": None,
                    "evaluations": 0,
                    "constraint_witness": candidate["constraint_witness"],
                }
            result.update(
                schema_version="woland.kcsa-candidate.v1",
                execution_platform=oracle.platform_binding,
                geometry=geometry,
                ion=ion,
                ion_charge=IONS[ion][2],
                candidate=candidate,
                manifest_digest=manifest["manifest_digest"],
                prepared_sha256=digest((run / f"{geometry}-{ion}-prepared.json").read_bytes()),
            )
            result["receipt_digest"] = digest(canonical(result))
            write(destination, result)
            if candidate["id"] % 10 == 0:
                print(
                    json.dumps(
                        {
                            "condition": geometry + "-" + ion,
                            "candidate": candidate["id"],
                            "status": result["status"],
                            "evaluations": oracle.evaluations,
                        }
                    ),
                    flush=True,
                )
    finally:
        oracle.close()
        budget.close()


def run_experiment(run):
    if (run / "report.json").exists():
        raise ValueError("RUN_ALREADY_REPORTED")
    verify_frozen(run)
    budget = Budget(run / "budget.sqlite")
    stopped = None
    try:
        with budget.session():
            from .process import run_worker

            tasks = [("calibrate", None, None)] + [
                ("worker", g, i) for g in PROTOCOL["inputs"] for i in PROTOCOL["ions"]
            ]
            for command, geometry, ion in tasks:
                remaining = budget.snapshot()["remaining_seconds"]
                if remaining <= 120:
                    raise BudgetRefusal("BUDGET_EXHAUSTED")
                log = run / f"worker-{geometry}-{ion}-{time.time_ns()}.log"
                env = dict(
                    os.environ,
                    OPENMM_CPU_THREADS="4",
                    OMP_NUM_THREADS="4",
                    OPENBLAS_NUM_THREADS="4",
                    MKL_NUM_THREADS="4",
                    PYTHONDONTWRITEBYTECODE="1",
                )
                with log.open("xb") as stream:
                    try:
                        args = [
                            sys.executable,
                            "-B",
                            "-m",
                            "omega_engine_woland.infrastructure.ion_filter.runner",
                            command,
                            "--directory",
                            str(run),
                        ]
                        if geometry:
                            args.extend(["--geometry", geometry, "--ion", ion])
                        code = run_worker(
                            args, cwd=ROOT, env=env, stream=stream, timeout=remaining - 120
                        )
                        if code:
                            raise RuntimeError("WORKER_FAILED:" + str(geometry) + "-" + str(ion))
                    except subprocess.TimeoutExpired:
                        raise BudgetRefusal("DEADLINE") from None
    except (BudgetRefusal, RuntimeError, OSError) as error:
        stopped = str(error)
    finally:
        snapshot = budget.snapshot()
        budget.close()
    result = {
        "status": "ACQUIRED" if stopped is None else "INCOMPLETE",
        "stop_reason": stopped,
        "budget": snapshot,
        "candidate_receipts": len(list((run / "candidates").glob("*.json"))),
    }
    write(run / f"acquisition-{time.time_ns()}.json", result)
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "command", choices=("prepare", "run", "replay", "report", "worker", "recover", "calibrate")
    )
    parser.add_argument("--directory", type=Path, required=True)
    parser.add_argument("--previous-run", type=Path)
    parser.add_argument("--geometry", choices=PROTOCOL["inputs"])
    parser.add_argument("--ion", choices=PROTOCOL["ions"])
    args = parser.parse_args(argv)
    run = args.directory.resolve()
    if args.command == "prepare":
        result = prepare(run, args.previous_run.resolve() if args.previous_run else None)
    elif args.command == "run":
        result = run_experiment(run)
    elif args.command == "worker":
        worker(run, args.geometry, args.ion)
        return 0
    elif args.command == "calibrate":
        budget = Budget(run / "budget.sqlite")
        try:
            result = calibrate(run, verify_frozen(run), budget)
        finally:
            budget.close()
    elif args.command == "recover":
        budget = Budget(run / "budget.sqlite")
        budget.recover()
        result = budget.snapshot()
        budget.close()
    else:
        from .report import report, replay

        result = report(run) if args.command == "report" else replay(run)
    print(json.dumps(result, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
