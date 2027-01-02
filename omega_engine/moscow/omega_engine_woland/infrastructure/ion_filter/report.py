"""Separate held-out structural scoring and finite oracle-query analysis."""

import itertools
import statistics
import time
import urllib.request
import numpy as np
from .common import canonical, digest, read, write, verify_frozen
from .chemistry import assembly, selected_atoms, position, IONS
from .budget import Budget


def check_receipt(value):
    copy = dict(value)
    claimed = copy.pop("receipt_digest", None)
    if digest(canonical(copy)) != claimed:
        raise ValueError("RECEIPT_DIGEST_MISMATCH")


def candidate_rows(run, manifest):
    rows = {}
    for geometry in ("1K4C", "1K4D"):
        candidates = read(run / f"{geometry}-candidates.json")
        for ion in ("K", "Na", "Ba"):
            condition = []
            for candidate in candidates:
                path = run / "candidates" / f"{geometry}-{ion}-{candidate['id']:03d}.json"
                if not path.exists():
                    condition.append(None)
                    continue
                row = read(path)
                check_receipt(row)
                if (
                    row["geometry"] != geometry
                    or row["ion"] != ion
                    or row["ion_charge"] != IONS[ion][2]
                    or row["candidate"] != candidate
                    or row["manifest_digest"] != manifest["manifest_digest"]
                    or row["prepared_sha256"]
                    != digest((run / f"{geometry}-{ion}-prepared.json").read_bytes())
                ):
                    raise ValueError("CANDIDATE_BINDING_MISMATCH")
                if "positions_file" in row:
                    positions = (run / row["positions_file"]).resolve()
                    if (
                        not positions.is_relative_to(run)
                        or digest(positions.read_bytes()) != row["positions_sha256"]
                    ):
                        raise ValueError("POSITION_BINDING_MISMATCH")
                condition.append(row)
            rows[geometry + "-" + ion] = condition
    return rows


def analyze_search(run, rows):
    from .runner import native

    results = {}
    budgets = (8, 16, 32, 64, 128, 160)
    for key, condition in rows.items():
        geometry, ion = key.split("-")
        candidates = read(run / f"{geometry}-candidates.json")
        values = [
            r["energy_kj_mol"] if r and r["status"] == "CONVERGED" else None for r in condition
        ]
        text = "\n".join(
            " ".join(
                map(
                    str,
                    [
                        c["id"],
                        *c["position_angstrom"],
                        int(c["admissible"]),
                        values[c["id"]] if values[c["id"]] is not None else "NA",
                    ],
                )
            )
            for c in candidates
        )
        raw = native(run / "ion_filter_native.exe", "search", text)
        minimum = min((v for v in values if v is not None), default=None)
        methods = {}
        for trace in raw["runs"]:
            hit = next(
                (
                    n + 1
                    for n, index in enumerate(trace["queries"])
                    if values[index] is not None
                    and minimum is not None
                    and values[index] <= minimum + 1
                ),
                None,
            )
            trace["first_hit_query"] = hit
            trace["success_at_budget"] = {str(b): hit is not None and hit <= b for b in budgets}
            trace["recovered_basin_representatives_at_budget"] = {
                str(b): [i for i in raw["basins"] if i in trace["queries"][:b]] for b in budgets
            }
            trace["numerical_missing_queries"] = sum(values[i] is None for i in trace["queries"])
            methods.setdefault(trace["method"], []).append(trace)
        metrics = {
            method: {
                "median_queries_to_target": statistics.median(
                    [t["first_hit_query"] for t in traces if t["first_hit_query"] is not None]
                )
                if minimum is not None
                else None,
                "success_at_budget": {
                    str(b): sum(t["success_at_budget"][str(b)] for t in traces) for b in budgets
                },
            }
            for method, traces in methods.items()
        }
        strongest = min(
            ("random", "space_filling"),
            key=lambda m: (
                metrics[m]["median_queries_to_target"] if minimum is not None else float("inf")
            ),
        )
        reduction = (
            (
                1
                - metrics["omega"]["median_queries_to_target"]
                / metrics[strongest]["median_queries_to_target"]
            )
            if minimum is not None
            else None
        )
        no_lower = all(
            metrics["omega"]["success_at_budget"][str(b)]
            >= metrics[strongest]["success_at_budget"][str(b)]
            for b in budgets
        )
        eligible = sum(c["admissible"] for c in candidates)
        converged = sum(v is not None for v in values)
        results[key] = {
            "converged": converged,
            "admissible": eligible,
            "recorded": sum(r is not None for r in condition),
            "minimum_kj_mol": minimum,
            "coverage": "COMPLETE" if converged == eligible else "COVERED_SUBSET_ONLY",
            "methods": metrics,
            "strongest_baseline": strongest,
            "median_query_reduction": reduction,
            "efficiency_target_met_on_covered_subset": bool(
                reduction is not None and reduction >= 0.25 and no_lower
            ),
            "basins": [
                {
                    "candidate_id": i,
                    "position_angstrom": candidates[i]["position_angstrom"],
                    "relative_energy_kj_mol": values[i] - minimum,
                    "provisional": converged != eligible,
                }
                for i in raw["basins"]
            ],
            "paired_query_differences_omega_minus_baseline": [
                a["first_hit_query"] - b["first_hit_query"]
                if a["first_hit_query"] is not None and b["first_hit_query"] is not None
                else None
                for a, b in zip(methods["omega"], methods[strongest])
            ],
            "basin_recovery_definition": "query the finite local-minimum representative; provisional if neighbors are missing",
            "traces": raw["runs"],
        }
    return results


def kabsch(moving, target):
    cm = moving.mean(axis=0)
    ct = target.mean(axis=0)
    u, _, vt = np.linalg.svd((moving - cm).T @ (target - ct))
    correction = np.eye(3)
    correction[2, 2] = np.linalg.det(u @ vt)
    rotation = u @ correction @ vt
    translation = ct - cm @ rotation
    rms = float(np.sqrt(np.mean(np.sum((moving @ rotation + translation - target) ** 2, axis=1))))
    return rotation, translation, rms


def observed_sites(path):
    spec, model, channels = assembly(path)
    proteins = {}
    centers = {name: [] for name in ("S4", "S3", "S2", "S1", "S0")}
    for chain, residues in sorted(channels):
        atoms = {n: selected_atoms(residues[n]) for n in range(74, 81)}
        proteins[chain] = np.array(
            [position(atoms[n][name]) for n in range(74, 81) for name in ("N", "CA", "C", "O")]
        )
        for site, pairs in {
            "S4": ((75, "OG1"), (75, "O")),
            "S3": ((75, "O"), (76, "O")),
            "S2": ((76, "O"), (77, "O")),
            "S1": ((77, "O"), (78, "O")),
            "S0": ((78, "O"), (79, "O")),
        }.items():
            centers[site].extend(position(atoms[n][a]) for n, a in pairs)
    centers = {k: np.mean(v, axis=0) for k, v in centers.items()}
    observations = []
    for chain in model:
        for residue in chain:
            for atom in residue:
                if atom.element.name != "Ba" or atom.occ <= 0:
                    continue
                p = position(atom)
                site = min(centers, key=lambda k: np.linalg.norm(p - centers[k]))
                if np.linalg.norm(p - centers[site]) > 3:
                    continue
                if any(
                    np.linalg.norm(p - np.array(o["position_angstrom"])) < 0.1 for o in observations
                ):
                    continue
                observations.append(
                    {
                        "site": site,
                        "position_angstrom": p.tolist(),
                        "occupancy": atom.occ,
                        "source_chain": chain.name,
                        "source_residue": str(residue.seqid),
                    }
                )
    return proteins, observations, spec.name


def score_structures(run, search):
    scores = []
    for geometry in ("1K4C", "1K4D"):
        ext = read(run / f"{geometry}-geometry.json")
        chain_names = sorted({r["chain"] for r in ext["backbone"]})
        target = np.array(
            [r["position"] for ch in chain_names for r in ext["backbone"] if r["chain"] == ch]
        )
        for name in ("6W0A", "6W0B", "6W0C", "6W0D", "6W0E"):
            path = run / "scoring" / f"{name}.cif"
            if not path.exists():
                scores.append(
                    {"input": geometry, "reference": name, "status": "SCORING_SOURCE_UNAVAILABLE"}
                )
                continue
            proteins, observations, assembly_id = observed_sites(path)
            alignments = []
            for order in itertools.permutations(sorted(proteins)):
                rotation, translation, rms = kabsch(
                    np.concatenate([proteins[ch] for ch in order]), target
                )
                alignments.append((rms, order, rotation, translation))
            rms, order, rotation, translation = min(alignments, key=lambda r: (r[0], r[1]))
            basins = search[geometry + "-Ba"]["basins"]
            entries = []
            for observation in observations:
                aligned = np.array(observation["position_angstrom"]) @ rotation + translation
                distances = [
                    float(np.linalg.norm(aligned - np.array(b["position_angstrom"])))
                    for b in basins
                ]
                entries.append(
                    {
                        **observation,
                        "aligned_position_angstrom": aligned.tolist(),
                        "nearest_predicted_basin_distance_angstrom": min(distances, default=None),
                        "all_basin_distances_angstrom": distances,
                    }
                )
            scores.append(
                {
                    "input": geometry,
                    "reference": name,
                    "source_sha256": digest(path.read_bytes()),
                    "assembly_id": assembly_id,
                    "status": "SCORED",
                    "protein_alignment_rmsd_angstrom": rms,
                    "chain_permutation": list(order),
                    "rotation": rotation.tolist(),
                    "translation": translation.tolist(),
                    "observations": entries,
                }
            )
    primary = [
        o["nearest_predicted_basin_distance_angstrom"]
        for row in scores
        if row["input"] == "1K4D" and row["status"] == "SCORED"
        for o in row["observations"]
        if o["site"] == "S4" and o["nearest_predicted_basin_distance_angstrom"] is not None
    ]
    median = statistics.median(primary) if primary else None
    return {
        "rows": scores,
        "primary_median_distance_angstrom": median,
        "primary_observations": len(primary),
        "primary_geometry_target_met": bool(median is not None and median <= 1.5),
        "sensitivity": {str(t): bool(median is not None and median <= t) for t in (1.0, 1.5, 2.0)},
        "scope": "related structures are repeated observations, not independent experimental replicates; no ion coordinates used for alignment",
    }


def assemble_report(run):
    manifest = verify_frozen(run)
    rows = candidate_rows(run, manifest)
    search = analyze_search(run, rows)
    calibration = (
        read(run / "calibration.json")
        if (run / "calibration.json").exists()
        else {
            "status": "MODEL_UNVALIDATED",
            "failure": "CALIBRATION_INCOMPLETE",
            "manifest_digest": manifest["manifest_digest"],
            "receipt_digest": None,
        }
    )
    if calibration["receipt_digest"] is not None:
        check_receipt(calibration)
    if calibration["manifest_digest"] != manifest["manifest_digest"]:
        raise ValueError("CALIBRATION_BINDING_MISMATCH")
    scoring = score_structures(run, search)
    complete = all(v["recorded"] == 160 for v in search.values())
    numerical_complete = all(v["coverage"] == "COMPLETE" for v in search.values())
    physical = (
        calibration["status"] == "MODEL_SCREEN_PASSED"
        and search["1K4D-Ba"]["coverage"] == "COMPLETE"
        and scoring["primary_geometry_target_met"]
    )
    return {
        "schema_version": "woland.kcsa-binding-report.v1",
        "authority_effect": "None",
        "admission": "Unadmitted",
        "manifest_digest": manifest["manifest_digest"],
        "status": "COMPLETED" if complete else "INCOMPLETE",
        "recorded_candidates": sum(v["recorded"] for v in search.values()),
        "converged_candidates": sum(v["converged"] for v in search.values()),
        "model_status": calibration["status"],
        "numerical_coverage_complete": numerical_complete,
        "physical_prediction_gate_passed": physical,
        "physical_gate_scope": "pilot geometric criterion and model screen only; no thermodynamic or transport claim",
        "search": search,
        "structural_scoring": scoring,
        "calibration_digest": calibration["receipt_digest"],
        "all_conditions_efficiency_target_met": numerical_complete
        and all(v["efficiency_target_met_on_covered_subset"] for v in search.values()),
        "backend_evaluations_in_candidates": sum(
            r.get("evaluations", 0) for condition in rows.values() for r in condition if r
        ),
        "new_paid_api_calls": 0,
        "cloud_cost_usd": 0,
    }


def plots(run, report):
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, axes = plt.subplots(2, 3, figsize=(14, 7), sharex=False)
    for axis, (name, data) in zip(axes.flat, report["search"].items()):
        geometry, ion = name.split("-")
        candidates = read(run / f"{geometry}-candidates.json")
        values = []
        x = []
        for axial in range(32):
            energies = []
            for c in candidates[axial * 5 : axial * 5 + 5]:
                p = run / "candidates" / f"{name}-{c['id']:03d}.json"
                if p.exists():
                    row = read(p)
                    if row["energy_kj_mol"] is not None:
                        energies.append(row["energy_kj_mol"])
            x.append(axial)
            values.append(min(energies) - data["minimum_kj_mol"] if energies else np.nan)
        axis.plot(x, values, "o-", markersize=3)
        axis.set_title(f"{name}: {data['converged']}/{data['admissible']} converged")
        axis.set_xlabel("Axial grid index")
        axis.set_ylabel("Relative conditional energy (kJ/mol)")
        axis.grid(alpha=0.2)
    fig.suptitle("KcsA finite-grid potential energies; missing values are not interpolated")
    fig.tight_layout()
    fig.savefig(run / "energy-profiles.png", dpi=160)
    plt.close(fig)
    fig, axis = plt.subplots(figsize=(11, 5))
    labels = list(report["search"])
    x = np.arange(len(labels))
    width = 0.23
    for j, method in enumerate(("random", "space_filling", "omega")):
        values = [
            report["search"][label]["methods"][method]["median_queries_to_target"]
            if report["search"][label]["methods"][method]["median_queries_to_target"] is not None
            else np.nan
            for label in labels
        ]
        axis.bar(x + (j - 1) * width, values, width, label=method)
    axis.set_xticks(x, labels)
    axis.set_ylabel("Median oracle queries to within 1 kJ/mol")
    axis.legend()
    axis.set_title("Finite-table search; incomplete conditions are restricted to covered values")
    fig.tight_layout()
    fig.savefig(run / "search-comparison.png", dpi=160)
    plt.close(fig)


def report(run):
    verify_frozen(run)
    if (run / "report.json").exists():
        raise ValueError("REPORT_ALREADY_EXISTS")
    # Predictions are fixed before any held-out download or scoring.
    rows = candidate_rows(run, verify_frozen(run))
    search_started = time.perf_counter()
    predictions = analyze_search(run, rows)
    search_seconds = time.perf_counter() - search_started
    prediction_path = run / "predictions-before-scoring.json"
    if prediction_path.exists():
        if read(prediction_path) != predictions:
            raise ValueError("PREDICTIONS_CHANGED_AFTER_SCORING")
    else:
        write(prediction_path, predictions)
    for name in ("6W0A", "6W0B", "6W0C", "6W0D", "6W0E"):
        path = run / "scoring" / f"{name}.cif"
        path.parent.mkdir(exist_ok=True)
        if not path.exists():
            try:
                data = urllib.request.urlopen(
                    f"https://files.rcsb.org/download/{name}.cif", timeout=45
                ).read()
                path.write_bytes(data)
            except Exception as error:
                failure_path = run / "scoring" / f"{name}-failure.json"
                if not failure_path.exists():
                    write(failure_path, {"failure": str(error)})
    budget = Budget(run / "budget.sqlite")
    with budget.session():
        result = assemble_report(run)
        plots(run, result)
    result["physical_acquisition_seconds"] = sum(
        r.get("elapsed_seconds", 0) for values in rows.values() for r in values if r
    )
    result["table_search_seconds"] = search_seconds
    result["budget"] = budget.snapshot()
    budget.close()
    result["artifacts"] = {
        p.relative_to(run).as_posix(): digest(p.read_bytes())
        for p in sorted(run.rglob("*"))
        if p.is_file() and p.name not in ("budget.sqlite", "budget.sqlite-wal", "budget.sqlite-shm")
    }
    result["receipt_digest"] = digest(canonical(result))
    write(run / "report.json", result)
    return {
        k: result[k]
        for k in (
            "status",
            "recorded_candidates",
            "converged_candidates",
            "model_status",
            "physical_prediction_gate_passed",
            "all_conditions_efficiency_target_met",
            "budget",
            "receipt_digest",
        )
    }


def replay(run):
    recorded = read(run / "report.json")
    check_receipt(recorded)
    for name, value in recorded["artifacts"].items():
        path = (run / name).resolve()
        if not path.is_relative_to(run) or digest(path.read_bytes()) != value:
            raise ValueError("EVIDENCE_HASH_MISMATCH:" + name)
    recomputed = assemble_report(run)
    for key, value in recomputed.items():
        if recorded[key] != value:
            raise ValueError("REPLAY_RESULT_MISMATCH:" + key)
    if read(run / "predictions-before-scoring.json") != recomputed["search"]:
        raise ValueError("PREDICTION_CUSTODY_MISMATCH")
    return {
        "status": "REPLAYED",
        "recorded_candidates": recorded["recorded_candidates"],
        "converged_candidates": recorded["converged_candidates"],
        "receipt_digest": recorded["receipt_digest"],
        "new_backend_evaluations": 0,
        "new_paid_api_calls": 0,
    }
