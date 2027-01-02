"""Pinned OpenMM preparation and explicitly counted conditional minimization."""

from pathlib import Path
import hashlib
import math
import time
import numpy as np
import gemmi
import openmm as mm
from openmm import app, unit
from scipy.optimize import minimize

FORCEFIELD = "charmm_polar_2023.xml"
IONS = {"K": ("POT", "K", 1), "Na": ("SOD", "Na", 1), "Ba": ("BA", "Ba", 2)}
REFERENCES = {
    "Na": {"distance_angstrom": 2.26, "energy_kcal_mol": -24.3},
    "K": {"distance_angstrom": 2.64, "energy_kcal_mol": -17.8},
    "Ba": {"distance_angstrom": 2.73, "energy_kcal_mol": -34.0},
}
REFERENCE_SOURCE = "https://pmc.ncbi.nlm.nih.gov/articles/PMC2838399/ table 2, parenthesized reference U_min and d_min"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def forcefield_path():
    return Path(app.__file__).parent / "data" / FORCEFIELD


def unit_vector(v):
    length = np.linalg.norm(v)
    if length < 1e-10:
        raise ValueError("DEGENERATE_GEOMETRY")
    return v / length


def selected_atoms(residue):
    groups = {}
    for atom in residue:
        if atom.element.is_hydrogen:
            continue
        groups.setdefault(atom.name, []).append(atom)
    return {
        name: sorted(atoms, key=lambda a: (-a.occ, a.altloc, a.serial))[0]
        for name, atoms in groups.items()
    }


def position(atom):
    return np.array([atom.pos.x, atom.pos.y, atom.pos.z], dtype=float)


def assembly(path):
    structure = gemmi.read_structure(str(path))
    eligible = []
    for spec in structure.assemblies:
        model = gemmi.make_assembly(spec, structure[0], gemmi.HowToNameCopiedChain.AddNumber)
        channels = []
        for chain in model:
            seq = {r.seqid.num: r for r in chain if r.het_flag == "A"}
            if [seq[n].name if n in seq else None for n in range(74, 81)] == [
                "THR",
                "THR",
                "VAL",
                "GLY",
                "TYR",
                "GLY",
                "ASP",
            ]:
                channels.append((chain.name, seq))
        if len(channels) == 4:
            eligible.append((spec, model, channels))
    if len(eligible) != 1:
        raise ValueError("ASSEMBLY_AMBIGUOUS_OR_MISSING")
    return eligible[0]


def extract(path):
    spec, model, channels = assembly(path)
    records, backbone, planes, heavy = [], [], {"inner": [], "outer": []}, []
    for chain_name, residues in sorted(channels):
        for number in range(74, 81):
            atoms = selected_atoms(residues[number])
            coords = {name: position(atom).tolist() for name, atom in atoms.items()}
            records.append(
                {
                    "chain": chain_name,
                    "number": number,
                    "name": residues[number].name,
                    "coordinates_angstrom": coords,
                    "source_atoms": {
                        name: {"serial": a.serial, "altloc": a.altloc, "occupancy": a.occ}
                        for name, a in atoms.items()
                    },
                }
            )
            heavy.extend(coords.values())
            for name in ("N", "CA", "C", "O"):
                backbone.append(
                    {"chain": chain_name, "number": number, "atom": name, "position": coords[name]}
                )
            if number == 75:
                planes["inner"].append(coords["OG1"])
            if number == 79:
                planes["outer"].append(coords["O"])
        # Heavy atoms of standard ACE and CT3 caps are inherited from adjacent peptide units.
        prev = selected_atoms(residues[73])
        nxt = selected_atoms(residues[81])
        records[-7]["cap"] = {
            "CAY": position(prev["CA"]).tolist(),
            "CY": position(prev["C"]).tolist(),
            "OY": position(prev["O"]).tolist(),
        }
        records[-1]["cap"] = {
            "NT": position(nxt["N"]).tolist(),
            "CAT": position(nxt["CA"]).tolist(),
        }
    waters = []
    coords = np.array(heavy)
    for chain in model:
        for residue in chain:
            if residue.name not in ("HOH", "WAT"):
                continue
            atoms = selected_atoms(residue)
            if "O" in atoms:
                p = position(atoms["O"])
                if np.min(np.linalg.norm(coords - p, axis=1)) <= 6.0:
                    # Symmetry can duplicate a water exactly on the rotation axis.
                    if not any(
                        np.linalg.norm(p - np.array(w["oxygen_angstrom"])) < 1e-5 for w in waters
                    ):
                        waters.append(
                            {
                                "chain": chain.name,
                                "residue": str(residue.seqid),
                                "oxygen_angstrom": p.tolist(),
                            }
                        )
    transforms = [
        {
            "chains": list(g.chains),
            "subchains": list(g.subchains),
            "operators": [
                {
                    "name": o.name,
                    "rotation": o.transform.mat.tolist(),
                    "translation": o.transform.vec.tolist(),
                }
                for o in g.operators
            ],
        }
        for g in spec.generators
    ]
    return {
        "source_sha256": sha(path),
        "assembly_id": spec.name,
        "assembly_transforms": transforms,
        "residues": records,
        "backbone": backbone,
        "planes": planes,
        "waters": waters,
        "boundary": "ACE/CT3 caps from adjacent residues; fixed protein heavy atoms; Asp80 deprotonated; isolated NoCutoff cluster",
    }


def load_forcefield():
    ff = app.ForceField(FORCEFIELD)
    for name, patch, new in (("THR", "ACE_0", "KCS_THR_ACE"), ("ASP", "CT3_1", "KCS_ASP_CT3")):
        template = ff._patches[patch].createPatchedTemplates([ff._templates[name]])[0]
        template.name = new
        ff.registerResidueTemplate(template)
    return ff


def initial_hydrogens(template, known):
    coordinates = {k: np.array(v) * 0.1 for k, v in known.items()}
    names = [a.name for a in template.atoms]
    neighbors = {name: [] for name in names}
    for i, j in template.bonds:
        neighbors[names[i]].append(names[j])
        neighbors[names[j]].append(names[i])
    hydrogens = [a for a in template.atoms if a.element == app.element.hydrogen]
    for parent in sorted({neighbors[h.name][0] for h in hydrogens}):
        hs = sorted(h.name for h in hydrogens if parent in neighbors[h.name])
        vectors = [
            unit_vector(coordinates[n] - coordinates[parent])
            for n in neighbors[parent]
            if n in coordinates
        ]
        if not vectors:
            raise ValueError("HYDROGEN_PARENT_GEOMETRY_MISSING")
        axis = unit_vector(-np.sum(vectors, axis=0))
        cross = np.eye(3)[np.argmin(np.abs(axis))]
        u = unit_vector(np.cross(axis, cross))
        v = np.cross(axis, u)
        element = template.atoms[names.index(parent)].element.symbol
        length = {"C": 0.109, "N": 0.101, "O": 0.096}[element]
        for i, h in enumerate(hs):
            if len(hs) == 1:
                direction = axis
            else:
                cosine = 1 / 3 if len(hs) == 3 else math.sqrt(1 / 3)
                phase = 2 * math.pi * i / len(hs)
                direction = cosine * axis + math.sqrt(1 - cosine * cosine) * (
                    math.cos(phase) * u + math.sin(phase) * v
                )
            coordinates[h] = coordinates[parent] + length * direction
    return coordinates


def add_template(topology, chain, template, known, positions, fixed, number, *, protein):
    residue = topology.addResidue(template.name, chain, str(number))
    coordinates = initial_hydrogens(template, known) if protein else known
    atoms = {}
    for atom in template.atoms:
        if atom.element is None:
            continue
        if atom.name not in coordinates:
            raise ValueError("REQUIRED_ATOM_MISSING:" + template.name + ":" + atom.name)
        a = topology.addAtom(atom.name, atom.element, residue)
        atoms[atom.name] = a
        positions.append(mm.Vec3(*coordinates[atom.name]))
        if protein and atom.element != app.element.hydrogen:
            fixed.append(a.index)
    for i, j in template.bonds:
        a, b = template.atoms[i].name, template.atoms[j].name
        if a in atoms and b in atoms:
            topology.addBond(atoms[a], atoms[b])
    return atoms


def build_cluster(extracted, ion):
    ff = load_forcefield()
    topology = app.Topology()
    positions = []
    fixed_old = []
    for chain_name in sorted({r["chain"] for r in extracted["residues"]}):
        chain = topology.addChain(chain_name)
        previous = None
        for row in (r for r in extracted["residues"] if r["chain"] == chain_name):
            name = (
                "KCS_THR_ACE"
                if row["number"] == 74
                else ("KCS_ASP_CT3" if row["number"] == 80 else row["name"])
            )
            template = ff._templates[name]
            atoms = add_template(
                topology,
                chain,
                template,
                {**row["coordinates_angstrom"], **row.get("cap", {})},
                positions,
                fixed_old,
                row["number"],
                protein=True,
            )
            if previous is not None:
                topology.addBond(previous["C"], atoms["N"])
            previous = atoms
    water_chain = topology.addChain("W")
    for i, water in enumerate(extracted["waters"]):
        oxygen = np.array(water["oxygen_angstrom"]) * 0.1
        angle = math.radians(104.52 / 2)
        h1 = oxygen + 0.09572 * np.array([math.sin(angle), 0, math.cos(angle)])
        h2 = oxygen + 0.09572 * np.array([-math.sin(angle), 0, math.cos(angle)])
        add_template(
            topology,
            water_chain,
            ff._templates["SWM4"],
            {"OH2": oxygen, "H1": h1, "H2": h2},
            positions,
            fixed_old,
            i + 1,
            protein=False,
        )
    ion_name, symbol, charge = IONS[ion]
    ion_chain = topology.addChain("I")
    t = ff._templates[ion_name]
    core = next(a.name for a in t.atoms if a.element is not None)
    add_template(
        topology,
        ion_chain,
        t,
        {core: np.mean(extracted["planes"]["inner"], axis=0) * 0.1},
        positions,
        fixed_old,
        1,
        protein=False,
    )
    modeller = app.Modeller(topology, positions * unit.nanometer)
    modeller.addExtraParticles(ff)
    system = ff.createSystem(
        modeller.topology,
        nonbondedMethod=app.NoCutoff,
        constraints=None,
        rigidWater=False,
        removeCMMotion=False,
    )
    fixed, ion_index, atom_records = [], None, []
    for a in modeller.topology.atoms():
        is_protein = a.residue.chain.id not in ("W", "I")
        if a.element is not None and (
            (is_protein and a.element != app.element.hydrogen) or a.residue.chain.id == "I"
        ):
            fixed.append(a.index)
        if a.residue.chain.id == "I" and a.element is not None:
            ion_index = a.index
        atom_records.append(
            {
                "index": a.index,
                "chain": a.residue.chain.id,
                "residue": a.residue.id,
                "name": a.name,
                "element": a.element.symbol if a.element else None,
            }
        )
    drude = next(f for f in system.getForces() if isinstance(f, mm.DrudeForce))
    drude_pairs = [
        [int(x) for x in drude.getParticleParameters(i)[:2]] for i in range(drude.getNumParticles())
    ]
    nonbonded = next(f for f in system.getForces() if isinstance(f, mm.NonbondedForce))
    actual_charge = sum(
        nonbonded.getParticleParameters(i)[0].value_in_unit(unit.elementary_charge)
        for i in range(system.getNumParticles())
    )
    if abs(actual_charge - (-4 + charge)) > 1e-6:
        raise ValueError("SYSTEM_CHARGE_MISMATCH")
    return system, {
        "positions_nm": np.array(modeller.positions.value_in_unit(unit.nanometer)).tolist(),
        "fixed_indices": fixed,
        "ion_index": ion_index,
        "ion": ion,
        "ion_charge": charge,
        "system_charge": actual_charge,
        "drude_pairs": drude_pairs,
        "atoms": atom_records,
        "water_count": len(extracted["waters"]),
    }


class EvaluationLimit(RuntimeError):
    pass


class Oracle:
    def __init__(self, system, platform, properties, debit, deadline):
        self.system = system
        self.debit = debit
        self.deadline = deadline
        self.evaluations = 0
        self.integrator = mm.VerletIntegrator(0.001)
        resolved = properties
        if platform == "OpenCL":
            from .opencl import resolve
            resolved = resolve(properties)
        backend = mm.Platform.getPlatformByName(platform)
        self.context = mm.Context(system, self.integrator, backend, resolved)
        self.platform_binding = {"platform": platform, "requested_identity": dict(properties), "resolved_properties": dict(resolved)}
        if platform == "OpenCL":
            actual = {key: backend.getPropertyValue(self.context, key) for key in ("DeviceName", "OpenCLPlatformName")}
            if any(actual[key] != properties[key] for key in actual):
                raise ValueError("OPENCL_IDENTITY_CHANGED_DURING_CONTEXT_CREATION")
            self.platform_binding["actual_identity"] = actual

    def evaluate(self, positions):
        if time.monotonic() >= self.deadline:
            raise EvaluationLimit("DEADLINE")
        self.debit()
        self.evaluations += 1
        self.context.setPositions(positions * unit.nanometer)
        self.context.computeVirtualSites()
        state = self.context.getState(getEnergy=True, getForces=True)
        energy = state.getPotentialEnergy().value_in_unit(unit.kilojoule_per_mole)
        force = np.array(
            state.getForces(asNumpy=True).value_in_unit(unit.kilojoule_per_mole / unit.nanometer)
        )
        if not math.isfinite(energy) or not np.isfinite(force).all():
            raise ValueError("NONFINITE_ENERGY_OR_FORCE")
        return energy, force

    def close(self):
        del self.context
        del self.integrator


def minimize_candidate(oracle, prepared, coordinate_angstrom, limit=500):
    positions = np.array(prepared["positions_nm"], dtype=float)
    ion = prepared["ion_index"]
    positions[ion] = np.array(coordinate_angstrom) * 0.1
    for d, p in prepared["drude_pairs"]:
        positions[d] = positions[p]
    fixed = set(prepared["fixed_indices"])
    mobile = np.array(
        [i for i in range(len(positions)) if i not in fixed and not oracle.system.isVirtualSite(i)]
    )
    drudes = {d for d, _ in prepared["drude_pairs"]}
    scale = np.array([0.05 if i in drudes else 1.0 for i in mobile])[:, None]
    start = oracle.evaluations
    last = {}
    started = time.monotonic()

    def objective(x):
        if oracle.evaluations - start >= limit:
            raise EvaluationLimit("CANDIDATE_EVALUATION_LIMIT")
        positions[mobile] = x.reshape((-1, 3)) * scale
        energy, force = oracle.evaluate(positions)
        gradient = -force[mobile]
        last.update(
            energy=energy,
            positions=positions.copy(),
            rms=float(np.sqrt(np.mean(gradient * gradient))),
        )
        return energy, (gradient * scale).ravel()

    failure = None
    try:
        result = minimize(
            objective,
            (positions[mobile] / scale).ravel(),
            jac=True,
            method="L-BFGS-B",
            options={
                "maxfun": limit,
                "maxiter": limit,
                "maxls": 30,
                "ftol": 1e-12,
                "gtol": 0.05,
                "maxcor": 20,
            },
        )
        failure = None if result.success else str(result.message)
    except (EvaluationLimit, ValueError) as error:
        failure = str(error)
    displacement = max(
        (
            float(
                np.linalg.norm(
                    last.get("positions", positions)[d] - last.get("positions", positions)[p]
                )
            )
            for d, p in prepared["drude_pairs"]
        ),
        default=0,
    )
    converged = failure is None and last.get("rms", float("inf")) <= 10.0 and displacement <= 0.02
    return {
        "status": "CONVERGED" if converged else "NONCONVERGED",
        "energy_kj_mol": last.get("energy") if converged else None,
        "diagnostic_last_energy_kj_mol": last.get("energy"),
        "rms_force_kj_mol_nm": last.get("rms"),
        "maximum_drude_displacement_nm": displacement,
        "failure": failure or (None if converged else "GRADIENT_OR_POLARIZATION_LIMIT"),
        "evaluations": oracle.evaluations - start,
        "elapsed_seconds": time.monotonic() - started,
        "final_positions_nm": last.get("positions", positions).tolist(),
    }


def dimer_system(ion):
    ff = load_forcefield()
    top = app.Topology()
    pos = []
    fixed = []
    angle = math.radians(104.52 / 2)
    add_template(
        top,
        top.addChain("W"),
        ff._templates["SWM4"],
        {
            "OH2": np.zeros(3),
            "H1": 0.09572 * np.array([math.sin(angle), 0, math.cos(angle)]),
            "H2": 0.09572 * np.array([-math.sin(angle), 0, math.cos(angle)]),
        },
        pos,
        fixed,
        1,
        protein=False,
    )
    name, symbol, charge = IONS[ion]
    t = ff._templates[name]
    core = next(a.name for a in t.atoms if a.element is not None)
    add_template(
        top, top.addChain("I"), t, {core: np.array([0, 0, -0.27])}, pos, fixed, 1, protein=False
    )
    mod = app.Modeller(top, pos * unit.nanometer)
    mod.addExtraParticles(ff)
    system = ff.createSystem(
        mod.topology,
        nonbondedMethod=app.NoCutoff,
        constraints=None,
        rigidWater=False,
        removeCMMotion=False,
    )
    force = next(f for f in system.getForces() if isinstance(f, mm.DrudeForce))
    pairs = [
        [int(v) for v in force.getParticleParameters(i)[:2]] for i in range(force.getNumParticles())
    ]
    atoms = list(mod.topology.atoms())
    return system, {
        "positions_nm": np.array(mod.positions.value_in_unit(unit.nanometer)).tolist(),
        "fixed_indices": [a.index for a in atoms if a.element is not None],
        "ion_index": next(
            a.index for a in atoms if a.residue.chain.id == "I" and a.element is not None
        ),
        "drude_pairs": pairs,
    }
