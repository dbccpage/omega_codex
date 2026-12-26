#!/usr/bin/env python3
"""Reproducible axiom audit for PO->Aleph staged canonical modules (PR #1531 repair).

Compiles the 7 staged modules in dependency order against supplied dependency
oleans, then runs a generated Lean verification file with `#check` and
`#print axioms` for every manifest theorem. Fails (exit 1) on a duplicate or
unresolvable manifest name, a missing report, sorryAx, or any axiom outside
{propext, Classical.choice, Quot.sound}. No Mathlib, Lean core only.

Manifest scope (151): every PR-introduced theorem in the 7 modules, derived
from the elaborated Lean environment (module-index enumeration of theorem
constants, generated/field theorems excluded), not source regex. Composition:
prior dedup union 138 (Slice C 93 + Slice B 44 + CycleQuotient
weighted_cycle_zero_edge_collapses_quotient; pairwise overlaps 0) + 13 repair
theorems (3 FiberDescentClassifier, 10 ObserverDynamicsSeparation). The 55
pre-existing gauge-owner theorems are out of manifest scope; whole-file
coverage is 206 user theorems. Dependency oleans are copied, never symlinked,
into a fresh build directory.

Usage (in repo):  python3 check_axiom_audit.py --source-root fm/lean \
    --dep-lean-path fm/lean/.lake/build/lib/lean --out-dir /tmp/audit
Usage (staging):  --source-root <stage>/fm/lean --dep-lean-path <dir with Aleph/*.olean> ...
Dependency oleans must come from `lake build Aleph` on the exact tree for an
aggregate claim; assembled-closure oleans only support an assembled claim.
"""
import argparse, collections, hashlib, os, pathlib, re, shutil, subprocess, sys

MODULES = [  # dependency order; import name, source file under <source-root>/Aleph/
 ("Aleph.\u00ab0.4.1.11.0.MaximalGaugeEndpoint\u00bb", "0.4.1.11.0.MaximalGaugeEndpoint.lean"),
 ("Aleph.\u00ab0.4.1.12.1.PlanarRotationGauge\u00bb", "0.4.1.12.1.PlanarRotationGauge.lean"),
 ("Aleph.\u00ab0.4.1.12.2.CycleQuotient\u00bb", "0.4.1.12.2.CycleQuotient.lean"),
 ("Aleph.\u00ab0.4.1.6.0.SignedCoordinateGauge\u00bb", "0.4.1.6.0.SignedCoordinateGauge.lean"),
 ("Aleph.\u00ab0.2.3.1.8.FiberDescentClassifier\u00bb", "0.2.3.1.8.FiberDescentClassifier.lean"),
 ("Aleph.\u00ab0.4.1.13.11.CoveringHigherSynthesis\u00bb", "0.4.1.13.11.CoveringHigherSynthesis.lean"),
 ("Aleph.\u00ab0.4.2.11.0.ObserverDynamicsSeparation\u00bb", "0.4.2.11.0.ObserverDynamicsSeparation.lean"),
]
NAMES = [
 'Aleph.Discovery.FiberDescent.adequate_of_selected_comp_all_inner',
 'Aleph.Discovery.FiberDescent.admissible_iff_refines_joint',
 'Aleph.Discovery.FiberDescent.admissible_separates_demand',
 'Aleph.Discovery.FiberDescent.ambient_factors_iff_kernelLe_and_nonempty',
 'Aleph.Discovery.FiberDescent.descent_classifier',
 'Aleph.Discovery.FiberDescent.descent_unique_applied',
 'Aleph.Discovery.FiberDescent.directed_not_obstruction_applied',
 'Aleph.Discovery.FiberDescent.dyn_ambient_factors_iff',
 'Aleph.Discovery.FiberDescent.dyn_empty_ambient_boundary',
 'Aleph.Discovery.FiberDescent.dyn_fiberLaw_not_necessary',
 'Aleph.Discovery.FiberDescent.dyn_joint_coarsest',
 'Aleph.Discovery.FiberDescent.dyn_kernelLe_iff_fiberConstant',
 'Aleph.Discovery.FiberDescent.dyn_kernelLe_iff_realized_decode',
 'Aleph.Discovery.FiberDescent.dyn_kernelLe_iterate_of_static_of_fiberLaw',
 'Aleph.Discovery.FiberDescent.dyn_kernelLe_of_findObstruction_none_representatives',
 'Aleph.Discovery.FiberDescent.dyn_kernelLe_of_static_of_fiberLaw',
 'Aleph.Discovery.FiberDescent.dyn_no_obstruction_iff',
 'Aleph.Discovery.FiberDescent.dyn_nonsurjective_decoder_not_unique',
 'Aleph.Discovery.FiberDescent.dyn_not_kernelLe_of_findObstruction_some',
 'Aleph.Discovery.FiberDescent.dyn_not_static_countermodel',
 'Aleph.Discovery.FiberDescent.fiber_law_of_selected_comp_all_inner',
 'Aleph.Discovery.FiberDescent.findObstruction_complete',
 'Aleph.Discovery.FiberDescent.findObstruction_nil_boundary',
 'Aleph.Discovery.FiberDescent.findObstruction_none',
 'Aleph.Discovery.FiberDescent.findObstruction_none_not_covering_countermodel',
 'Aleph.Discovery.FiberDescent.findObstruction_singleton_none',
 'Aleph.Discovery.FiberDescent.findObstruction_some',
 'Aleph.Discovery.FiberDescent.findPartner_complete',
 'Aleph.Discovery.FiberDescent.findPartner_none',
 'Aleph.Discovery.FiberDescent.findPartner_some',
 'Aleph.Discovery.FiberDescent.induced_unique_on_image_applied',
 'Aleph.Discovery.FiberDescent.joint_admissible',
 'Aleph.Discovery.FiberDescent.joint_coarsest_admissible',
 'Aleph.Discovery.FiberDescent.joint_coarsest_cost_minimal_of_monotone_cost',
 'Aleph.Discovery.FiberDescent.joint_coarsest_not_cost_minimal_countermodel',
 'Aleph.Discovery.FiberDescent.joint_coarsest_not_literal_unique',
 'Aleph.Discovery.FiberDescent.joint_coarsest_realized_alphabet_exceeds_report',
 'Aleph.Discovery.FiberDescent.joint_kernel_eq_of_admissible_of_joint_refines',
 'Aleph.Discovery.FiberDescent.joint_kernel_eq_of_kernelLe',
 'Aleph.Discovery.FiberDescent.joint_least_informative_admissible',
 'Aleph.Discovery.FiberDescent.joint_least_obstruction_removing',
 'Aleph.Discovery.FiberDescent.joint_not_globally_least_countermodel',
 'Aleph.Discovery.FiberDescent.joint_obstruction_removing',
 'Aleph.Discovery.FiberDescent.joint_separates_iff',
 'Aleph.Discovery.FiberDescent.joint_static_not_dyn_countermodel',
 'Aleph.Discovery.FiberDescent.joint_strictly_finer_at_obstruction',
 'Aleph.Discovery.FiberDescent.kernelLe_iff_fiberConstant',
 'Aleph.Discovery.FiberDescent.kernelLe_iff_realized_decode',
 'Aleph.Discovery.FiberDescent.kernelLe_iff_recoverable',
 'Aleph.Discovery.FiberDescent.kernelLe_iff_refines',
 'Aleph.Discovery.FiberDescent.kernelLe_iff_subtype_decoder',
 'Aleph.Discovery.FiberDescent.kernelLe_of_findObstruction_none_cover',
 'Aleph.Discovery.FiberDescent.kernelLe_of_findObstruction_none_representatives',
 'Aleph.Discovery.FiberDescent.kernelLe_of_obstructionIn_false_representatives',
 'Aleph.Discovery.FiberDescent.mistake_iff_O',
 'Aleph.Discovery.FiberDescent.obstructionIn_eq_true_iff_findObstruction_some',
 'Aleph.Discovery.FiberDescent.quotient_descent_iff_and_unique',
 'Aleph.Discovery.FiberDescent.representatives_of_cover',
 'Aleph.Discovery.FiberDescent.representatives_strictly_weaker',
 'Aleph.Discovery.FiberDescent.restricted_search_not_universal_int',
 'Aleph.Discovery.FiberDescent.selected_comp_single_inner_not_enough_T2',
 'Aleph.Discovery.FiberDescent.static_not_dyn_countermodel',
 'Aleph.Discovery.FiberDescent.surjective_of_unique_descent',
 'Aleph.MaximalGaugeEndpoint.compat_comp',
 'Aleph.MaximalGaugeEndpoint.compat_not_literal_unique',
 'Aleph.MaximalGaugeEndpoint.compat_scale',
 'Aleph.MaximalGaugeEndpoint.greatest_monoid_least_gauge_class',
 'Aleph.MaximalGaugeEndpoint.maximal_admissible_not_greatest',
 'Aleph.PlanarRotationGauge.l1Gauge2_quarterTurn_invariant',
 'Aleph.PlanarRotationGauge.l1Gauge2_reflection_invariant',
 'Aleph.PlanarRotationGauge.maxGauge2_quarterTurn_invariant',
 'Aleph.PlanarRotationGauge.maxGauge2_reflection_invariant',
 'Aleph.PlanarRotationGauge.quarterTurn_invariance_not_select',
 'Aleph.CycleQuotient.empty_cycle_circulation_zero',
 'Aleph.CycleQuotient.weighted_cycle_zero_edge_collapses_quotient',
 'Aleph.CycleQuotient.weighted_cycle_zero_weight_not_faithful',
 'Aleph.CycleQuotient.weighted_quotient_faithful_needs_positive',
 'Aleph.CoveringHigher.bell_local_green_global_red',
 'Aleph.CoveringHigher.cap_search_none_is_family_exact',
 'Aleph.CoveringHigher.cap_search_none_not_universal_outside_family',
 'Aleph.CoveringHigher.cap_search_none_perm_invariant',
 'Aleph.CoveringHigher.cech_cocycle_without_generic_h2',
 'Aleph.CoveringHigher.coefficient_dependence_of_exactness',
 'Aleph.CoveringHigher.complementary_projection_dynamics',
 'Aleph.CoveringHigher.context_graph_boundary_exactness',
 'Aleph.CoveringHigher.cycle_family_local_green_global_red',
 'Aleph.CoveringHigher.finite_support_defect_criterion',
 'Aleph.CoveringHigher.flatness_is_the_triple_condition',
 'Aleph.CoveringHigher.graded_square_fence',
 'Aleph.CoveringHigher.hollow_vs_filled_triangle',
 'Aleph.CoveringHigher.holonomy_exactness',
 'Aleph.CoveringHigher.noncommuting_idempotents',
 'Aleph.CoveringHigher.pairwise_agree_glues',
 'Aleph.CoveringHigher.pairwise_satisfiable_not_joint',
 'Aleph.CoveringHigher.payload_green_curvature_red',
 'Aleph.CoveringHigher.product_projector_dynamics',
 'Aleph.CoveringHigher.restricted_representatives_strictly_weaker',
 'Aleph.CoveringHigher.restricted_search_none_of_representatives',
 'Aleph.CoveringHigher.restricted_search_not_covering_countermodel',
 'Aleph.CoveringHigher.retraction_defect_separation',
 'Aleph.CoveringHigher.zero_residual_is_not_demand_fidelity',
 'Aleph.SignedCoordinateGauge.coordWeighted_basis',
 'Aleph.SignedCoordinateGauge.coordWeighted_eq_zero_of_forall_zero',
 'Aleph.SignedCoordinateGauge.coordWeighted_weights_unique',
 'Aleph.ObserverDynamicsSeparation.abs_det_orientation_blind',
 'Aleph.ObserverDynamicsSeparation.adaptive_refinement_separates',
 'Aleph.ObserverDynamicsSeparation.asserted_certificate_not_authority',
 'Aleph.ObserverDynamicsSeparation.axisProj_idempotent',
 'Aleph.ObserverDynamicsSeparation.budget_exhaustion_not_impossibility',
 'Aleph.ObserverDynamicsSeparation.checked_certificate_accepts_valid',
 'Aleph.ObserverDynamicsSeparation.checked_certificate_rejects_violation',
 'Aleph.ObserverDynamicsSeparation.checked_certificate_sound',
 'Aleph.ObserverDynamicsSeparation.dyn_adequate_iff_kernelLe_comp',
 'Aleph.ObserverDynamicsSeparation.dyn_adequate_iff_no_collision',
 'Aleph.ObserverDynamicsSeparation.dyn_adequate_iff_no_obstruction',
 'Aleph.ObserverDynamicsSeparation.dyn_coarsest_admissible_repair',
 'Aleph.ObserverDynamicsSeparation.dyn_decoder_iff_kernelLe_comp_and_nonempty',
 'Aleph.ObserverDynamicsSeparation.dyn_decoder_not_unique_int',
 'Aleph.ObserverDynamicsSeparation.dyn_decoder_of_restricted_representatives',
 'Aleph.ObserverDynamicsSeparation.dyn_decoder_of_static_of_report_preserving',
 'Aleph.ObserverDynamicsSeparation.dyn_empty_no_ambient_decoder',
 'Aleph.ObserverDynamicsSeparation.dyn_fiberConstant_of_decoder',
 'Aleph.ObserverDynamicsSeparation.dyn_kernelLe_not_static_kernelLe',
 'Aleph.ObserverDynamicsSeparation.dyn_kernelLe_of_static_kernelLe_of_fiberLaw',
 'Aleph.ObserverDynamicsSeparation.dyn_kernelLe_of_static_kernelLe_of_report_preserving',
 'Aleph.ObserverDynamicsSeparation.dyn_not_static',
 'Aleph.ObserverDynamicsSeparation.dynamical_adequate_of_report_preserving',
 'Aleph.ObserverDynamicsSeparation.frame_coordinates_ambiguous',
 'Aleph.ObserverDynamicsSeparation.indefinite_isotropic_nonzero',
 'Aleph.ObserverDynamicsSeparation.int_sq_eq_zero',
 'Aleph.ObserverDynamicsSeparation.leakage_grows_report_constant',
 'Aleph.ObserverDynamicsSeparation.no_decoder_of_collision',
 'Aleph.ObserverDynamicsSeparation.population_shadow_coherence_blind',
 'Aleph.ObserverDynamicsSeparation.positive_form_faithful_at_zero',
 'Aleph.ObserverDynamicsSeparation.projAxis_idempotent',
 'Aleph.ObserverDynamicsSeparation.projDiag_idempotent',
 'Aleph.ObserverDynamicsSeparation.projections_do_not_commute',
 'Aleph.ObserverDynamicsSeparation.quadratic_plus_linear_separates',
 'Aleph.ObserverDynamicsSeparation.quadratic_sign_blind',
 'Aleph.ObserverDynamicsSeparation.replay_one_trajectory_not_universal',
 'Aleph.ObserverDynamicsSeparation.report_preserving_not_necessary',
 'Aleph.ObserverDynamicsSeparation.restricted_decoder_not_universal',
 'Aleph.ObserverDynamicsSeparation.scalar_sum_not_vector_demand',
 'Aleph.ObserverDynamicsSeparation.sqNorm_not_vector_demand',
 'Aleph.ObserverDynamicsSeparation.sqNorm_sign_blind',
 'Aleph.ObserverDynamicsSeparation.static_adequate_dynamically_inadequate',
 'Aleph.ObserverDynamicsSeparation.static_adequate_iff_kernelLe',
 'Aleph.ObserverDynamicsSeparation.static_decoder_iff_kernelLe_and_nonempty',
 'Aleph.ObserverDynamicsSeparation.static_kernelLe_not_dyn_kernelLe',
 'Aleph.ObserverDynamicsSeparation.static_not_dyn_int',
 'Aleph.ObserverDynamicsSeparation.zero_residual_not_fidelity',
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--source-root", required=True, help="dir containing Aleph/*.lean")
    ap.add_argument("--dep-lean-path", action="append", default=[],
                    help="dir containing Aleph/*.olean for imports (repeatable)")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--out-dir", required=True)
    a = ap.parse_args()
    if len(NAMES) != len(set(NAMES)):
        print("duplicate manifest names:", [n for n, c in collections.Counter(NAMES).items() if c > 1])
        return 1
    src, out = pathlib.Path(a.source_root), pathlib.Path(a.out_dir)
    build = out / "build"; (build / "Aleph").mkdir(parents=True, exist_ok=True)
    # Copy (never symlink) dependency oleans into the fresh build root: a single
    # LEAN_PATH root avoids first-root shadowing of the Aleph namespace, and no
    # stale symlink target can be written through or silently reused.
    for dep in a.dep_lean_path:
        for o in pathlib.Path(dep).glob("**/*.olean"):
            if o.is_symlink() and not o.exists():
                continue  # broken dep symlink: nothing to copy; import will fail loudly if needed
            dst = build / o.relative_to(dep)
            dst.parent.mkdir(parents=True, exist_ok=True)
            if dst.is_symlink() or dst.exists():
                dst.unlink()
            shutil.copyfile(o, dst)  # dereferences; dst is a regular file
    env = dict(os.environ, LEAN_PATH=str(build))
    ver = subprocess.run([a.lean, "--version"], capture_output=True, text=True)
    hashes, log = {}, []
    for mod, fn in MODULES:
        p = src / "Aleph" / fn
        hashes[fn] = hashlib.sha256(p.read_bytes()).hexdigest()
        target = build / "Aleph" / (fn[:-5] + ".olean")
        if target.exists() or target.is_symlink():
            target.unlink()  # force fresh compile of the staged source
        r = subprocess.run([a.lean, "-o", str(target), str(p)],
                           capture_output=True, text=True, env=env)
        log.append(f"compile {fn}: exit {r.returncode}")
        if r.returncode:
            print(r.stdout, r.stderr); print("\n".join(log)); return 1
    audit = out / "AxiomManifest.lean"
    lines = [f"import {m}" for m, _ in MODULES] + [""]
    for n in NAMES:
        lines += [f"#check {n}", f"#print axioms {n}"]
    audit.write_text("\n".join(lines) + "\n")
    r = subprocess.run([a.lean, str(audit)], capture_output=True, text=True, env=env)
    (out / "AXIOM_AUDIT_C_raw.txt").write_text(r.stdout + r.stderr)
    if r.returncode:
        print(r.stdout, r.stderr); return 1
    flat = re.sub(r"\s+", " ", r.stdout)
    found = re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", flat)
    seen = {n: (() if kind.startswith("does") else tuple(x.strip() for x in axs.split(",")))
            for n, kind, axs in found}
    missing = [n for n in NAMES if n not in seen]
    bad = {n: axs for n, axs in seen.items() if set(axs) - ALLOWED}
    counts = collections.Counter(seen.get(n, ("MISSING",)) for n in NAMES)
    receipt = ["# Axiom audit receipt — PR #1531 repair (PO->Aleph staged canonical modules)", "",
        f"- lean: `{ver.stdout.strip()}`",
        f"- source-root: `{a.source_root}`; dep-lean-path: `{a.dep_lean_path}`",
        "- scope: assembled closure of the 7 staged modules against supplied dependency oleans; "
        "NOT `lake build Aleph` on the exact tree (aggregate BLOCKED, 435/485 imports present locally).",
        f"- manifest theorems: {len(NAMES)}; reported: {len(seen)}; missing: {missing}",
        f"- sorryAx / non-standard axioms: {bad if bad else 'none (0)'}",
        "- axiom-set counts: " + "; ".join(f"{'+'.join(k) if k else 'none'}: {v}" for k, v in sorted(counts.items())),
        "- compile log: " + "; ".join(log), "", "Source sha256:"]
    receipt += [f"- `{fn}` {h}" for fn, h in hashes.items()]
    receipt += ["", "Raw output: `AXIOM_AUDIT_C_raw.txt` (same directory as generated receipt).",
                "Reproduce: `python3 check_axiom_audit.py --source-root <fm/lean> "
                "--dep-lean-path <olean dir> --lean <lean 4.33.0> --out-dir <dir>`"]
    (out / "AXIOM_AUDIT_RECEIPT_C.md").write_text("\n".join(receipt) + "\n")
    print("\n".join(receipt))
    return 1 if (missing or bad) else 0

if __name__ == "__main__":
    sys.exit(main())
