#!/usr/bin/env python3
"""Append-only registration of the node for lean4/WitnessedDifference/LeibnizianGraph.lean.

Historical record of the preregistration for DER-334 (2026-11-12), not a template.
PR #67 ultimately extended the existing DER-332 entry on main. This replaces the
registration of PR #61, which used the id DER-331 on a branch made before PR #60 took that
id. It follows research/cosmos_beginning/slice/beginning_register.py (PR #64): each step
checks first and is skipped when its change is already present, and count literals are
updated by key.

Changes against PR #61, from the review of 2026-11-12: the id is DER-334; IsR requires every
other vertex to have a relative indifference (with the regression on the path 0 - 1 - 2);
the existence of K and R is stated; the one open node OWE-111 is split into five nodes,
OWE-111 to OWE-115, one per obligation, each with its own admission and edge.

Order of the run, in the repo root:
    python3 research/leibnizian_graph/leibnizian_register.py . register
    git commit
    python3 scripts/gated_execution.py record tests/test_leibnizian_graph_mutations.py
    python3 scripts/generate_tripartite_correspondence_audit.py
    python3 scripts/generate_test_gap_catalog.py
    (restore CRLF on dag/tripartite_correspondence_audit.md and dag/test_gap_catalog.*)
    python3 research/leibnizian_graph/leibnizian_register.py . literals
    git commit
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve()
PHASE = sys.argv[2]
NID = "DER-334"
MODULE = "WitnessedDifference.LeibnizianGraph"
LEAN = "lean4/WitnessedDifference/LeibnizianGraph.lean"
RECEIPT = "docs/wdp_leibnizian_graph_verification.json"
DOC = "docs/wdp_leibnizian_graph.md"
CODE = "TAW-LEIBNIZIAN-GRAPH-TOLD-APART-IFF-NO-SYMMETRY"
LAYER = "3_FINITE_OBSTRUCTION_AND_GAUGE"
TITLE = ("Marked Neighbourhoods of a Finite Graph: in a Connected Graph Every Two Vertices Are "
         "Told Apart iff the Only Symmetry Is the Identity; With Every Pair Told Apart the "
         "Absolute Indifferences Exist and the Sum of 1/R_i Is at Most n")
PY_CHECKS = [
    "scripts/check_primitive_difference.py",
    "scripts/check_leibnizian_graph.py",
    "tests/test_check_leibnizian_graph.py",
    "tests/test_leibnizian_graph_mutations.py",
]
N_THEOREMS = 34
N_MUTANTS = 12
N_WITNESSED = 5

STATEMENT = (
    "In lean4/WitnessedDifference/LeibnizianGraph.lean (new statements for the third slice "
    "of the study 'Three action principles, one witness?' of 2026-11-11, revised after the "
    "review of 2026-11-12; nothing copied from a legacy repository; no other module "
    "imported; source: Barbour and Smolin, arXiv:hep-th/9203041 v1, Section 4, whose "
    "definitions are Supplied from a paraphrase and three short quoted fragments and were "
    "not checked against the text word for word, see docs/wdp_leibnizian_graph.md (OWE-111); "
    "the statements are formal distinctions on a finite adjacency table; none is an "
    "operational specification or a performed witnessing, and none is a statement about a "
    "physical system, a continuum equation, an action or a variation). Declared "
    "presentation: a graph is a symmetric Boolean adjacency table on Fin n with a false "
    "diagonal; Within G m i v says v is reached from i in at most m steps; the marked m-step "
    "neighbourhood of i is read as the induced table on those vertices with i marked; a "
    "marked isomorphism of the m-step neighbourhoods of i and j is a pair of maps, inverse "
    "to each other on the two neighbourhoods, sending i to j and keeping adjacency "
    "(IsNbhdIso, NbhdIso). A symmetry sigma gives a marked isomorphism of the neighbourhoods "
    "of i and sigma i at every m (aut_gives_nbhdIso, using IsAut.inv and IsAut.within); when "
    "every vertex is within m steps of i and of j, a marked isomorphism at m is a symmetry "
    "sending i to j (nbhdIso_gives_aut); a connected graph has one m within which every "
    "vertex reaches every vertex (connected_covers, from bound_all and within_add). If every "
    "two distinct vertices are told apart at some m, the only symmetry is the identity, with "
    "no connectedness assumed (leibnizian_asymmetric); in a connected graph whose only "
    "symmetry is the identity every two distinct vertices are told apart "
    "(asymmetric_leibnizian); so for a connected graph the two are equivalent "
    "(leibnizian_iff_asymmetric). Task, comparison class and cost measure of the one "
    "minimum: task: tell vertex i from vertex j; comparison class: all marked isomorphisms "
    "between the m-step neighbourhoods of i and j; cost measure: the least m at which none "
    "exists (IsK). Zero-step neighbourhoods are always isomorphic (nbhdIso_zero), so a "
    "relative indifference is at least 1 (isK_pos) and a pair has at most one (isK_unique). "
    "The absolute indifference IsR G i r requires every other vertex to have a relative "
    "indifference with i and r to be the largest of them; an absolute indifference is at "
    "least 1 (isR_pos). On the path 0 - 1 - 2 the ends are exchanged by a symmetry "
    "(path3Flip_aut), so they are never told apart (path3_ends_iso), neither end has an "
    "absolute indifference (path3_end_no_R) and the path is not a graph with every pair told "
    "apart (path3_not_leibnizian), while K_01 = 1 (path3_K01): without the first clause of "
    "IsR the end 0 would get the value 1. Existence: the maps Fin k -> Fin n are listed and "
    "every map is in the list (mem_funs), so a marked isomorphism is decided by a search of "
    "the list (isNbhdIso_iff, nbhdIso_iff_listed, instances decWithin, decIsNbhdIso, "
    "decNbhdIso); a decided property that fails somewhere fails first somewhere "
    "(least_failure); so two vertices told apart at some m have a relative indifference "
    "(isK_exists, leibnizian_isK), a vertex with another vertex and a relative indifference "
    "with each other vertex has an absolute indifference (isR_exists, exists_other), and in "
    "a graph on at least two vertices with every pair told apart every vertex has one "
    "(leibnizian_isR), chosen one vertex at a time (fin_choice), without Classical.choice. "
    "With harm the sum of 1/r over a list kept as (numerator, denominator) without "
    "reduction, numerator <= length * denominator and the denominator is positive when every "
    "entry is at least 1 (harm_le); so when each vertex i has absolute indifference r i, the "
    "sum of the 1/(r i) is at most n (variety_le), and in a graph on at least two vertices "
    "with every pair told apart such r exists (leibnizian_variety_le). Not stated: the bound "
    "n - 1 on K_ij and a decision procedure faster than the search of n ^ n maps (OWE-112), "
    "the equivalence for graphs that are not connected (OWE-113), any relation to the "
    "behavioural quotient of DER-39 (OWE-114), any large-n statement about the variety "
    "(OWE-115). Finite computation with exact integers and fractions in "
    "scripts/check_leibnizian_graph.py: over every graph on 1 to 6 vertices up to "
    "relabelling (1, 2, 4, 11, 34, 156 graphs; 1, 1, 2, 6, 21, 112 connected), 'every pair "
    "told apart' and 'no symmetry but the identity' never disagree, connected or not; the "
    "connected graphs with every pair told apart number 1, 0, 0, 0, 0, 8; at 6 vertices the "
    "largest sum of 1/R_i is 6, on one graph; on the path 0 - 1 - 2 the total reading of R "
    "refuses both ends and the partial reading gives every vertex 1; on one 12-vertex graph "
    "with 3 neighbours at every vertex and no symmetry every pair is told apart while the "
    "neighbour-count partition has 1 part and the reach-size reading has 5 parts. Mutations "
    f"in tests/test_leibnizian_graph_mutations.py: {N_MUTANTS} mutants fail to compile, "
    f"{N_WITNESSED} of them refuted inside the mutant by a named counterexample."
)

EDGES = [
    ("OWE-01", "requires_admission",
     "Lean 4.33 core is the host logic (S0_lean_core_host)."),
]

# The five open obligations, one node each (review of 2026-11-12, finding 3).
OWES = [
    {
        "id": "OWE-111",
        "code": "TAW-LEIBNIZIAN-GRAPH-SOURCE-TEXT",
        "admission": "marked_neighbourhood_graph_source_text",
        "title": "Marked-neighbourhood graph model: the definitions of DER-334 against the text of arXiv:hep-th/9203041 v1",
        "statement": (
            "OWED: the definitions of DER-334 (m-step neighbourhood, marked isomorphism, K_ij, "
            "R_i, V') follow a paraphrase and three short fragments of Barbour and Smolin, "
            "arXiv:hep-th/9203041 v1, Section 4, not the text word for word; the induced-table "
            "reading of a neighbourhood and the reading of 'Leibnizian' for graphs are "
            "choices. Discharge: the exact quotations recorded in docs/wdp_leibnizian_graph.md "
            "beside each definition, and each other reading of a neighbourhood that the text "
            "allows run separately in the finite check. A proof about the Lean definitions "
            "does not discharge this node."),
        "edge_note": "the definitions are Supplied from a paraphrase of the source.",
        "adv1_unit": "Unit: (1) The second reading of a neighbourhood (lines on short paths only) in the finite check.",
        "adv1_e2e": "End-to-End: (1) The exact quotations of the source placed beside each definition of DER-334.",
        "adv1_int": "Integration: (1) Comparison with the statement of the same claim in theory_of_finite_quantum_mechanics.",
        "adv1_mut": "Mutation: (1) A definition mutant per alternative reading of the text, run in the finite check.",
    },
    {
        "id": "OWE-112",
        "code": "TAW-LEIBNIZIAN-GRAPH-STEP-BOUND",
        "admission": "marked_neighbourhood_graph_step_bound",
        "title": "Marked-neighbourhood graph model: the bound n - 1 on the first telling-apart step and a decision procedure better than a search of all maps",
        "statement": (
            "OWED: DER-334 states that K_ij exists for two vertices told apart at some m, by "
            "a search of the n ^ n maps Fin n -> Fin n. Not established: the bound K_ij <= "
            "n - 1 for a connected graph (or K_ij <= the number of steps that covers the "
            "graph from i and j), and a decision procedure for NbhdIso whose cost is stated "
            "and is below the search. Discharge: a core Lean statement of the bound, and a "
            "procedure with a core Lean proof that it agrees with NbhdIso. Supplying a value "
            "of K_ij as an input does not discharge this node."),
        "edge_note": "K_ij exists by a search of all maps; its bound n - 1 and a faster procedure are open.",
        "adv1_unit": "Unit: (1) A core Lean statement of K_ij <= n - 1 on a concrete connected graph.",
        "adv1_e2e": "End-to-End: (1) The finite check's largest K_ij per n compared with n - 1.",
        "adv1_int": "Integration: (1) A procedure for NbhdIso with a core Lean statement that it agrees with the listed search.",
        "adv1_mut": "Mutation: (1) The bound replaced by n - 2 must be refuted by a named graph.",
    },
    {
        "id": "OWE-113",
        "code": "TAW-LEIBNIZIAN-GRAPH-NOT-CONNECTED",
        "admission": "marked_neighbourhood_graph_not_connected",
        "title": "Marked-neighbourhood graph model: told apart iff no symmetry, for graphs that are not connected",
        "statement": (
            "OWED: DER-334 states leibnizian_asymmetric for every finite graph and "
            "asymmetric_leibnizian for connected graphs. Not established: "
            "asymmetric_leibnizian without Connected. The finite check finds no "
            "counterexample on up to 6 vertices. A written argument (review of 2026-11-12): a "
            "neighbourhood large enough covers the component of its mark; a marked "
            "isomorphism of two such components extends to a symmetry of the graph by the "
            "identity elsewhere when the components are one, and by exchanging the two "
            "components otherwise. Discharge: that construction as a core Lean statement, "
            "with the statement for every finite graph. It is a proposed proof, not a Lean "
            "result."),
        "edge_note": "the converse is stated for connected graphs only; the component-extension argument is written, not checked.",
        "adv1_unit": "Unit: (1) Two disjoint copies of a graph with no symmetry, with the swap stated as a symmetry.",
        "adv1_e2e": "End-to-End: (1) The finite check's disagreement count for all graphs, cited beside the Lean statement.",
        "adv1_int": "Integration: (1) The component of a vertex as the covered set of a neighbourhood, stated.",
        "adv1_mut": "Mutation: (1) The equivalence with Connected dropped, stated and checked.",
    },
    {
        "id": "OWE-114",
        "code": "TAW-LEIBNIZIAN-GRAPH-BEHAVIOURAL-QUOTIENT",
        "admission": "marked_neighbourhood_graph_behavioural_quotient",
        "title": "Marked-neighbourhood graph model: 'told apart' against the behavioural quotient of DER-39",
        "statement": (
            "OWED: no core Lean statement relates 'told apart by marked neighbourhoods' to a "
            "discrete behavioural quotient (DER-39). DER-39 needs one next state per context "
            "and a vertex has several neighbours, so a reading must be declared first. The "
            "finite check shows for two readings (neighbour counts, reach sizes) that a "
            "separate record for every vertex implies 'told apart' on every graph with up to "
            "6 vertices and that the converse fails on one 12-vertex graph. Discharge: a "
            "declared reading of a graph as a DER-39 action and readout, with the implication "
            "in core Lean."),
        "edge_note": "the behavioural-quotient reading is computed for two readings and not stated in Lean.",
        "adv1_unit": "Unit: (1) The 12-vertex graph of the finite check in core Lean.",
        "adv1_e2e": "End-to-End: (1) The two readings of the finite check beside the Lean implication.",
        "adv1_int": "Integration: (1) A declared reading of a graph as a DER-39 action and readout.",
        "adv1_mut": "Mutation: (1) The converse implication must be refuted by the 12-vertex graph.",
    },
    {
        "id": "OWE-115",
        "code": "TAW-LEIBNIZIAN-GRAPH-LARGE-N-VARIETY",
        "admission": "marked_neighbourhood_graph_large_n_variety",
        "title": "Marked-neighbourhood graph model: the variety for large n, maximising graphs, and an action built from it",
        "statement": (
            "OWED: DER-334 states V' <= n for every graph on at least two vertices with every "
            "pair told apart. Not established: any statement about the variety for large n, "
            "a maximising graph for each n, the other variety of the source (its eqs. 1 to "
            "4), or an action built from the variety. The source's statements of that kind "
            "are not reconstructed and no finite replacement is declared. Supplying a limit "
            "as an input does not discharge this node."),
        "edge_note": "only V' <= n is stated; large-n statements and the other variety are open.",
        "adv1_unit": "Unit: (1) The largest V' at n = 7, computed.",
        "adv1_e2e": "End-to-End: (1) A declared finite replacement for a large-n statement of the source.",
        "adv1_int": "Integration: (1) The variety of eqs. 1 to 4 of the source on the graphs of the finite check.",
        "adv1_mut": "Mutation: (1) V' <= n - 1 must be refuted by a named graph.",
    },
]
OWE_IDS = [o["id"] for o in OWES]

ADV1 = {
    "soundness": (
        f"Verified across {N_THEOREMS} Lean theorems in WitnessedDifference.LeibnizianGraph "
        "(22 with no axiom, 5 with propext only, 7 with propext and Quot.sound; no "
        "Classical.choice). The equivalence quantifies over every n, every connected "
        "adjacency table on Fin n and every pair of maps; the existence of K and R is stated "
        "for every graph with every pair told apart, through a search of the listed maps. "
        "The definitions are Supplied from a paraphrase of the source and were not checked "
        f"against its text (OWE-111). {N_WITNESSED} of {N_MUTANTS} statement mutants are "
        "refuted inside the mutant against the mutated theorem itself; the others rest on a "
        "failed compile. The first version of IsR admitted an absolute indifference for an "
        "end of the path 0 - 1 - 2; this was found by an external review on 2026-11-12 and "
        "is now a regression theorem and a mutant."),
    "prose_vs_code": (
        "Node statement follows the module docstring. Against PR #61: the id is DER-334 "
        "(DER-331 was taken by PR #60); IsR has the totality clause; mem_funs, the decision "
        "instances, least_failure, isK_exists, isR_exists, leibnizian_isR, fin_choice, "
        "leibnizian_variety_le and the path theorems are added; OWE-111 is split into "
        "OWE-111 to OWE-115."),
    "boundaries_assumptions": (
        "Admissions and chosen conditions: S0_lean_core_host; the induced-table reading of a "
        "marked neighbourhood; connectedness in asymmetric_leibnizian; at least two vertices "
        "for the existence of R. Not carried: the source text (OWE-111), the bound n - 1 and "
        "a fast decision procedure (OWE-112), graphs that are not connected (OWE-113), the "
        "behavioural-quotient reading (OWE-114), any large-n statement (OWE-115)."),
    "missing_unit": (
        "Unit: (1) A concrete graph on 6 vertices with a core Lean statement that every pair "
        "is told apart; (2) the second reading of a neighbourhood in the finite check."),
    "missing_integration": (
        "Integration: (1) Comparison of the node statement with the statement of the same "
        "claim in theory_of_finite_quantum_mechanics, made after this slice."),
    "missing_e2e": (
        "End-to-End: (1) Cross-check of the Python counts for n <= 6 against a Lean "
        "statement for one n."),
    "missing_mutation": (
        "Mutation: (1) Mutants of IsAut and of IsNbhdIso.adj; (2) enumeration mutants of "
        "scripts/check_leibnizian_graph.py."),
}

ADV2 = {
    "id": NID,
    "code": CODE,
    "layer": LAYER,
    "bucket": "DERIVED",
    "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
    "title": TITLE,
    "current_coverage": {
        "lean_theorems_count": N_THEOREMS,
        "python_checks": PY_CHECKS,
        "standalone_python_mechanization": True,
        "meta_validation_only": False,
        "incoming_edge_count": len(EDGES),
        "outgoing_edge_count": len(OWES),
    },
    "missing_unit_tests": [
        "A concrete 6-vertex graph with a core Lean statement that every pair is told apart.",
        "The second reading of a marked neighbourhood in the finite check.",
    ],
    "missing_integration_tests": [
        "Comparison with the statement of the same claim in theory_of_finite_quantum_mechanics.",
    ],
    "missing_end_to_end_tests": [
        "Cross-check of the Python counts for n <= 6 against a Lean statement for one n.",
    ],
    "missing_mutation_tests": [
        "Mutants of IsAut and of IsNbhdIso.adj.",
        "Enumeration mutation tests of scripts/check_leibnizian_graph.py.",
    ],
}


def owe_adv(o):
    adv1 = {
        "soundness": "Open obligation, no Lean statement. " + o["statement"][len("OWED: "):],
        "prose_vs_code": ("Statement in dag/derivation_dag.json and docs/wdp_leibnizian_graph.md; "
                          "no module exists for it."),
        "boundaries_assumptions": f"Admission: {o['admission']}, defined here.",
        "missing_unit": o["adv1_unit"],
        "missing_integration": o["adv1_int"],
        "missing_e2e": o["adv1_e2e"],
        "missing_mutation": o["adv1_mut"],
    }
    strip = lambda s: s.split(": (1) ", 1)[1]
    adv2 = {
        "id": o["id"], "code": o["code"], "layer": "6_OWED_BRIDGES", "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION", "title": o["title"],
        "current_coverage": {
            "lean_theorems_count": 0, "python_checks": [],
            "standalone_python_mechanization": False, "meta_validation_only": False,
            "incoming_edge_count": 1, "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [strip(o["adv1_unit"])],
        "missing_integration_tests": [strip(o["adv1_int"])],
        "missing_end_to_end_tests": [strip(o["adv1_e2e"])],
        "missing_mutation_tests": [strip(o["adv1_mut"])],
    }
    return adv1, adv2


def dag_counts(data):
    return {
        "nodes": len(data["nodes"]),
        "edges": len(data["edges"]),
        "admission": sum(1 for e in data["edges"] if e["kind"] == "requires_admission"),
        "derived": data["buckets"]["DERIVED"]["count"],
        "der": sum(1 for n in data["nodes"] if n["id"].startswith("DER-")),
        "tfq": sum(1 for n in data["nodes"] if n["id"].startswith("TFQ-")),
        "owed": data["buckets"]["OWED"]["count"],
        "imagined": data["buckets"]["IMAGINED"]["count"],
        "open": sum(1 for n in data["nodes"] if n.get("status_detail") == "OPEN_PROOF_OBLIGATION"),
        "modules": len(data["lean_inventory"]),
        "theorems": sum(m["theorems_checked"] for m in data["lean_inventory"]),
        "wdp_files": len({m["source"] for m in data["lean_inventory"]
                          if m["source"].startswith("lean4/WitnessedDifference/")}),
    }


def before_counts(data):
    """Counts of the DAG without this node, read from a DAG that may already hold it."""
    if not any(n["id"] == NID for n in data["nodes"]):
        return dag_counts(data)
    stripped = json.loads(json.dumps(data))
    gone = {NID, *OWE_IDS}
    stripped["nodes"] = [n for n in stripped["nodes"] if n["id"] not in gone]
    stripped["edges"] = [e for e in stripped["edges"]
                         if e["from"] not in gone and e["to"] not in gone]
    stripped["lean_inventory"] = [m for m in stripped["lean_inventory"] if m["module"] != MODULE]
    stripped["buckets"]["DERIVED"]["count"] -= 1
    stripped["buckets"]["OWED"]["count"] -= len(OWES)
    return dag_counts(stripped)


def replace_once(text, old, new, what):
    assert text.count(old) == 1, (what, "expected exactly one occurrence", old)
    return text.replace(old, new)


def register_dag():
    path = ROOT / "dag/derivation_dag.json"
    raw = path.read_bytes()
    crlf = b"\r\n" in raw
    data = json.loads(raw.decode("utf-8"))
    before = dag_counts(data)
    receipt = json.loads((ROOT / RECEIPT).read_text(encoding="utf-8"))
    theorems = list(receipt["dependencies"].keys())
    assert receipt["theorems_checked"] == len(theorems) == N_THEOREMS
    if any(n["id"] == NID for n in data["nodes"]):
        print("dag: node already present, nothing appended")
        return None, None
    ids = {n["id"] for n in data["nodes"]}
    for src, _, _ in EDGES:
        assert src in ids, src
    assert not any(n["code"] == CODE for n in data["nodes"])
    assert not ids & set(OWE_IDS), ids & set(OWE_IDS)
    for o in OWES:
        assert o["admission"] not in data["admissions_catalog"], o["admission"]
    assert not any(m["module"] == MODULE for m in data["lean_inventory"])
    data["nodes"].append({
        "id": NID,
        "code": CODE,
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "layer": LAYER,
        "title": TITLE,
        "statement": STATEMENT,
        "research_map_refs": ["N30", "N31"],
        "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
        "defines_admissions": [],
        "artifacts": {
            "lean_file": LEAN,
            "lean_module": MODULE,
            "receipt_json": RECEIPT,
            "lean_theorems": theorems,
            "python_checks": PY_CHECKS,
            "doc_refs": ["docs/research_map.md", DOC],
        },
    })
    for src, kind, note in EDGES:
        data["edges"].append({"from": src, "to": NID, "kind": kind, "note": note})
    for o in OWES:
        data["nodes"].append({
            "id": o["id"],
            "code": o["code"],
            "title": o["title"],
            "bucket": "OWED",
            "status_detail": "OPEN_PROOF_OBLIGATION",
            "layer": "6_OWED_BRIDGES",
            "research_map_refs": ["N30", "N31"],
            "statement": o["statement"],
            "unpriced_inputs_or_admissions": [o["admission"]],
            "defines_admissions": [o["admission"]],
            "artifacts": {"lean_file": None, "lean_module": None, "receipt_json": None,
                          "lean_theorems": [], "python_checks": [], "doc_refs": [DOC]},
        })
        data["admissions_catalog"][o["admission"]] = o["id"]
        data["edges"].append({"from": NID, "to": o["id"], "kind": "motivates_bridge",
                              "note": o["edge_note"]})
    data["buckets"]["OWED"]["count"] += len(OWES)
    data["lean_inventory"].append({
        "module": MODULE,
        "source": LEAN,
        "receipt": RECEIPT,
        "theorems_checked": receipt["theorems_checked"],
        "allowed_axioms": sorted(receipt["allowed_axioms"]),
    })
    data["buckets"]["DERIVED"]["count"] += 1
    after = dag_counts(data)
    b, a = before, after
    scope = data["claim_hygiene_scope"]
    scope["supports"] = replace_once(
        scope["supports"],
        f"separating {b['derived']} derived results (checked by {b['theorems']} constructive "
        f"Lean 4.33.0 theorems across {b['modules']} modules",
        f"separating {a['derived']} derived results (checked by {a['theorems']} constructive "
        f"Lean 4.33.0 theorems across {a['modules']} modules", "scope.supports")
    scope["narrowest_defensible_claim"] = replace_once(
        scope["narrowest_defensible_claim"],
        f"Every node in the {b['nodes']}-node derivation DAG is explicitly typed as DERIVED "
        f"({b['derived']}), OWED ({b['owed']}), or IMAGINED ({b['imagined']}), all "
        f"{b['theorems']} theorems across {b['modules']} Lean modules",
        f"Every node in the {a['nodes']}-node derivation DAG is explicitly typed as DERIVED "
        f"({a['derived']}), OWED ({a['owed']}), or IMAGINED ({a['imagined']}), all "
        f"{a['theorems']} theorems across {a['modules']} Lean modules", "scope.narrowest")
    out = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    if crlf:
        out = out.replace("\n", "\r\n")
    path.write_bytes(out.encode("utf-8"))
    print("dag: appended", NID, "with", len(EDGES), "edges and", len(theorems), "theorems")
    print("dag: before", before)
    print("dag: after ", after)
    return before, after


def register_readme(b, a):
    path = ROOT / "dag/README.md"
    raw = path.read_bytes()
    crlf = b"\r\n" in raw
    text = raw.decode("utf-8").replace("\r\n", "\n")
    if f"and {NID} (marked-neighbourhood graph" in text:
        print("readme: counts already updated")
        return
    pairs = [
        (f"**`DERIVED` ({b['derived']} nodes: {b['der']} `DER-*` and {b['tfq']} `TFQ-*`)**",
         f"**`DERIVED` ({a['derived']} nodes: {a['der']} `DER-*` and {a['tfq']} `TFQ-*`)**",
         "bucket line"),
        (f"(`lean4/`, {b['theorems']} theorems across {b['modules']} modules with SHA-256",
         f"(`lean4/`, {a['theorems']} theorems across {a['modules']} modules with SHA-256",
         "bucket line theorems"),
        (f" and DER-331 (pointing floor, 41 theorems): {b['nodes']} nodes ({b['derived']} "
         f"`DERIVED`, {b['owed']} `OWED`, {b['imagined']} `IMAGINED`), {b['edges']} edges "
         f"({b['admission']} `requires_admission`), and a `lean_inventory` of {b['modules']} "
         f"modules with {b['theorems']} theorems.",
         f", DER-331 (pointing floor, 41 theorems) and {NID} (marked-neighbourhood graph, "
         f"{N_THEOREMS} theorems, with OWE-111..115): {a['nodes']} nodes ({a['derived']} "
         f"`DERIVED`, {a['owed']} `OWED`, {a['imagined']} `IMAGINED`), {a['edges']} edges "
         f"({a['admission']} `requires_admission`), and a `lean_inventory` of {a['modules']} "
         f"modules with {a['theorems']} theorems.", "recomputed sentence"),
        (f"**`OWED` ({b['owed']} nodes, `OWE-01` through `OWE-63` and `OWE-110`; {b['open']} of "
         "them open proof obligations)**",
         f"**`OWED` ({a['owed']} nodes, `OWE-01` through `OWE-63` and `OWE-110` through "
         f"`OWE-115`; {a['open']} of them open proof obligations)**", "owed line"),
        (f"theorem-count parity across all {b['modules']} Lean modules (`{b['theorems']}` "
         "total theorems)",
         f"theorem-count parity across all {a['modules']} Lean modules (`{a['theorems']}` "
         "total theorems)", "parity line"),
        (f"over all {b['nodes']} nodes and {b['edges']} directed edges ({b['admission']} "
         "`requires_admission` edges)",
         f"over all {a['nodes']} nodes and {a['edges']} directed edges ({a['admission']} "
         "`requires_admission` edges)", "acyclicity line"),
    ]
    for old, new, what in pairs:
        text = replace_once(text, old, new, "readme " + what)
    if crlf:
        text = text.replace("\n", "\r\n")
    path.write_bytes(text.encode("utf-8"))
    print("readme:", len(pairs), "count phrases updated")


def py_literal(obj, indent=0):
    """Render a dict in the layout of scripts/wdp_adversarial_critiques.py."""
    pad = " " * indent
    if isinstance(obj, dict):
        lines = ["{"]
        for k, v in obj.items():
            lines.append(f"{pad}    {json.dumps(k)}: {py_literal(v, indent + 4)},")
        lines.append(pad + "}")
        return "\n".join(lines)
    if isinstance(obj, list):
        lines = ["["]
        for v in obj:
            lines.append(f"{pad}    {py_literal(v, indent + 4)},")
        lines.append(pad + "]")
        return "\n".join(lines)
    if isinstance(obj, bool):
        return "True" if obj else "False"
    if isinstance(obj, str):
        return json.dumps(obj, ensure_ascii=False)
    return repr(obj)


def register_critiques():
    path = ROOT / "scripts/wdp_adversarial_critiques.py"
    text = path.read_text(encoding="utf-8")
    if "_LEIBNIZIAN_GRAPH_ADV1" in text:
        print("critiques: block already present, nothing appended")
        return
    adv1, adv2 = {NID: ADV1}, {NID: ADV2}
    for o in OWES:
        adv1[o["id"]], adv2[o["id"]] = owe_adv(o)
    block = (
        "\n\n# Marked-neighbourhood graph (third slice of the three-action-principles study,\n"
        "# revised 2026-11-12): DER-334 and its five open obligations OWE-111..115.\n"
        "_LEIBNIZIAN_GRAPH_ADV1 = " + py_literal(adv1) + "\n\n"
        "_LEIBNIZIAN_GRAPH_ADV2 = " + py_literal(adv2) + "\n"
        "ADV1_WDP_CRITIQUES.update(_LEIBNIZIAN_GRAPH_ADV1)\n"
        "ADV2_WDP_NODES.update(_LEIBNIZIAN_GRAPH_ADV2)\n"
    )
    assert text.endswith("\n")
    path.write_text(text + block, encoding="utf-8", newline="\n")
    print("critiques: appended block for", NID)


def register_workflow():
    path = ROOT / ".github/workflows/verify-genesis.yml"
    text = path.read_text(encoding="utf-8")
    if "test_leibnizian_graph_mutations.py" in text:
        print("workflow: step already present, nothing changed")
        return
    m = re.search(r"assert len\(checker\.MODULES\) == (\d+), f\"Expected (\d+) registered modules",
                  text)
    assert m and m.group(1) == m.group(2), "module-count assert not found"
    old_n = int(m.group(1))
    old_assert = m.group(0)
    new_assert = old_assert.replace(str(old_n), str(old_n + 1))
    text = replace_once(text, old_assert, new_assert, "workflow assert")
    anchor = ("          python3 -m unittest discover -s tests -p "
              "test_check_pointing_floor.py -v\n"
              "      - name: Check Omega admission replay against WDP histories\n")
    step = (
        "          python3 -m unittest discover -s tests -p "
        "test_check_pointing_floor.py -v\n"
        "      - name: Leibnizian graph statement mutations fail to compile; finite check\n"
        "        env:\n"
        "          OMEGA_TEST_LEAN_MUTATIONS: \"1\"\n"
        "        run: |\n"
        "          python3 -m unittest discover -s tests -p "
        "test_leibnizian_graph_mutations.py -v\n"
        "          python3 scripts/check_leibnizian_graph.py\n"
        "          python3 -m unittest discover -s tests -p "
        "test_check_leibnizian_graph.py -v\n"
        "      - name: Check Omega admission replay against WDP histories\n"
    )
    text = replace_once(text, anchor, step, "workflow anchor")
    path.write_text(text, encoding="utf-8", newline="\n")
    print("workflow: module count", old_n, "->", old_n + 1, "and one step added")


# Count literals by key. Each rule: (count name, regex whose group 1 is the number, regex the
# previous line must match or None). A rule applies only where its context matches, and the
# number found there must equal the count before this slice or the count after it.
RULES = [
    ("nodes", r'\["total_nodes"\], (\d+)\)', None),
    ("nodes", r'\["total_nodes_audited"\], (\d+)\)', None),
    ("nodes", r"len\((?:order|seen|dag_ids|dag_node_ids|catalog_node_ids)\), (\d+)\)", None),
    ("nodes", r"calc_perfected \+ calc_cond \+ calc_non_perf, (\d+)\)", None),
    ("edges", r'\["total_edges"\], (\d+)\)', None),
    ("edges", r'len\(self\.dag\["edges"\]\), (\d+)\)', None),
    ("edges_plus_1", r"len\(dups\), (\d+)\)", None),
    ("admission", r'\["requires_admission_edges"\], (\d+)\)', None),
    ("admission", r"len\(adm_edges\), (\d+)\)", None),
    ("admission", r"All (\d+) admission edges exist", None),
    ("admission_minus_1", r"len\(dropped\), (\d+)\)", r"dropped = adm_edges\[:-1\]"),
    ("derived", r'(?:\["bucket_counts"\]|counts), \{"DERIVED": (\d+), "OWED"', None),
    ("owed", r'"OWED": ([1-9]\d*), "IMAGINED"', None),
    ("owed", r"Bucket count mismatch for OWED: declared=11, actual=(\d+)", None),
    ("owed", r"Bucket count mismatch for OWED: declared=(?!11,)(\d+), actual=\d+", None),
    ("owed_minus_1", r"Bucket count mismatch for OWED: declared=(?!11,)\d+, actual=(\d+)", None),
    ("owed_minus_1", r"len\(dropped\), (\d+)\)", r'dropped = owed - \{"OWE-12"\}'),
    ("derived_minus_1", r'bad_buckets = \{"DERIVED": (\d+), "OWED"', None),
    ("derived", r'bad_buckets\["DERIVED"\], (\d+)\)', None),
    ("derived", r"Bucket count mismatch for DERIVED: declared=999, actual=(\d+)", None),
    ("modules", r'\["lean_modules_verified"\], (\d+)\)', None),
    ("modules", r'\["lean_formalized_total_modules"\], (\d+)\)', None),
    ("modules", r'len\(self\.dag\["lean_inventory"\]\), (\d+)\)', None),
    ("theorems", r'\["total_lean_theorems"\], (\d+)\)', None),
    ("theorems", r'\["lean_formalized_total_theorems"\], (\d+)\)', None),
    ("theorems", r"assertEqual\(total_thms, (\d+)\)", None),
    ("theorems", r"assertEqual\(total, (\d+)\)", None),
    ("theorems", r"assertNotEqual\(total \+ 1, (\d+)\)", None),
    ("perfected", r'\["perfected_count"\], (\d+)\)', None),
    ("perfected", r"len\(perfected\), (\d+)\)", None),
    ("scripts", r'\["python_unique_check_scripts"\], (\d+)\)', None),
    ("wdp_files", r"len\(wdp_lean_files\), (\d+)\)", None),
    ("non_perfected", r'\["non_perfected_count"\], (\d+)\)', None),
    ("non_perfected", r"len\(non_perfected\), (\d+)\)", None),
]
# The six test files with count literals. The number of matches per file is printed and the
# diff is read; with the OWED rules a bucket-count line matches two rules.
EXPECTED_LINES = [
    "tests/test_derivation_dag.py",
    "tests/test_adversarial_dag_stress.py",
    "tests/test_dag_mutations.py",
    "tests/test_e2e_wdp_suite.py",
    "tests/test_test_gap_catalog.py",
    "tests/test_tripartite_correspondence_audit.py",
]
# Counts of the generated audit at main b163f83; they are not derivable from the DAG.
AUDIT_BASE = {"perfected": 393, "non_perfected": 74, "scripts": 207}


def update_scope_owed():
    """The OWED count in claim_hygiene_scope.supports (the register phase of the beginning
    script did not touch it, since that slice added no OWED node)."""
    path = ROOT / "dag/derivation_dag.json"
    raw = path.read_bytes()
    crlf = b"\r\n" in raw
    data = json.loads(raw.decode("utf-8"))
    b, a = before_counts(data), dag_counts(data)
    scope = data["claim_hygiene_scope"]
    new_phrase = f"{a['owed']} explicit admissions and open bridge obligations"
    if new_phrase in scope["supports"] and f"the {a['open']} open proof" in scope["does_not_support"]:
        print("scope: OWED count already current")
        return
    scope["supports"] = replace_once(
        scope["supports"], f"{b['owed']} explicit admissions and open bridge obligations",
        new_phrase, "scope.supports owed")
    scope["does_not_support"] = replace_once(
        scope["does_not_support"], f"the {b['open']} open proof obligations",
        f"the {a['open']} open proof obligations", "scope.does_not_support open")
    out = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    if crlf:
        out = out.replace("\n", "\r\n")
    path.write_bytes(out.encode("utf-8"))
    print("scope: OWED count", b["owed"], "->", a["owed"])


def update_literals():
    data = json.loads((ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))
    assert any(n["id"] == NID for n in data["nodes"]), "run the register phase first"
    b, a = before_counts(data), dag_counts(data)
    audit = json.loads((ROOT / "dag/tripartite_correspondence_audit.json").read_text("utf-8"))
    summary = audit["summary"]
    assert summary["total_nodes"] == a["nodes"], "regenerate the audit before this phase"
    old = {
        "nodes": b["nodes"], "edges": b["edges"], "edges_plus_1": b["edges"] + 1,
        "admission": b["admission"], "admission_minus_1": b["admission"] - 1,
        "derived": b["derived"], "derived_minus_1": b["derived"] - 1,
        "owed": b["owed"], "owed_minus_1": b["owed"] - 1,
        "modules": b["modules"], "theorems": b["theorems"],
        "perfected": AUDIT_BASE["perfected"], "non_perfected": AUDIT_BASE["non_perfected"],
        "scripts": AUDIT_BASE["scripts"],
        "wdp_files": b["wdp_files"],
    }
    new = {
        "nodes": a["nodes"], "edges": a["edges"], "edges_plus_1": a["edges"] + 1,
        "admission": a["admission"], "admission_minus_1": a["admission"] - 1,
        "derived": a["derived"], "derived_minus_1": a["derived"] - 1,
        "owed": a["owed"], "owed_minus_1": a["owed"] - 1,
        "modules": a["modules"], "theorems": a["theorems"],
        "perfected": summary["perfected_count"],
        "non_perfected": summary["non_perfected_count"],
        "scripts": summary["python_unique_check_scripts"],
        "wdp_files": a["wdp_files"],
    }
    assert new["perfected"] == old["perfected"] + 1, (
        "the node is not counted as perfected: record the gated receipt and regenerate first",
        summary["perfected_count"], summary["non_perfected_count"])
    for key in old:
        print(f"literals: {key}: {old[key]} -> {new[key]}")
    compiled = [(key, re.compile(rx), re.compile(ctx) if ctx else None) for key, rx, ctx in RULES]
    for rel in EXPECTED_LINES:
        path = ROOT / rel
        raw = path.read_bytes()
        crlf = b"\r\n" in raw
        lines = raw.decode("utf-8").split("\n")
        changed = already = 0
        for i, line in enumerate(lines):
            for key, rx, ctx in compiled:
                m = rx.search(line)
                if not m or (ctx and not ctx.search(lines[i - 1])):
                    continue
                found = int(m.group(1))
                if found == new[key]:
                    already += 1
                    continue
                assert found == old[key], (rel, i + 1, key, "found", found, "expected", old[key])
                lines[i] = line[:m.start(1)] + str(new[key]) + line[m.end(1):]
                line = lines[i]
                changed += 1
        assert changed + already > 0, (rel, "no count literal matched")
        text = "\n".join(lines)
        if rel == "tests/test_e2e_wdp_suite.py" and '"OWE-111"' not in text:
            eol = "\r\n" if crlf else "\n"
            text = replace_once(text, '"OWE-60", "OWE-61", "OWE-62", "OWE-63", "OWE-110"' + eol,
                                '"OWE-60", "OWE-61", "OWE-62", "OWE-63", "OWE-110",' + eol +
                                '            "OWE-111", "OWE-112", "OWE-113", "OWE-114", "OWE-115"'
                                + eol, "owed id list")
        path.write_bytes(text.encode("utf-8"))
        print(f"literals: {rel}: {changed} replaced, {already} already current"
              + (" (CRLF file)" if crlf else ""))


def hygiene():
    sys.path.insert(0, str(ROOT / "scripts"))
    import validate_derivation_dag as v
    v.check_claim_hygiene_text(TITLE, "title")
    v.check_claim_hygiene_text(STATEMENT, "statement")
    for _, _, note in EDGES:
        v.check_claim_hygiene_text(note, "edge note")
    for val in ADV1.values():
        v.check_claim_hygiene_text(val, "adv1")
    for key in ("missing_unit_tests", "missing_integration_tests", "missing_end_to_end_tests",
                "missing_mutation_tests"):
        for val in ADV2[key]:
            v.check_claim_hygiene_text(val, "adv2")
    for o in OWES:
        v.check_claim_hygiene_text(o["title"], "owe title")
        v.check_claim_hygiene_text(o["statement"], "owe statement")
        v.check_claim_hygiene_text(o["edge_note"], "owe edge note")
        for key in ("adv1_unit", "adv1_e2e", "adv1_int", "adv1_mut"):
            v.check_claim_hygiene_text(o[key], "owe adv1")
    for text in (TITLE, STATEMENT, json.dumps(ADV1), json.dumps(ADV2), json.dumps(OWES)):
        assert "gtoc" not in text.lower()
    print("hygiene: clean")


if __name__ == "__main__":
    if PHASE == "register":
        hygiene()
        before, after = register_dag()
        register_critiques()
        register_workflow()
        if before is not None:
            register_readme(before, after)
    elif PHASE == "literals":
        update_scope_owed()
        update_literals()
    else:
        raise SystemExit("phase must be register or literals")
