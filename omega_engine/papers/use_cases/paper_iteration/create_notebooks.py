import json
from pathlib import Path


def make_notebook(title, description, import_code, demo_code, sandbox_code):
    return {
        "cells": [
            {
                "cell_type": "markdown",
                "metadata": {},
                "source": [
                    f"# 000 Inline Code Companion: {title}\n",
                    "\n",
                    f"{description}\n",
                    "\n",
                    "---\n",
                    "## Tier 2: Interactive Falsification Sandbox\n",
                    "Use this companion notebook to interactively execute mathematical state transitions and observe refusal gates."
                ]
            },
            {
                "cell_type": "code",
                "execution_count": None,
                "metadata": {},
                "outputs": [],
                "source": [import_code]
            },
            {
                "cell_type": "markdown",
                "metadata": {},
                "source": [
                    "### 1. Admitted State Transition Demonstration\n",
                    "Executing a valid, admitted state transition under the declared obligation balance laws:"
                ]
            },
            {
                "cell_type": "code",
                "execution_count": None,
                "metadata": {},
                "outputs": [],
                "source": [demo_code]
            },
            {
                "cell_type": "markdown",
                "metadata": {},
                "source": [
                    "### 2. Interactive Falsification Sandbox (Break the Hypothesis)\n",
                    "**Falsification Prompt:** Try to force an unauthorized transition or negative obligation balance, and observe that the evaluation system strictly returns a refusal status."
                ]
            },
            {
                "cell_type": "code",
                "execution_count": None,
                "metadata": {},
                "outputs": [],
                "source": [sandbox_code]
            }
        ],
        "metadata": {
            "language_info": {
                "name": "python"
            }
        },
        "nbformat": 4,
        "nbformat_minor": 2
    }

base_dir = (
    Path(__file__).resolve().parents[3]
    / "omega_engine_university"
    / "omega_research"
    / "programs"
    / "014_authorization"
)

notebook_specs = [
    (
        "000_obligation_decision_authorization_rights",
        "Obligation, Decision, Authorization, Rights",
        "Obligation balance laws, non-negative monoids, and explicit promotion certificates under GTLA.",
        "import sys\nfrom pathlib import Path\nsys.path.insert(0, str(Path.cwd() / 'code'))\nfrom test_obligation_decision_balance import ObligationVector, TransitionCandidate, SystemEvaluator",
        "evaluator = SystemEvaluator()\no_in = ObligationVector(1, 0)\nt_valid = TransitionCandidate(generated=ObligationVector(0, 1), discharged=ObligationVector(1, 0), effect='None')\nstatus, o_out = evaluator.evaluate(o_in, t_valid)\nprint(f'Status: {status}, New State: {o_out}')",
        "t_smuggled = TransitionCandidate(generated=ObligationVector(0, 1), discharged=ObligationVector(1, 0), effect='Promoted', has_certificate=False)\nstatus_smuggled, _ = evaluator.evaluate(o_in, t_smuggled)\nprint(f'Falsification Result (Smuggled Authority): {status_smuggled}')"
    ),
    (
        "001_schrodingers_cat_authorization",
        "Schrodinger's Cat Measurement Authorization",
        "Quantum superposition as an un-admitted carrier state carrying un-discharged obligation vectors.",
        "import sys\nfrom pathlib import Path\nsys.path.insert(0, str(Path.cwd() / 'code'))\nfrom test_schrodingers_cat_authorization import QuantumSuperpositionState, MacroEvaluator",
        "evaluator = MacroEvaluator()\nstate = QuantumSuperpositionState(amplitude_alive=0.707, amplitude_dead=0.707, has_adapter_certificate=True)\nstatus, outcome = evaluator.measure(state)\nprint(f'Status: {status}, Outcome: {outcome}')",
        "state_unadapted = QuantumSuperpositionState(amplitude_alive=0.707, amplitude_dead=0.707, has_adapter_certificate=False)\nstatus_refused, _ = evaluator.measure(state_unadapted)\nprint(f'Falsification Result (Unadapted Quantum State): {status_refused}')"
    ),
    (
        "002_pan_authorization_principle",
        "The Pan-Authorization Principle",
        "Authorization as a scale-invariant primitive from quantum selection rules to biological catalysts and human law.",
        "import sys\nfrom pathlib import Path\nsys.path.insert(0, str(Path.cwd() / 'code'))\nfrom test_enzymatic_catalysis_gate import EnzymeCatalystGate",
        "gate = EnzymeCatalystGate()\nstatus, product = gate.catalyze(substrate='substrate_A', enzyme_present=True)\nprint(f'Status: {status}, Product: {product}')",
        "status_refused, _ = gate.catalyze(substrate='substrate_A', enzyme_present=False)\nprint(f'Falsification Result (Missing Biological Catalyst): {status_refused}')"
    ),
    (
        "003_deontic_resource_calculus",
        "Deontic Resource Calculus",
        "Free commutative obligation monoids, VAS displacement semantics, and resolution of Chisholm's paradox.",
        "import sys\nfrom pathlib import Path\nsys.path.insert(0, str(Path.cwd() / 'code'))\nfrom test_obligation_monoid_freeness import ObligationVector",
        "v1 = ObligationVector({'go_help': 1})\nv2 = ObligationVector({'tell': 1})\nv_sum = v1 + v2\nprint(f'Combined Obligation Vector: {v_sum}')",
        "try:\n    v_neg = v1 - ObligationVector({'go_help': 2})\nexcept ValueError as e:\n    print(f'Falsification Result (Negative Obligation Refused): {e}')"
    ),
    (
        "003_measurement_problem_costs_interpretations_as_certificates",
        "Quantum Interpretations as Certificate Constructors",
        "Comparing quantum interpretations by their formal certificate constructor costs under GTLA.",
        "import sys\nfrom pathlib import Path\nsys.path.insert(0, str(Path.cwd() / 'code'))\nfrom test_interpretations_certificate_cost import CertificateCostEvaluator",
        "evaluator = CertificateCostEvaluator()\nfor interp in ['Copenhagen', 'ManyWorlds', 'Bohmian', 'GRW']:\n    cost = evaluator.get_cost(interp)\n    print(f'Interpretation: {interp}, Axiomatic Cost: {cost}')",
        "try:\n    evaluator.get_cost('NaiveRealism')\nexcept ValueError as e:\n    print(f'Falsification Result (Uncertificated Naive Realism): {e}')"
    ),
    (
        "004_the_world_is_not_simply_there",
        "The World Is Not Simply There",
        "Boundary evaluators, observer loci, and the executable calculus of layered authority.",
        "import sys\nfrom pathlib import Path\nsys.path.insert(0, str(Path.cwd() / 'code'))\nfrom test_the_world_is_not_simply_there import ObserverLocusEvaluator",
        "evaluator = ObserverLocusEvaluator(observer_id='S_macro')\nstatus, obs = evaluator.observe(primitive_difference='diff_01')\nprint(f'Status: {status}, Witnessed Observation: {obs}')",
        "status_refused, _ = evaluator.observe(primitive_difference='unevaluated_continuum')\nprint(f'Falsification Result (Unevaluated Continuum Refused): {status_refused}')"
    )
]

for paper_dir, title, desc, imp_code, demo_code, sand_code in notebook_specs:
    target_dir = base_dir / paper_dir / "jupyter_notebooks"
    target_dir.mkdir(parents=True, exist_ok=True)
    nb = make_notebook(title, desc, imp_code, demo_code, sand_code)
    target_file = target_dir / "000_inline_code_companion.ipynb"
    with open(target_file, "w", encoding="utf-8") as f:
        json.dump(nb, f, indent=2)
    print(f"Created notebook: {target_file}")
