"""Build the static Anomalon website. Python 3.10+; standard library only.

Copy this entire file to build.py in your website root and run:
    python build.py

Or preview in a separate directory:
    python build.py --output preview
    python -m http.server 8000 --directory preview

Uses your existing /ds/v1 assets. All 1,024 curriculum headings are embedded
below: no JSON input, network request, pip install, or API key is required.
Edit the data here, not the generated HTML. Heading completeness does not
mean lesson bodies have been authored. This script builds pages; it does
not deploy the website.
"""
from __future__ import annotations

import argparse
import html
import json
import re
import unicodedata
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
YEAR = 2026
UPDATED = "2026-11-02"
e = html.escape

MARK = (
    '<svg viewBox="0 0 22 22" aria-hidden="true"><rect x="1" y="1" width="20" height="20" rx="4" fill="none" '
    'stroke="currentColor" stroke-width="1.6"/><path d="M6 15.5 11 6l5 9.5" fill="none" stroke="currentColor" '
    'stroke-width="1.6" stroke-linejoin="round"/><circle cx="11" cy="12.6" r="1.7" fill="var(--an-accent)"/></svg>'
)
THEME_BUTTON = (
    '<button type="button" class="an-btn an-btn--ghost an-theme" data-an-theme aria-label="Dark theme" aria-pressed="false">'
    '<svg class="an-theme__moon" viewBox="0 0 24 24" aria-hidden="true"><path d="M19.5 14.6A7.8 7.8 0 0 1 9.4 4.5a7.8 7.8 0 1 0 '
    '10.1 10.1Z" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linejoin="round"/></svg>'
    '<svg class="an-theme__sun" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="4.2" fill="none" '
    'stroke="currentColor" stroke-width="1.6"/><path d="M12 2.5v2.2M12 19.3v2.2M2.5 12h2.2M19.3 12h2.2M5.3 5.3l1.6 1.6M17.1 '
    '17.1l1.6 1.6M5.3 18.7l1.6-1.6M17.1 6.9l1.6-1.6" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/></svg></button>'
)
# Runs before first paint so a visitor who chose dark never sees a light flash.
THEME_INIT = ('<script>try{var t=localStorage.getItem("an-theme");if(t==="dark"||t==="light")'
              'document.documentElement.setAttribute("data-theme",t)}catch(e){}</script>')
# The recorded Workbench example that ships with the site; the home page receipt is read from it.
RECORDED_BUNDLE = ROOT.parent / "lib" / "workbench" / "recorded" / "supplier.bundle.json"
NAV = [("Tools", "/", "tools"), ("Research", "/research/", "research"),
       ("Education", "/education/", "education"), ("About", "/about/", "about"),
       ("Contact", "/contact/", "contact"), ("Sign in", "/sign-in", "signin")]

TOOLS = [
    ("Prompt Workbench", "Turn a rough prompt into a structured plan you can inspect, run, and reuse. See a recorded example without signing in.", "/workbench", "anomalon.com/workbench"),
    ("Audit", "Find the obstruction state of a prompt or AI response before you send it.", "/app", "anomalon.com/app"),
    ("Simplex-NF Studio", "Normalize a schema, run the chase, and generate lossless 3NF tables with their DDL.", "https://smplxnf.anomalon.com/", "smplxnf.anomalon.com"),
    ("SmplCache Live", "Keep dashboards correct without rerunning every query after every write.", "https://smplcache.anomalon.com/", "smplcache.anomalon.com"),
]
PROGRAMS = [
    ("Local Green Global Red (LGGR)", "Placeholder.", None),
    ("Proposal Fidelity Protocol (PFP)", "Placeholder.", None),
    ("Anomalon Research", "Pre-Genesis, finite quantum mechanics, and the Apeiron research programmes.", "/research/"),
    ("Anomalon Education", "Apeiron: from first distinctions to open research questions, one lesson at a time.", "/education/"),
    ("Anomalon Topological Processing Unit & AutoP Compiler", "Placeholder.", None),
    ("Project Codename Woland: Omega Engine", "Placeholder.", None),
]
LANES = {
    "M": "Mathematical subject",
    "E": "Empirical-science subject",
    "A": "Engineering/design subject",
    "I": "Interpretation or open debate",
    "R": "Research question/programme",
    "H": "Hypothesis or project proposal",
}

# Volume labels. Public lesson numbering is 1–1024.
VOLUMES = [('I', 'The First Mark — Foundations'),
 ('II', 'The Quantum Lens — States and Symmetries'),
 ('III', 'Matter and Spacetime — Particles, Gravity, and Information'),
 ('IV', 'The Rule Forge — Logic and Computation'),
 ('V', 'The Shape Atlas — Structure and Topology'),
 ('VI', 'Collective Worlds — Matter in Many Parts'),
 ('VII', 'Fields and Forces — Gauge and Interaction'),
 ('VIII', 'The Calibration Compass — Constants and Measurement'),
 ('IX', 'The Bond Workshop — Chemistry and Materials'),
 ('X', 'Living Patterns — Biology and Evolution'),
 ('XI', 'The Network Weave — Relations and Complexity'),
 ('XII', 'Learning Machines — Inference and Artificial Intelligence'),
 ('XIII', 'The Experience Question — Mind and Consciousness'),
 ('XIV', 'The Unfinished Questions — Limits and Interpretation'),
 ('XV', 'The Interface Workshop — Engineering and Civilization'),
 ('XVI', 'The Open Horizon — Synthesis and Apeiron')]

# Research labels are programmes, not claims of completed proofs.
APEIRON_PROGRAMMES = [('The Context Loom',
  'Apeironic contextuality',
  'Which local record families admit a compatible global description?',
  [9, 22, 23, 69]),
 ('The Hilbert Window',
  'Representations and realizations',
  'Which explicitly defined relational models admit a Hilbert-space realization, and which do not?',
  [5, 9, 69]),
 ('The Boundary Ledger',
  'Obstructions and consistency',
  'Which claimed obstruction is proved, computed on a finite case, or still conjectured?',
  [17, 23, 68]),
 ('Hyperuranius',
  'Descriptions without a preferred ambient arena',
  'What relational data and metatheory replace an assumed embedding space?',
  [22, 24, 67, 69]),
 ('Omnium',
  'An interoperable library of models',
  'How can models exchange data while preserving their different assumptions?',
  [22, 50, 67]),
 ('Plenitudo',
  'Synthesis with traceable bridges',
  'Which cross-domain correspondences have actual maps and supporting evidence?',
  [25, 49, 66, 68]),
 ('To Pan',
  'Whole-and-part investigations',
  'When can local descriptions compose, and what prevents that composition?',
  [22, 23, 46, 69]),
 ('The Observer Relay',
  'Bounded observers and records',
  'What changes when an observer has a declared memory, access policy, and action budget?',
  [45, 53, 55]),
 ('The Meaning Bridge',
  'Semantics and empirical correspondence',
  'How are formal symbols connected to a specified measurement procedure?',
  [17, 35, 56]),
 ('The Experience Question',
  'Consciousness models',
  'Which observations could discriminate a proposed account of experience from its rivals?',
  [45, 54, 57]),
 ('The Anomalon Workshop',
  'Architecture and verification',
  'Which components run, which claims have proofs, and where do integrations still fail?',
  [19, 53, 65]),
 ('The Open Horizon',
  'Unclassified structures and future questions',
  'How can the atlas be extended without pretending to enumerate every possible thing?',
  [61, 67, 68, 69])]

# (unit, volume, title, first lesson, last lesson, prerequisite units, title|lane lines)
UNIT_SPECS = [
    (1, 'I', 'The First Difference — Triangles and Relations', 1, 8, [], """What Is a Triangle?|M
Angles and the Unit Circle|M
Ratios: How Triangles Encode|M
The Pythagorean Theorem|M
The 45-45-90 Master Triangle|M
Scaling and Self-Similarity|M
Sin, Cos, Tan as Projections|M
The Unit Circle Complete|M"""),
    (2, 'I', 'The Rhythm Desk — Waves and Information', 9, 16, [1], """Periodicity and Waves|M
Addition Formulas|M
Inverse Trig|M
Polar Coordinates|M
Probability Distributions|M
Conditional Probability & Bayes|M
Entropy: Information as Uncertainty|M
Mutual Information|M"""),
    (3, 'I', 'The Rotation Window — Probability and Complex Numbers', 17, 24, [2], """KL Divergence|M
The Probability Simplex|M
The Imaginary Unit|M
Complex Arithmetic|M
Euler's Formula|M
Roots of Unity|M
Fundamental Theorem of Algebra|M
Complex Functions Preview|M"""),
    (4, 'I', 'The Change Lens — Calculus', 25, 36, [3], """Limits|M
The Derivative|M
Differentiation Rules|M
Higher Derivatives and Taylor|M
The Integral|M
Fundamental Theorem of Calculus|M
Integration Techniques|M
Partial Derivatives|M
Multiple Integrals|M
Vector Calculus|M
Line and Surface Integrals|M
Differential Equations Preview|M"""),
    (5, 'I', 'The Transformation Bench — Linear Algebra', 37, 48, [1, 3], """Vectors|M
Dot Product|M
Matrices as Transformations|M
Systems of Linear Equations|M
Determinants|M
Eigenvalues and Eigenvectors|M
Vector Spaces|M
Basis and Dimension|M
Inner Product Spaces|M
Orthonormal Bases|M
Linear Operators|M
Spectral Theorem|M"""),
    (6, 'I', 'The Motion Ledger — Classical Mechanics', 49, 56, [4, 5], """Newton's Laws|E
Energy and Work|E
Lagrangian Mechanics|E
Euler-Lagrange Equations|E
Hamiltonian Mechanics|E
Poisson Brackets|E
Oscillations and Normal Modes|E
Noether's Theorem Preview|M"""),
    (7, 'I', 'The Many-State View — Statistical Physics', 57, 64, [2, 4, 6], """Microstates and Macrostates|E
Boltzmann Distribution|E
Thermodynamics from Z|E
Entropy and Second Law|E
Canonical Ensemble|E
Quantum Statistics Preview|E
Phase Transitions|E
The Ising Model|E"""),
    (8, 'II', 'The Symmetry Workshop — Groups and Representations', 65, 72, [5], """What Is Symmetry?|M
Groups|M
Finite Groups|M
Lie Groups|M
Lie Algebras|M
Representations|M
SU(2) and Spin|M
Noether's Theorem|M"""),
    (9, 'II', 'The Quantum Context — States, Measurements, and Bell Scenarios', 73, 96, [2, 3, 5, 8], """The Quantum Postulates|M
The Qubit|E
Operators and Observables|E
The Commutator|E
Wave Functions|E
The Schrödinger Equation|E
Particle in a Box|E
Harmonic Oscillator|E
Angular Momentum|E
Spin|E
The Hydrogen Atom|E
Entanglement|E
Bell's Theorem|M
The Measurement Problem|I
Interpretations Overview|I
Decoherence|E
The Density Matrix|E
Path Integrals|E
Quantum Information Basics|E
Quantum Cryptography|E
Quantum Computing Intro|E
Shor's Algorithm|M
Grover's Algorithm|M
Quantum Error Correction|M"""),
    (10, 'II', 'The Clock Exchange — Special Relativity', 97, 108, [4, 5, 6], """The Principle of Relativity|E
Time Dilation & Length Contraction|E
Lorentz Transformations|E
Spacetime Diagrams|E
The Invariant Interval|E
Four-Vectors|E
Relativistic Energy|E
Relativistic Dynamics|E
Electromagnetism and Relativity|E
Relativistic QM Preview|E
Twins and "Paradoxes"|E
Geometry of Spacetime|E"""),
    (11, 'II', 'The Field Threshold — Relativistic Quantum Theory', 109, 128, [9, 10], """Klein-Gordon Problems|E
Dirac's Linearization|E
Dirac Matrices and Spinors|E
Solutions of the Dirac Equation|E
Spin from Dirac|E
The Positron|E
Dirac + EM Field|E
Spinor Transformations|E
Why Fields?|E
Canonical Quantization|E
Vacuum Fluctuations|E
Particles as Excitations|E
Feynman Diagrams|E
QED|E
Renormalization|E
Gauge Invariance|E
Non-Abelian Gauge Theories|E
Spontaneous Symmetry Breaking|E
Standard Model Lagrangian|E
Running Couplings|E"""),
    (12, 'III', 'The Matter Catalogue — Standard Model and Nuclear Structure', 129, 144, [11], """Quarks: The Six Flavor Labels|E
Leptons: Charged Particles and Neutrinos|E
Hadrons: How Quarks Form Composite States|E
Nuclei: Binding, Stability, and the Mass Defect|E
Radioactive Decay and Half-Life|E
Neutrino Oscillations and Flavor Change|E
CP Violation and Matter–Antimatter Asymmetry|E
The CKM Matrix: Mixing in the Quark Sector|E
The PMNS Matrix: Mixing in the Lepton Sector|E
Anomaly Cancellation: A Consistency Requirement|E
Inside the Proton: Partons and Structure Functions|E
Confinement: The Problem of Isolated Color|E
Lattice QCD: Approximating Strong Interactions|E
Testing the Electroweak Sector|E
The Higgs Boson: Couplings and Open Measurements|E
Beyond the Standard Model: Questions Rather Than Conclusions|E"""),
    (13, 'III', 'The Curvature Atlas — General Relativity', 145, 160, [4, 5, 6, 10], """The Equivalence Principle: Falling and Accelerating|E
Manifolds: Coordinates on a Curved World|E
Tensors: Quantities That Survive Coordinate Changes|E
The Metric: Measuring Intervals Locally|E
Geodesics: Motion Along the Geometry|E
Covariant Derivatives: Comparing Nearby Directions|E
Curvature and the Riemann Tensor|E
Einstein's Field Equations: Matter and Geometry|E
The Schwarzschild Geometry|E
Orbital Precession and Gravitational Tests|E
Gravitational Waves: Disturbances of the Metric|E
Rotating Black Holes and the Kerr Geometry|E
Causal Structure and Penrose Diagrams|E
Expanding Universes and the FLRW Metric|E
Dark Energy in Cosmological Models|E
The Cosmic Microwave Background as a Record|E"""),
    (14, 'III', 'The Gravity Frontier — Competing Quantum Descriptions', 161, 176, [9, 13], """Why General Relativity and Quantum Theory Meet a Boundary|R
Effective Field Theory of Gravity|R
Canonical Gravity and the Constraint Problem|R
Loop Quantum Gravity: Variables and Scope|R
Spin Foams: Histories of Quantum Geometry|R
Regge Calculus: Curvature on a Triangulation|R
Causal Sets: Order Without a Background Metric|R
Strings: Extended Objects and Consistency Conditions|R
Extra Dimensions: Compactification and Observable Tests|R
AdS/CFT: A Duality in a Specified Setting|R
Holographic Principles and Their Domains|R
Black-Hole Entropy and Microscopic Questions|R
The Black-Hole Information Problem and Firewall Proposals|H
Emergent Spacetime, ER=EPR, and Candidate Mechanisms|R
Causal Dynamical Triangulations and Asymptotic Safety|R
Comparing Quantum-Gravity Proposals by Their Evidence|H"""),
    (15, 'III', 'The Information Ledger — Physical Records and Limits', 177, 192, [2, 7, 9], """Landauer's Principle: The Cost of Erasing a Record|R
Maxwell's Demon and the Bookkeeping of Information|R
Black-Hole Information: Which Records Survive?|R
Entropy Bounds and Their Assumptions|R
Quantum Channels: Transforming States|R
Completely Positive, Trace-Preserving Maps|R
Data Processing: Which Information Cannot Increase?|R
A Proposed Cohomology Monotonicity Claim: What Needs Proof?|H
Quantum Error Correction as a Physical Process|R
Quantum Thermodynamics and Work Extraction|R
Fluctuation Relations Beyond Average Behavior|R
Resource Theories: Free Operations Must Be Declared|R
The Fermion Sign Problem: Cancellations and Computation|R
Proposed Cohomological Descriptions of the Sign Problem|H
The Computational Complexity of Physical Prediction|R
Information-Based Physics: Hypotheses and Testable Content|H"""),
    (16, 'IV', 'The Infinity Staircase — Sets and Size', 193, 200, [1], """Sets and Membership: A Declared Starting Language|M
ZFC Axioms and What They Permit|M
Ordinals: Ordering Beyond Finite Lists|M
Cardinals: Comparing Infinite Sizes|M
Cantor's Diagonal Argument|M
The Axiom of Choice and Its Alternatives|M
The Continuum Hypothesis and Independence|M
Large Cardinals and the Strength of Assumptions|M"""),
    (17, 'IV', 'The Proof Boundary — Logic and Incompleteness', 201, 212, [16], """Propositions and Truth Tables|M
First-Order Logic: Variables, Relations, and Quantifiers|M
Formal Proofs and Inference Rules|M
Completeness: Syntax Meets Semantics|M
Incompleteness: What a Formal System Cannot Settle|M
Encoding Arithmetic and Self-Reference|M
Löb's Theorem and Provability Conditions|M
Models: Structures That Satisfy Sentences|M
Proof Theory: Studying Derivations Themselves|M
Constructive and Intuitionistic Reasoning|M
Nonstandard Models and Independence|M
Topos Logic: A Preview With Explicit Prerequisites|M"""),
    (18, 'IV', 'The Computation Boundary — Algorithms and Undecidability', 213, 224, [17], """Turing Machines as Exact Rules|M
The Church–Turing Thesis: Claim and Scope|M
The Halting Problem by Diagonal Construction|M
Rice's Theorem: Limits of Program Classification|M
Recursive Functions and Effective Procedures|M
Reductions: Transferring Difficulty Between Problems|M
Kolmogorov Complexity and Description Length|M
Algorithmic Randomness|M
Oracle Machines as Relative Models|M
The Arithmetical Hierarchy|M
Busy Beaver Growth and Uncomputability|M
Hypercomputation Proposals and Their Physical Assumptions|H"""),
    (19, 'IV', 'The Machine Workshop — Computer Architecture', 225, 232, [17, 18], """Boolean Algebra and Bit Operations|A
Logic Gates and Circuit Composition|A
Stored Programs and Processor Architecture|A
Assembly, Instructions, and Memory|A
Compilers: Translating a Language Into Operations|A
Operating Systems and Process Isolation|A
Networks: Messages, Protocols, and Failure|A
Cryptographic Primitives and Security Assumptions|A"""),
    (20, 'IV', 'The Choice Arena — Games and Collective Decisions', 233, 240, [2, 5, 17], """Games: Players, Actions, and Payoffs|M
Nash Equilibrium and Best Responses|M
Mixed Strategies and Randomized Choice|M
Evolutionary Games and Replicator Dynamics|M
Mechanism Design: Rules Shape Outcomes|M
Auctions and Incentives|M
Social Choice and Arrow's Impossibility Theorem|M
Cooperation, Coalitions, and Shared Value|M"""),
    (21, 'IV', 'The Language of Rules — Types, Proofs, and Limits', 241, 256, [17, 18], """Reverse Mathematics: How Much Proof Strength Is Needed?|M
Descriptive Set Theory: Definability and Classification|M
Infinite Games and Determinacy|M
Forcing: Constructing Models of Set Theory|M
Inner Models and Relative Consistency|M
Proof Complexity: Measuring the Cost of Derivations|M
Automated Theorem Proving|M
SAT Solving: Searching Boolean Assignments|M
SMT Solving: Adding Declared Theories|M
Type Theory as a Foundation|M
Lambda Calculus and Function Evaluation|M
Curry–Howard: Propositions and Types|M
Linear Logic and Resource-Sensitive Rules|M
Quantum Logic: Propositions About Measurements|M
Paraconsistent Logic Without Arbitrary Explosion|M
Adjunctions as a Bridge Between Formal Languages|M"""),
    (22, 'V', 'The Relation Atlas — Categories and Maps', 257, 272, [5, 16, 17], """Categories: Objects, Arrows, and Composition|M
Functors: Structure-Preserving Translations|M
Natural Transformations: Comparing Translations|M
Universal Properties: Specify the Job Before the Object|M
Limits: Compatible Families of Arrows|M
Colimits: Assembling From Shared Pieces|M
Adjunctions: Two Universal Tasks in Balance|M
Yoneda: Understanding an Object Through Its Relations|M
Presheaves: Data That Vary With Context|M
Sheaves: When Local Data Glue|M
Topoi: Structured Universes of Mathematical Objects|M
Monoidal Categories: Combining Systems|M
Enriched Categories: More Structure on Arrows|M
Two-Categories: Arrows Between Arrows|M
Kan Extensions and Monads|M
Abelian and Derived Categories: An Advanced Entrance|M"""),
    (23, 'V', 'The Hole Detector — Algebraic Topology', 273, 288, [4, 5, 16], """Continuous Deformation and Homotopy|M
The Fundamental Group: Loops and Their Relations|M
Covering Spaces: Local Copies and Global Structure|M
Simplicial Complexes: Vertices, Edges, and Faces|M
Chains and Boundary Operators|M
Homology: Cycles Modulo Boundaries|M
Cochains and Cohomology|M
Exact Sequences and Information Transfer|M
The Mayer–Vietoris Sequence|M
The Cup Product: Combining Cohomology Classes|M
Poincaré Duality and Its Hypotheses|M
CW Complexes and Cellular Homology|M
Eilenberg–Mac Lane Spaces|M
Fiber Bundles: Locally Product-Like Structure|M
Characteristic Classes and Obstructions|M
Spectral Sequences: A Controlled Approximation Process|M"""),
    (24, 'V', 'The Path of Equality — Homotopy Type Theory', 289, 304, [17, 22, 23], """Types as Spaces: The Dictionary and Its Limits|M
Identity Types: Equality as Structured Data|M
Paths and Transport Along Equality|M
Homotopies Between Paths|M
Truncation Levels and n-Types|M
Equivalences Between Types|M
The Univalence Principle as an Explicit Assumption|M
Higher Inductive Types|M
The Circle as a Higher Inductive Construction|M
Synthetic Homotopy Theory|M
Infinity-Groupoids and Coherent Equality|M
Cubical Type Theory|M
Formalizing Homotopy Arguments in a Proof Assistant|M
Computing Selected Homotopy Groups|M
Comparing Type-Theoretic and Classical Proofs|M
A Proposed Anomalon Type: Specification Before Claims|H"""),
    (25, 'V', 'The Topological Laboratory — Structure in Physics', 305, 320, [9, 22, 23], """Anyons and Two-Dimensional Exchange|M
Braids as Computational Operations|M
Topological Quantum Computation|M
Quantum Groups and the Jones Polynomial|M
Chern–Simons Theory: A Scoped Introduction|M
Topological Quantum Field Theories|M
Cobordisms: Boundaries and Composition|M
The Cobordism Hypothesis: Statement and Prerequisites|M
Factorization Algebras: Local Observables|M
Operads: Organizing Many-Input Operations|M
Derived Geometry in Physical Models|M
Čech Covers and Local Compatibility|M
Sheaf-Theoretic Models of Contextuality|M
Motivic and Étale Cohomology: A Reference Entrance|M
Arithmetic Geometry and the Weil Conjectures|M
Distinguishing Formal Analogies From Physical Correspondences|M"""),
    (26, 'VI', 'The Collective Turn — Emergence and Criticality', 321, 336, [7, 9], """Collective Behavior: When Many Parts Change the Question|E
Spontaneous Symmetry Breaking in Matter|E
Goldstone Modes and Low-Energy Motion|E
Phonons: Quantized Lattice Vibrations|E
Mean-Field Models and Their Approximations|E
Landau Theory and Order Parameters|E
Critical Phenomena and Diverging Scales|E
Universality Classes|E
Renormalization as a Change of Resolution|E
Conformal Symmetry at Criticality|E
The Kosterlitz–Thouless Transition|E
Quantum Phase Transitions|E
Entanglement Entropy in Many-Body Systems|E
Tensor Networks as Structured Approximations|E
Density-Matrix Renormalization Group|E
Quantum Monte Carlo and Its Limitations|E"""),
    (27, 'VI', 'The Coherent Current — Superconductivity', 337, 352, [26], """Superconductivity: Resistance and Magnetic Response|E
The London Equations|E
The Meissner Effect|E
Cooper Pairing: The Instability of a Fermi Surface|E
BCS Theory and Its Assumptions|E
Ginzburg–Landau Theory|E
Type-I and Type-II Superconductors|E
Vortices and Flux Quantization|E
The Josephson Effect|E
SQUIDs as Interference Devices|E
Pairing Symmetry and Order-Parameter Classification|E
Cuprates: Established Findings and Open Mechanisms|E
Iron-Based Superconductors|E
Eliashberg Theory and Retardation|E
Strong Coupling and Unconventional Pairing|E
Evaluating High-Temperature Superconductivity Claims|E"""),
    (28, 'VI', 'The Boundary Signature — Topological Matter', 353, 368, [23, 26], """The Integer Quantum Hall Effect|E
Berry Curvature and Chern Numbers|E
The TKNN Relation and Quantized Response|E
The Fractional Quantum Hall Effect|E
The Laughlin State and Fractional Charge|E
Anyonic Statistics in Many-Body Matter|E
Topological Insulators|E
The Z2 Invariant and Time-Reversal Symmetry|E
Bulk–Boundary Correspondence|E
Majorana Modes: Mathematical Model and Experimental Test|E
Topological Superconductors|E
Symmetry Classes and Classification Tables|E
Symmetry-Protected Topological Phases|E
Entanglement Spectra|E
Topological Order Beyond Local Order Parameters|E
Sign Structures, Simulation Difficulty, and Open Connections|E"""),
    (29, 'VI', 'The Unusual Phase — Exotic Many-Body States', 369, 384, [26, 28], """Quantum Spin Liquids|R
Spin Ice and Emergent Constraints|R
The Kitaev Honeycomb Model|R
The Toric Code as a Solvable Model|R
Fractons and Restricted Mobility|R
Higher-Rank Gauge Descriptions|R
Fermi Liquids and Their Failure Modes|R
Heavy-Fermion Systems|R
The Kondo Effect|R
Strange Metals and Transport Puzzles|R
Quantum Criticality in Metals|R
Holographic Models of Strongly Coupled Matter|R
The Sachdev–Ye–Kitaev Model|R
Many-Body Localization and Thermalization|R
Time Crystals: Definitions and Driving Conditions|R
Floquet Systems and Periodic Driving|R"""),
    (30, 'VII', 'The Electromagnetic Workshop — Classical Fields', 385, 400, [4, 5, 6], """Electric Charge and Coulomb's Law|E
Electric Fields and Flux|E
Gauss's Law|E
Currents and Magnetic Fields|E
Ampère's Law and Displacement Current|E
Faraday Induction|E
Maxwell's Equations as a Coupled System|E
Electromagnetic Waves|E
Energy Flow and the Poynting Vector|E
Radiation From Accelerating Charges|E
Dipole Radiation|E
Retarded Potentials and Causality|E
Gauge Freedom in Electromagnetism|E
Lorenz and Coulomb Gauge Choices|E
Waveguides and Resonant Cavities|E
Optics and Polarization|E"""),
    (31, 'VII', 'The Gauge Atlas — Connections and Curvature', 401, 416, [23, 30], """Fiber Bundles Revisited for Gauge Fields|M
Principal Bundles and Gauge Groups|M
Associated Bundles and Matter Fields|M
Connections: Comparing Fibers Locally|M
Curvature as Field Strength|M
Gauge Transformations and Redundant Descriptions|M
Parallel Transport and Wilson Loops|M
The Aharonov–Bohm Effect|M
Berry Phase in Parameter Space|M
Geometric Phase Beyond a Single Example|M
Instantons and Topological Sectors|M
The Theta Vacuum|M
Classical Symmetries and Quantum Anomalies|M
The Chiral Anomaly|M
Dirac Monopoles and Quantization Conditions|M
The 't Hooft–Polyakov Monopole|M"""),
    (32, 'VII', 'The Weak-Force Bridge — Electroweak Theory', 417, 432, [11, 31], """Weak Interactions and Flavor Change|E
Parity Violation|E
The V–A Structure of Weak Currents|E
Intermediate Vector Bosons|E
Electroweak Gauge Symmetry|E
The Higgs Field and Electroweak Breaking|E
From SU(2) × U(1) to Electromagnetism|E
W and Z Boson Masses|E
The Weinberg Angle|E
Electroweak Precision Observables|E
Collider Tests and Uncertainty Budgets|E
Neutrino Masses Beyond the Minimal Model|E
The Seesaw Mechanism as a Candidate Explanation|E
Leptogenesis as a Research Scenario|E
Baryogenesis and Its Necessary Ingredients|E
The CPT Theorem and Its Assumptions|E"""),
    (33, 'VII', 'The Color Workshop — Strong Interactions', 433, 448, [11, 31], """Color Charge and Quark Representations|E
SU(3) and the Gluon Field|E
Gluon Self-Interaction|E
Asymptotic Freedom|E
Running the Strong Coupling|E
Confinement and the Static Quark Potential|E
Chiral Symmetry and Its Breaking|E
Pions and Partially Conserved Axial Currents|E
Current Algebra|E
Deep Inelastic Scattering|E
The Parton Model|E
DGLAP Evolution|E
Jets and Hadronization|E
Lattice QCD and Controlled Approximations|E
Finite-Density QCD and the Sign Problem|E
Deconfinement and the Quark–Gluon Plasma|E"""),
    (34, 'VIII', 'The Scale Compass — Constants and Dimensions', 449, 464, [4, 6, 9, 10], """The Speed of Light and Unit Conventions|E
Planck's Constant and Action Scales|E
Boltzmann's Constant and Temperature|E
The Gravitational Constant and Measurement Difficulty|E
The Fine-Structure Constant|E
Particle Masses and Dimensionless Ratios|E
Planck Units|E
Natural Units and Restoring Dimensions|E
Dimensional Analysis|E
The Buckingham Pi Theorem|E
Effective Couplings and Scale Dependence|E
Unification Scales as Model-Dependent Quantities|E
The Planck Scale and Extrapolation Limits|E
The Hierarchy Problem|E
Naturalness as a Heuristic, Not a Proof|E
Which Constants Are Inputs to Which Model?|E"""),
    (35, 'VIII', 'The Measurement Bench — Standards and Uncertainty', 465, 480, [2, 34], """Measurement as a Comparison Procedure|E
The SI System and Defining Constants|E
Traceability and Calibration Chains|E
Uncertainty: Precision Is Not Accuracy|E
Atomic Clocks and Frequency Standards|E
Length Standards and Interferometry|E
The Kilogram and the Kibble Balance|E
Quantum Metrology|E
Shot Noise and Statistical Scaling|E
The Heisenberg Limit Under Stated Resources|E
Quantum Sensors and Their Error Models|E
Gravitational-Wave Detectors as Measurement Systems|E
Pulsar Timing Arrays|E
Precision Spectroscopy|E
Magnetic-Moment Measurements and Model Comparisons|E
The Proton-Radius Puzzle and Cross-Method Tests|E"""),
    (36, 'VIII', 'The Cosmic Fit — Cosmological Parameters', 481, 496, [13, 35], """The Hubble Parameter and Expansion History|E
The Cosmological Constant in a Model Fit|E
Baryon Density|E
Dark-Matter Density|E
Dark-Energy Equations of State|E
The Primordial Power Spectrum|E
Spectral Tilt and Running|E
Tensor Perturbations and Their Constraints|E
CMB Anisotropies|E
Baryon Acoustic Oscillations|E
Type-Ia Supernovae as Distance Indicators|E
The Cosmic Distance Ladder|E
Hubble and Structure-Growth Tensions|E
Inflationary Parameters and Model Dependence|E
Reheating Scenarios|E
Primordial Nucleosynthesis and Element Abundances|E"""),
    (37, 'VIII', 'The Selection Question — Fine-Tuning and Observers', 497, 512, [17, 36], """The Cosmological-Constant Problem|I
Vacuum Energy and Renormalized Quantities|I
The Electroweak Hierarchy Revisited|I
The Strong-CP Problem|I
Axions as a Candidate Solution|I
Multiverse Proposals and Their Status|H
The String Landscape|I
The Measure Problem|I
Weak Anthropic Reasoning|I
Strong Anthropic Claims and Their Extra Assumptions|I
Observer Selection Effects|I
Boltzmann-Brain Arguments|I
The Simulation Argument as an Interpretive Claim|I
Nuclear Parameters and Habitability Models|I
The Carbon-12 Resonance and the Hoyle State|I
Distinguishing Sensitivity, Selection, and Explanation|I"""),
    (38, 'IX', 'The Atomic Staircase — Electronic Structure', 513, 528, [9, 12], """The Periodic Table as an Organizing Pattern|E
Electron Configurations|E
The Pauli Exclusion Principle|E
Hund's Rules and Their Scope|E
Screening and Effective Nuclear Charge|E
Ionization Energy Trends|E
Electron Affinity|E
Electronegativity as a Model-Dependent Scale|E
Atomic Orbitals and Approximation Schemes|E
Relativistic Effects in Heavy Atoms|E
The Lanthanide Contraction|E
Atomic Spectra|E
Selection Rules|E
Hyperfine Structure|E
Isotope Shifts|E
Testing Atomic Models Against Spectroscopic Data|E"""),
    (39, 'IX', 'The Bond Map — Molecules and Solids', 529, 544, [38], """From Atomic Orbitals to Molecular Orbitals|E
The Linear Combination of Atomic Orbitals|E
Bonding and Antibonding States|E
Bond Order|E
Hybridization as a Useful Approximation|E
VSEPR and Its Domain of Use|E
Electronegativity and Bond Polarity|E
Hydrogen Bonding|E
Dispersion and Other Intermolecular Forces|E
Metallic Bonding|E
From Molecules to Energy Bands|E
Conductors, Insulators, and Semiconductors|E
Doping and Carrier Concentrations|E
The p–n Junction|E
Transistors and Light-Emitting Diodes|E
Photovoltaics: Turning Excitations Into Useful Current|E"""),
    (40, 'IX', 'The Reaction Workshop — Rates, Equilibria, and Design', 545, 560, [7, 39], """Reaction Energies and Thermodynamic Bookkeeping|E
Gibbs Free Energy|E
Chemical Equilibrium|E
Reaction Quotients and Equilibrium Constants|E
Reaction Rates and Rate Laws|E
Activation Barriers|E
Catalysis Without Changing Equilibrium|E
Enzyme Kinetics|E
Electrochemical Cells|E
The Nernst Equation|E
Batteries and Fuel Cells|E
Polymerization and Macromolecular Structure|E
Organic Reaction Mechanisms|E
Stereochemistry and Chirality|E
Computational Chemistry and Density-Functional Models|E
Drug Design: Prediction, Experiment, and Uncertainty|E"""),
    (41, 'IX', 'The Material Palette — Structure and Properties', 561, 576, [26, 39], """Crystal Structures|E
Bravais Lattices|E
Reciprocal Space|E
X-Ray Diffraction|E
Bragg's Law|E
Phonon Dispersion|E
Thermal Properties of Materials|E
Elasticity and Mechanical Response|E
Dislocations and Plastic Deformation|E
Phase Diagrams|E
Alloys and Microstructure|E
Ceramics and Glasses|E
Polymers and Composites|E
Metamaterials and Effective Properties|E
Photonic Crystals and Quantum Dots|E
Two-Dimensional Materials and Nanoscale Effects|E"""),
    (42, 'X', 'The Molecular Script — Cells and Biological Information', 577, 592, [39, 40], """DNA: Structure and Complementary Pairing|E
The Genetic Code|E
Transcription|E
Translation and the Ribosome|E
Protein Folding|E
Free-Energy Landscapes in Folding Models|E
Enzymes as Molecular Catalysts|E
Metabolic Networks|E
Gene Regulation|E
Epigenetic Mechanisms|E
Genome Editing and CRISPR Systems|E
Synthetic Biology|E
Origin-of-Life Questions|E
The RNA-World Hypothesis|H
Autocatalytic Sets|E
Biological Information: Mechanism Before Metaphor|E"""),
    (43, 'X', 'The Variation Engine — Evolution and Selection', 593, 608, [2, 42], """Natural Selection as Differential Reproduction|E
Genetic Drift|E
Mutation and Variation|E
Fitness Landscapes and Their Limits|E
Fisher's Fundamental Theorem: Exact Scope|E
The Price Equation as a Decomposition|E
Neutral Theory|E
Molecular Clocks and Calibration|E
Phylogenetic Inference|E
Speciation|E
Adaptive Radiation|E
Evolutionary Developmental Biology|E
Gene Regulatory Networks|E
Evolvability and Robustness|E
Modularity in Evolving Systems|E
The Evolution of Cooperation|E"""),
    (44, 'X', 'The Living Network — Ecology and Systems Biology', 609, 624, [4, 43], """Population Growth Models|E
Predator–Prey Dynamics|E
Trophic Levels|E
Food Webs|E
Keystone Species|E
Biodiversity and Its Measurement|E
Island Biogeography|E
Ecosystem Services|E
The Gaia Hypothesis and Testable Versions|H
Systems Biology as a Modeling Practice|E
Metabolic Flux Analysis|E
Stoichiometric Reaction Networks|E
Boolean Models of Regulation|E
Cell-Signaling Networks|E
Biological Oscillators|E
Circadian Rhythms|E"""),
    (45, 'X', 'The Neural Workshop — Signals and Circuits', 625, 640, [4, 42], """Neurons as Excitable Cells|E
Membrane Potentials and Ion Channels|E
Action Potentials|E
The Hodgkin–Huxley Model|E
Synapses and Synaptic Transmission|E
Neurotransmitters and Receptors|E
Neural Circuits|E
Sensory Systems|E
Motor Systems|E
Learning and Memory Mechanisms|E
Long-Term Potentiation and Depression|E
Hebbian Learning and Its Limits|E
Rate Codes and Temporal Codes|E
Brain Regions and Distributed Function|E
fMRI, EEG, and What They Measure|E
Connectomics: Structure Is Not Yet a Full Functional Theory|E"""),
    (46, 'XI', 'The Connection Atlas — Graph Theory', 641, 656, [16, 17], """Graphs: Vertices and Edges|M
Walks, Paths, and Cycles|M
Trees and Spanning Trees|M
Planarity|M
Graph Coloring|M
Eulerian and Hamiltonian Questions|M
Matchings|M
Network Flows|M
The Graph Laplacian|M
Spectral Graph Theory|M
Random-Graph Models|M
Erdős–Rényi Graphs and Thresholds|M
Small-World Structure|M
Preferential Attachment and Scale-Free Claims|M
Community Detection and Centrality|M
Graph Databases and Queries|M"""),
    (47, 'XI', 'The Network Observatory — Connected Systems', 657, 672, [46, 50], """Social Networks and Sampling Bias|E
Degree Distributions and Power-Law Tests|E
Epidemic Spreading on Networks|E
SIR and SIS Models|E
Percolation|E
Network Resilience|E
Cascading Failures|E
Multilayer Networks|E
Temporal Networks|E
Network Motifs|E
Network Evolution|E
Metabolic Networks as a Case Study|E
Protein and Gene-Regulatory Networks|E
Brain Networks and Their Measurement|E
The Internet and the Web as Different Graphs|E
Transportation Networks and Design Tradeoffs|E"""),
    (48, 'XI', 'The Pattern Laboratory — Complex Systems', 673, 688, [4, 46], """Emergence: Specify the Level of Description|E
Self-Organization Under Declared Dynamics|E
Cellular Automata|E
The Game of Life|E
Classifying Cellular-Automaton Behavior|E
Agent-Based Models|E
Swarm Coordination|E
Ant-Inspired Optimization|E
Deterministic Chaos|E
Strange Attractors|E
Lyapunov Exponents|E
Bifurcations|E
Catastrophe Models and Their Assumptions|E
Synergetics and Order Parameters|E
Dissipative Structures|E
Far-From-Equilibrium Organization|E"""),
    (49, 'XI', 'The Complexity Compass — Information and Scale', 689, 704, [2, 4, 46], """Algorithmic Complexity Revisited|M
Compressibility and the Choice of Description Language|M
Logical Depth|M
Effective Complexity|M
Integrated Information as a Proposed Measure|H
Causal Emergence: Models and Objections|M
Coarse-Graining and Lost Distinctions|M
Renormalization as Structured Compression|M
Mutual Information in Networks|M
Transfer Entropy|M
Granger Causality and Predictive Dependence|M
Information Geometry|M
The Fisher Information Metric|M
Natural-Gradient Optimization|M
Proposed Cohomological Complexity Measures|H
Comparing Measures on Explicit Counterexamples|M"""),
    (50, 'XII', 'The Evidence Workshop — Statistics and Inference', 705, 720, [2, 4, 5], """Bayesian Inference and Prior Assumptions|M
Frequentist Inference and Repeated Sampling|M
Hypothesis Tests and Error Rates|M
Maximum-Likelihood Estimation|M
Maximum a Posteriori Estimation|M
Conjugate Priors|M
Markov-Chain Monte Carlo|M
Diagnosing Sampling and Convergence|M
Variational Inference|M
Model Selection|M
AIC and BIC Under Their Assumptions|M
Cross-Validation and Data Leakage|M
Bootstrap Uncertainty Estimates|M
Nonparametric Inference|M
Kernel Density Estimation|M
Sufficient Statistics and Exponential Families|M"""),
    (51, 'XII', 'The Learning Circuit — Neural Networks', 721, 736, [4, 5, 50], """The Perceptron|A
Differentiable Computation Graphs|A
Backpropagation|A
Activation Functions|A
Universal Approximation: Existence Is Not Learnability|A
Convolutional Neural Networks|A
Recurrent Neural Networks|A
Long Short-Term Memory Networks|A
Batch Normalization|A
Dropout|A
Residual Connections|A
Stochastic Gradient Descent and Adam|A
Loss Landscapes|A
Generalization and Distribution Shift|A
Double Descent and Neural Tangent Models|A
The Lottery-Ticket Hypothesis|H"""),
    (52, 'XII', 'The Representation Studio — Deep Learning', 737, 752, [51], """Attention as a Computed Weighting Rule|A
Transformer Architecture|A
Encoder and Decoder Language Models|A
Tokenization and Representation Choices|A
Scaling Laws and Their Fitted Domains|A
Apparent Emergence and Measurement Choices|A
Reasoning Traces and Their Reliability Limits|A
In-Context Learning|A
Preference Training and Reinforcement Learning From Feedback|A
Diffusion Models|A
Score Matching|A
Normalizing Flows|A
Variational Autoencoders|A
Generative Adversarial Networks|A
Graph Neural Networks|A
Equivariance and Geometric Deep Learning|A"""),
    (53, 'XII', 'The Agency Test — Intelligence, Control, and Alignment', 753, 768, [18, 50, 51], """What Would Count as General Intelligence?|R
Intelligence Measures and Their Assumptions|R
Benchmark Design and Held-Out Evaluation|R
Reward Hacking and Specification Gaming|R
Outer and Inner Alignment Questions|R
Limits of Preference-Based Training|R
Rule-Guided Training and Constitutional Methods|R
Interpretability: Explanation Versus Evidence|R
Mechanistic Interpretability|R
Superposition and Feature Representations|R
Circuits in Trained Models|R
Scaling Hypotheses and Compute Budgets|H
Multimodal Learning|R
Embodied and Tool-Using Agents|R
Agent Architectures and Control Boundaries|R
The Proposed Anomalon Architecture: A Testable Specification|H"""),
    (54, 'XIII', 'The Experience Debate — Theories of Consciousness', 769, 784, [17, 45], """The Hard Problem as an Open Question|I
The Explanatory Gap|I
Qualia and First-Person Reports|I
Mary's Room|I
Zombie Thought Experiments and Modal Assumptions|I
Integrated Information Theory|I
Global Workspace Theories|I
Higher-Order Theories|I
Predictive Processing|I
The Free-Energy Principle and Its Scope|I
Active Inference|I
Panpsychism|I
Neutral Monism|I
Property Dualism|I
Functionalism|I
Biological Naturalism and Competing Explanations|I"""),
    (55, 'XIII', 'The Situated Mind — Perception and Cognition', 785, 800, [45, 50], """Visual Perception and Inference|E
The Binding Problem|E
Attention and Selection|E
Working Memory|E
Cognitive Architectures|E
ACT-R and SOAR as Explicit Models|E
Bayesian-Brain Hypotheses|H
Prediction Error and Model Updating|E
Embodied Cognition|E
Enactivism|E
The Four-E Family of Cognition|E
Extended-Mind Arguments|E
Cognitive Scaffolding|E
Situated Cognition|E
Ecological Psychology|E
Affordances and Action Possibilities|E"""),
    (56, 'XIII', 'The Meaning Workshop — Language and Thought', 801, 816, [17, 45], """What Is a Grammar?|I
Universal-Grammar Proposals and Their Critics|H
Construction Grammar|I
Cognitive Linguistics|I
Linguistic Relativity: Claims and Tests|I
Computational Linguistics|I
Formal Semantics|I
Pragmatics and Context|I
Language Acquisition|I
Bilingualism|I
Language Evolution|I
Inner Speech|I
Thought Without Language|I
Mathematical Cognition|I
Spatial Cognition|I
Metaphor as a Tool and a Source of Confusion|I"""),
    (57, 'XIII', 'The Consciousness Bridge — Physical Models and Open Claims', 817, 832, [9, 23, 45, 54], """Physical Theories of Consciousness: What Would They Explain?|H
Orchestrated-Reduction Proposals|H
Quantum-Mind Claims and Their Evidence Requirements|H
Decoherence Timescales in Biological Models|H
Neural Correlates Versus Explanatory Mechanisms|H
Causal Perturbations and Consciousness Studies|H
A Proposed Cohomological Description of Experience|H
Why Nonzero H1 Does Not Establish Consciousness|H
Integrated Information and Structural Invariants|H
Causal Models of Reports and Experience|H
Time Perception|H
Binding and Topological Analogies|H
Neural Complexity Measures|H
Comparing Proposed Mind–Physics Bridges|H
A Consciousness Model for Anomalon: Assumptions First|H
Which Consciousness Claims Remain Unproved?|H"""),
    (58, 'XIV', 'The Measurement Debate — Quantum Interpretation', 833, 848, [9, 17], """Why Measurement Raises an Interpretive Question|I
Decoherence: What It Explains and What It Leaves Open|I
Wigner's Friend|I
Extended Wigner-Friend Scenarios|I
Quantum Darwinism|I
Quantum Bayesian Interpretations|I
Relational Quantum Mechanics|I
Consistent-Histories Approaches|I
Modal Interpretations|I
Everettian Branching|I
The Preferred-Basis Question|I
The Environment as a Source of Records|I
Quantum States for Closed Systems|I
Empirical Equivalence Between Interpretations|I
Assumptions in Observer-Consistency Arguments|I
Comparing Interpretations Without Declaring a Winner by Analogy|I"""),
    (59, 'XIV', 'The Choice Question — Agency and Determinism', 849, 864, [17, 45, 54], """Determinism and Laplace's Demon|I
Chaos Is Not Indeterminism|I
Quantum Randomness and Its Interpretations|I
Compatibilism|I
Libertarian Accounts of Free Will|I
Hard Determinism|I
Frankfurt Cases|I
Moral Responsibility and Reasons|I
Neuroscience of Decision|I
Libet-Style Experiments|I
Readiness Potentials and Alternative Analyses|I
Predictive-Brain Accounts of Action|I
Agency as a Model of Goal-Directed Control|I
Autonomy and Constraints|I
Causal Structure and Intervention|I
What an Experiment Could and Could Not Settle About Choice|I"""),
    (60, 'XIV', 'The Direction of Time — Reversibility and Memory', 865, 880, [7, 13, 58], """Entropy Increase and Macroscopic Time Direction|I
Boltzmann's H-Theorem and Its Assumptions|I
Loschmidt's Reversibility Challenge|I
Recurrence in Finite and Bounded Systems|I
The Past Hypothesis|H
Gravitational Entropy|I
The Weyl-Curvature Hypothesis|H
Quantum Time Evolution and Reversibility|I
Decoherence and the Formation of Records|I
CP Violation and Time-Reversal Questions|I
Cosmological Arrows of Time|I
Memory and Psychological Time|I
The Block-Universe View|I
Presentism and Growing-Block Views|I
Time in Causal-Set Models|I
Pachner Moves as a Supplied Discrete-Time Model|I"""),
    (61, 'XIV', 'The Existence Question — Explanation and Its Limits', 881, 896, [16, 17, 58], """Why Ask Why There Is Something?|I
The Principle of Sufficient Reason|I
Necessary-Being Arguments|I
The Mathematical-Universe Hypothesis|H
Modal Realism|I
Quantum-Cosmology Uses of Nothing|I
Tunneling Proposals and Their Background Assumptions|H
No-Boundary Cosmological Proposals|H
Self-Explaining-Universe Claims|I
Bootstrapping and Circular Explanation|I
Strange Loops and Self-Reference|I
Fecundity Principles as Declared Proposals|H
Self-Subsumption as a Formal Research Question|I
The Proposed Instability of the Void|H
Distinguishing an Empty Model From Absolute Nothing|I
What Would Count as an Explanation of Existence?|I"""),
    (62, 'XV', 'The Quantum Workshop — Devices and Applications', 897, 912, [9, 19], """Superconducting Quantum Hardware|A
Trapped-Ion Quantum Hardware|A
Photonic Quantum Hardware|A
Topological Hardware Proposals|H
Quantum Algorithms Beyond Search and Factoring|A
The Variational Quantum Eigensolver|A
Quantum Approximate Optimization|A
Digital Quantum Simulation|A
Analog Quantum Simulation|A
Quantum Chemistry on Quantum Devices|A
Quantum Communication|A
Quantum-Network Architectures|A
Quantum-Sensing Applications|A
Metrology With an Explicit Resource Budget|A
Assessing Quantum-Advantage Claims|A
Post-Quantum Cryptography|A"""),
    (63, 'XV', 'The Molecular Workshop — Biotechnology and Nanotechnology', 913, 928, [39, 42], """DNA Origami|A
Protein Design|A
Protein-Structure Prediction and Its Limits|A
Computational Drug Discovery|A
Gene Therapy|A
Optogenetics|A
Brain–Computer Interfaces|A
Neural Implants|A
Synthetic Cells|A
Molecular Motors|A
Nanomachines|A
Self-Assembly|A
Engineering Metamaterials|A
Programmable Matter|A
Quantum Effects in Photosynthesis and Navigation Models|A
Enzyme Tunneling and the Scope of Quantum Biology|A"""),
    (64, 'XV', 'The Civilization Horizon — Space and Long-Term Design', 929, 944, [6, 10, 13], """Rocket Propulsion|A
Orbital Mechanics|A
Space Habitats|A
Terraforming as a Long-Term Engineering Proposal|H
Civilization Energy Scales|A
Stellar-Energy Collection Proposals|H
Interstellar Travel Constraints|A
Relativistic Starship Models|A
Warp-Metric Proposals and Unmet Physical Conditions|H
Traversable-Wormhole Models and Their Requirements|A
Gravitational Assists|A
Space-Elevator Materials and Stability|A
Asteroid Resources and Extraction Models|A
In-Situ Resource Utilization|A
Space-Based Solar Power|A
Cosmic-Ray Shielding|A"""),
    (65, 'XV', 'The Human–Machine Interface — Identity and Collaboration', 945, 960, [45, 53, 54], """Human–AI Collaboration|H
Tools for Augmented Cognition|H
Advanced Brain–Computer Interfaces|H
High-Bandwidth Neural-Interface Proposals|H
Whole-Brain Emulation as an Uncompleted Programme|H
Substrate-Independence Arguments|H
Digital-Consciousness Claims and Their Missing Tests|H
Virtual Worlds With Declared Physical Rules|H
Simulation Fidelity and Observable Error|H
The Proposed Anomalon Interface|H
Mind-Uploading Scenarios|H
Identity Continuity Across Copies|H
The Computational Ship of Theseus|H
Consent, Ownership, and Cognitive Data|H
Agency Boundaries in Human–Machine Systems|H
Evaluating an Interface Without Assuming It Creates Experience|H"""),
    (66, 'XVI', 'The Unification Frontier — Candidate Physical Frameworks', 961, 976, [11, 13, 31, 33], """Grand Unification: What Would Be Unified?|R
SU(5) Models|R
SO(10) Models|R
E6 Models|R
Proton-Decay Tests|R
Magnetic Monopoles in Unified Models|R
String-Theoretic Unification Programmes|R
M-Theory: Motivations and Open Formulation|R
Brane-World Models|R
Landscape Selection Problems|R
The Swampland Programme|R
Scattering Amplitudes and Positive Geometry|R
Twistor Approaches|R
Causal-Fermion-System Proposals|H
Loop, Spin-Foam, and Group-Field Comparisons|R
From Causal Order to Simplicial Geometry: A Bridge to Construct|R"""),
    (67, 'XVI', 'The Metatheory Observatory — Frameworks About Frameworks', 977, 992, [17, 22, 23, 24], """Metatheory: State the Language Used to Discuss a Theory|M
Category Theory as a Language for Mathematical Practice|M
Higher Categories and Levels of Coherence|M
Infinity-Topoi|M
Derived Algebraic Geometry Revisited|M
Motivic Homotopy Theory|M
The Langlands Programme|M
Arithmetic Geometry and Physical Analogies|M
p-Adic Physical Models|M
Adelic Models and Their Extra Structure|M
Number Theory in Quantum Field Theory|M
Zeta Functions in Physical Calculations|M
Modular Forms and Black-Hole Counting Models|M
Moonshine and Unexpected Correspondences|M
Vertex Operator Algebras|M
Comparing Foundations Without Claiming a Final Foundation|M"""),
    (68, 'XVI', 'The Higher-Structure Atlas — Coherence and Generalization', 993, 1008, [22, 23, 24, 67], """Higher (∞, n)-Categories and Coherent Composition|M
The Cobordism Hypothesis Revisited|M
Factorization Homology|M
Koszul Duality|M
Deformation Quantization|M
Formality Theorems and Their Domains|M
Operadic Algebra|M
A-Infinity Structures|M
L-Infinity Structures|M
The Batalin–Vilkovisky Formalism|M
AKSZ-Type Constructions|M
Derived Differential Geometry|M
Synthetic Differential Geometry|M
Sheaf Cohomology: A Powerful Language With a Scope|M
Local-to-Global Obstructions Across Different Models|M
When a Structural Analogy Becomes a Proved Correspondence|M"""),
    (69, 'XVI', 'Apeiron — Context, Representation, and the Open Horizon', 1009, 1024, [9, 17, 22, 23, 53, 54, 67, 68], """The Apeiron Charter: Relations Before Preferred Coordinates|R
A Context Is a Declared Menu of Questions|R
Local Records and Compatible Overlaps|R
When Local Agreement Admits No Global Assignment|R
Bell-Type Scenarios as One Worked Family|R
Hilbert Realizations: A Representation to Be Constructed|R
Beyond Hilbert: Alternatives and Their Consistency Obligations|R
Ambient-Free Descriptions and Their Metatheory|R
Observer Models Without Making Observers Cosmic Foundations|R
The Consciousness Bridge: Explicitly Unproved|H
The Anomalon Architecture: Components and Evidence|H
Comparing Frameworks Without Retrofitting Their Origins|R
What Would Falsify an Apeiron Model?|R
Reproducible Proofs, Tests, and Empirical Records|R
Mapping Our Remaining Unknowns|R
The Next Distinction: Designing an Open Research Question|R"""),
]

def slug(text: str) -> str:
    text = unicodedata.normalize("NFKD", text.replace("&", " and "))
    text = text.encode("ascii", "ignore").decode().lower().replace("(n)", "n")
    return re.sub(r"[^a-z0-9]+", "-", text).strip("-") or "untitled"


def load_units() -> list[dict]:
    units, seen = [], set()
    for number, volume, title, first, last, prerequisites, block in UNIT_SPECS:
        lessons = []
        for offset, line in enumerate(block.strip().splitlines()):
            lesson_title, lane = line.rsplit("|", 1)
            lesson_number = first + offset
            if lane not in LANES or lesson_number in seen:
                raise ValueError(f"Invalid lesson: {lesson_number}, {lesson_title}")
            seen.add(lesson_number)
            lessons.append({"number": lesson_number, "title": lesson_title,
                            "lane": lane, "id": f"lesson-{lesson_number:04d}",
                            "status": "Heading planned"})
        if len(lessons) != last - first + 1:
            raise ValueError(f"Unit {number} has the wrong number of lessons")
        units.append({"number": number, "volume": volume, "title": title,
                      "first": first, "last": last, "prerequisites": prerequisites,
                      "lessons": lessons, "id": f"unit-{number:02d}"})
    if seen != set(range(1, 1025)) or len(units) != 69:
        raise ValueError("The curriculum must contain 69 units and Lessons 1–1024 exactly once")
    if len({lesson["title"].casefold() for unit in units for lesson in unit["lessons"]}) != 1024:
        raise ValueError("Duplicate lesson title")
    unit_ids = {unit["number"] for unit in units}
    done = set()
    while len(done) < len(unit_ids):
        ready = {unit["number"] for unit in units if unit["number"] not in done
                 and set(unit["prerequisites"]) <= done}
        if not ready:
            raise ValueError("Missing prerequisite unit or prerequisite cycle")
        done.update(ready)
    for volume, _ in VOLUMES:
        if sum(len(unit["lessons"]) for unit in units if unit["volume"] == volume) != 64:
            raise ValueError(f"Volume {volume} must contain 64 lessons")
    return units


UNITS = load_units()
FROM_EXPORT = False
STATUS_LABELS = {"draft": "Draft", "review": "In review", "published": "Available"}


def use_export(path: Path) -> None:
    """Replace the embedded curriculum with dist/curriculum.json from the curriculum repository."""
    global VOLUMES, UNITS, FROM_EXPORT
    FROM_EXPORT = True
    data = json.loads(path.read_text(encoding="utf-8"))
    if data.get("schema") != "tde-curriculum/1":
        raise ValueError(f"{path}: not a tde-curriculum/1 export")
    VOLUMES = [(volume["roman"], volume["title"]) for volume in data["volumes"]]
    UNITS = data["units"]
    numbers = [lesson["number"] for unit in UNITS for lesson in unit["lessons"]]
    if numbers != list(range(1, len(numbers) + 1)):
        raise ValueError(f"{path}: lesson numbers are not consecutive")


def n_lessons() -> int:
    return sum(len(unit["lessons"]) for unit in UNITS)


def n_written() -> int:
    return sum(lesson.get("status", "planned") != "planned" for unit in UNITS for lesson in unit["lessons"])


def counts_phrase() -> str:
    return f"{n_lessons():,} lessons in {len(VOLUMES)} volumes and {len(UNITS)} units"


APEIRON_TITLE = "Apeiron: The Open Atlas of Relations"
def group(title: str, headings: str):
    """A subcategory followed by its individually named research headings."""
    return title, [(heading.strip(), []) for heading in headings.split("|") if heading.strip()]


RESEARCH = [
    ("Pre-Genesis", [
        group("The Starting Declaration", "The inert inscription | Primitive difference and supplied structure | Presentation is not an admitted carrier | What the starting language assumes"),
        group("Six Operations That Must Stay Distinct", "Mention and supply | Designation and admission | Retention and operation | Which event actually changes state?"),
        group("Identity Before Interpretation", "Tokens and occurrences | Equality as a declared relation | Repeated marks and distinct presentations | What has not yet acquired a meaning"),
        group("The First Obstruction", "An externally posed challenge | Unresolved distinctions | Candidate responses and their costs | Why a response may remain tied"),
        group("Assumptions and Non-Claims", "Imported apparatus versus object-language data | Definitions are not derived necessities | A model is not a physical observation | The boundary of an origin claim"),
    ]),
    ("S(n), MSS-N", [
        group("Level Structure", "The ground stage S(0) | What is admitted at level n? | Obstruction-indexed continuation | A level index is not elapsed time"),
        group("Carriers and Presentations", "Presentation counts versus carrier counts | Restricted and unrestricted lifts | The old-image recovery requirement | Refusal tokens and ground presentations"),
        group("Obligation Accounting", "Generated and discharged obligations | Counter vectors and combination rules | Bounded combination and definedness | What a valid terminal ledger records"),
        group("Realization and Reflection", "A supplied realization of S(n) | Preserving the declared operations | What must reflect back to the source? | A realization cannot authorize its own extension"),
        group("MSS-N Research Boundaries", "The response grammar | Candidate-class dependence | Finite stage certificates | Unresolved bridges between levels"),
    ]),
    ("Genesis & Genesis Ongoing", [
        group("The Sealed Genesis Record", "The opaque seed and the blind protocol | Data, forms, instances, rules, and requirements | Supply as a no-change event | State changes through explicit admission"),
        group("Readings L and F", "Two genesis histories | A first separation under each reading | Cost measures and tied minima | What the terminal record actually establishes"),
        group("Search, Replay, and Refusal", "Enumerating a declared response space | Replaying admission histories | Branch equivalence under permitted renaming | Resource bounds and exported frontiers"),
        group("Observers and Distinctions", "Contexts and observable profiles | Indistinguishability versus identity | Separation capacity | A change of observer changes the question"),
        group("Genesis Ongoing", "Independent seeds and continuation histories | Obstruction and answer | Fewest changes under a declared grammar | Counted assertions and two relations"),
        group("Admission Gates and Institutions", "A reached result is not automatically admitted | Local authorization scopes | Claims shared across institutions | Acquisition and interpretation boundaries"),
        group("Second Derivations and Higher Bridges", "Stake and the first-demand question | Succession, duration, and engine classes | Finite shadows and higher-structure proposals | Missing reflection and embedding maps"),
        group("The Genesis Exit Ledger", "What remains endogenous-demand open | Fresh supply as a separately declared import | The Genesis-to-WDP bridge obligations | What finite quantum mechanics does not inherit for free"),
    ]),
    ("Finite Obstruction Calculus", [
        group("Witnessed Difference Programme", "Protected questions and witnesses | Declared presentation, memory, evaluator, and policy | The degree-one window | Which witness class is being compared?"),
        group("Cochains, Boundaries, and Quotients", "Finite chain and cochain data | The composition condition d1 d0 = 0 | Exact classes and quotient defects | Closed residuals versus closure failures"),
        group("Repair Geometry", "Allowed correction spaces | Weighted L1 obstruction mass | Attained minima versus infima | Tied repairs and explicit selectors"),
        group("Exact Certificates", "A reconstruction witness | Primal feasibility | A dual bound with the correct norm | Zero duality gap and the exactness claim"),
        group("Transport and Invariants", "Renaming the same finite problem | Which maps preserve the residual? | Boundary transport | Growth that changes the available repairs"),
        group("Finite Decision Boundaries", "What the candidate bound covers | Exact arithmetic and floating-point diagnostics | Counterexamples to stronger claims | Generality requires more than a finite census"),
        group("Applications and Reference Models", "Signed graphs and parity constraints | Constraint systems and incompatible records | Schema and data-migration examples | Which application bridge is actually defined?"),
    ]),
    ("Projection Obstruction", [
        group("Maps and Lost Distinctions", "A supplied observation map | Fibres and indistinguishable inputs | Information discarded by projection | An image label does not recover its preimage"),
        group("Descent and Recovery", "When an answer is constant on fibres | Recovering an answer from a quotient | Uniqueness on the image | The scope of a finite lookup rule"),
        group("Local Records and Joint Descriptions", "Overlapping observation contexts | Agreement on shared questions | Incompatible local records | The global-assignment question"),
        group("Repair, Refinement, and Extension", "Repair within the current carrier | Refining the observation | Extending the model | Weakening a question changes the task"),
        group("Costs and Certificates Under Projection", "Projected residuals | Costs on the declared domain | Transporting a feasible correction | A projected success is not automatically a source success"),
        group("Semantics and Empirical Contact", "Declaring a physical readout | Calibration and units | Testing a proposed correspondence | What a projection theorem leaves unobserved"),
    ]),
    ("Adaptive Reasoning", [
        group("Claims, Supports, and Revisions", "Fixed assumptions and retractable hypotheses | Explicit support dependencies | Conflicts and alternative retractions | Cascading deactivation without a truth guarantee"),
        group("Local Green Global Red (LGGR)", "Local acceptance versus joint compatibility | Shared variables across local contexts | Parity and cycle witnesses | Global checks and their declared scope | Why one local repair can affect another context"),
        group("Proposal Fidelity Protocol (PFP)", "Mine the allowed operations | Derive and encode the candidate | Independent host verification | Bounded repair with preserved failures | Adversarial mutation controls | Source-bound records and replay"),
        group("Bounded Memory and Agency", "A supplied memory horizon | Retained and evicted records | Projection, envelope, and license checks | Refusal with an unchanged state"),
        group("Authorization and Evidence", "Permission is not execution | A receipt is not a theorem | Evidence promotion is a separate operation | Scoped authority and explicit policy inputs"),
        group("Search and Selection", "Retaining tied alternatives | Declared tie-breaking rules | Budgeted exploration | A stopping condition that can return open"),
        group("Verification and Evaluation", "Independent candidate checks | Held-out examples | Mutation rejection and recovery | Reproducible comparisons against a baseline"),
        group("Anomalon Topological Processing Unit & AutoP Compiler", "Proposed topological processing primitives | Typed intermediate representations | Compiler preservation obligations | Hardware realization and missing evidence"),
        group("Project Codename Woland: Omega Engine", "Bounded execution and continuation | Typed state transitions | Provider and budget contracts | Frozen-runtime replay and custody | Which integrations are still proposals?"),
        group("Reasoning-System Research Limits", "A finite host model is not universal intelligence | Metadata is not empirical validation | Runtime success versus a research claim | Failure reports that remain available for review"),
    ]),
    ("Mind, Body, Consciousness", [
        group("The Embodied Observer", "A physical substrate and a model of it | Sensing and accessible distinctions | Memory, attention, and action budgets | The environment supplies constraints"),
        group("Models of Cognition", "Inference and model updating | Prediction and control | Support networks and conflict resolution | What a computational model omits"),
        group("Reports and Experience", "First-person reports and public records | Neural correlates versus mechanisms | Behavioral evidence and its limits | Separating experience from its encoding"),
        group("Structural Proposals", "Observer-indexed representations | Proposed information measures | Proposed cohomological descriptions | Why a structural invariant is not itself consciousness"),
        group("Competing Interpretations", "Functional and biological accounts | Workspace and integration accounts | Embodied and extended accounts | Questions that distinguish rival explanations"),
        group("Identity and Continuity", "A system through changing states | Copies and shared histories | Embodiment and substrate changes | The assumptions behind identity claims"),
        group("Experimental and Ethical Boundaries", "What an intervention measures | Confounds and alternative explanations | Consent and cognitive data | Which consciousness bridge remains unproved?"),
    ]),
    ("Cognitive Warfare: Actors, Institutions, and the Limits of Superintelligence", [
        group("Actors and Their Views", "Actor-specific observation channels | Unequal access to records | Commitments and incentives | What an actor can and cannot distinguish"),
        group("Institutions and Shared Claims", "Policies for admission and refusal | Conflicting institutional conclusions | Shared vocabulary without shared evidence | Who may authorize which operation?"),
        group("Information Integrity", "Provenance of a received claim | Distinguishing source identity from truth | Contradictory and incomplete records | Defensive checks against misleading context"),
        group("Coordination and Disagreement", "Locally acceptable but jointly incompatible plans | Common assumptions needed for agreement | Limits of aggregation | Preserving unresolved alternatives"),
        group("Bounded Intelligence and Control", "Channel capacity under stated assumptions | Finite memory and decision budgets | Irreducible uncertainty in a declared model | Why a finite bound is not a universal claim about every intelligence"),
        group("Defensive Evaluation and Governance", "Auditable decision procedures | Red-team findings and remediation records | Human review and escalation boundaries | Measuring harm reduction without invented outcomes"),
        group("Open Institutional Questions", "Trust without automatic authority | Incentive alignment across organizations | Accountable adaptive policies | Evidence needed for stronger capability claims"),
    ]),
    ("Theory of Finite Quantum Mechanics", [
        group("The Finite-QM Assumption Ledger", "The finite exact starting contract | Derived, conditional, imported, and open labels | L1 observer assumptions | What the L1-to-L2 transition still requires"),
        group("Finite Carriers and State Spaces", "Integer and rational models | Gaussian-rational and algebraic extensions | Finite Hilbert-space constructions | Positivity and normalization as explicit requirements"),
        group("Preparation, Effects, and Probabilities", "Prepared states and measurement effects | Effect-additive valuation assumptions | Born-rule representation questions | Quantum-information branches without assumed completion"),
        group("Contextuality and Bell Scenarios", "Measurement contexts and shared outcomes | Classical joint-extension questions | Cabello parity configurations | Mermin–Peres constraints and their exact scope | What a Bell witness rules out under its assumptions"),
        group("Composition and Local Tomography", "Declared tensor-composition rules | Product measurements and local tomography | Rival combining rules | Local-unitary covariance and its hypotheses"),
        group("Finite Dynamics", "Discrete-time evolution rules | Commutators and conserved quantities | Generator ambiguity | What continuous time adds"),
        group("Symmetry and Wigner-Type Questions", "Rays and transition probabilities | The supplied probability-preservation law | Exact similarities and conjugation | When a scale can be removed"),
        group("Clock, Shift, and Representation Structure", "Finite clock and shift operators | Weyl commutation relations | Irreducibility over a stated field | Which scalar and phase structure is imported?"),
        ("Fermion Sign Problem", [
            group("Sign Structure and Cancellation", "Signed weights and observable cancellations | Switching and representation changes | Positive representations with a declared cost | Instance certificates versus complexity-family claims"),
            group("Meron", "Involutions on a declared configuration set | Pairing and cancellation witnesses | Fixed points and leftover contributions | Which observables and parameters the construction covers"),
            group("Hubbard", "The supplied lattice and interaction model | Protected representations | Symmetry conditions used by a sign argument | Where the stated Hubbard result remains conditional"),
            group("Sign-Problem Claim Boundaries", "A failed universal dichotomy is retained as refuted | A finite witness is not an NP-hardness classification | Parameter families and input encodings | Unclosed general classification questions"),
        ]),
        group("Dressing Field Method", "Gauge data on a declared graph | Dressing choices and retained residual symmetry | Changes of spanning tree | Which observables the dressing preserves | Limits of the comparison with other gauge descriptions"),
        group("Mutually Unbiased Bases", "Exact bases and projectors | Pairwise unbiasedness conditions | Prime-power constructions and their stated evidence | Tomography with a declared measurement family | Dimension six and unclosed exclusion certificates"),
        group("Majorana and Stabilizer Structures", "Finite parity constraints | Stabilizer and code-space data | Exact schedule and syndrome checks | Distinguishing a finite model from a hardware realization"),
        group("Finite Gauge and Electroweak Programmes", "Finite gauge variables and observables | Finite-QED questions | Electroweak headings with undeveloped source stages | Which continuum or field-theoretic structures are supplied?"),
        group("Finite QCD and Strong Interactions", "Declared finite transfer matrices | Wilson–Dirac structure | Strong-coupling assumptions | Finite-density sign obstructions | A finite gap is not a continuum mass-gap theorem"),
        group("Finite Topological Models", "Discrete topological data | State sums and boundary records | Which invariant survives the allowed moves? | The bridge from an exact model to a physical phase"),
        group("Finite Quantum-Gravity Questions", "Finite geometry and causal order | Discrete constraints and evolution choices | What a small model can establish | The missing continuum correspondence"),
        group("Causal Quantum Field Theory", "Finite causal order | Local observable assignments | Product-model no-signalling results | Which field-theory assumptions are imported?"),
        group("AdS/CFT and Holographic Comparisons", "The proposed dual descriptions | The supplied boundary dictionary | Finite analogues and their limits | A model analogy is not a derivation of the duality"),
        group("Loop Quantum Gravity Comparisons", "Spin-network kinematics | Imported state-space structure | Finite spin-foam questions | The scope of any proposed Genesis bridge"),
        group("Genesis to Higher Structure", "A finite shadow to be constructed | Truncations and path components | Horn-filling obligations | Type-theoretic models and missing soundness maps"),
        group("Observer Presheaves", "A declared measurement cover | Local assignment and probability data | Pushforward and marginalization | Parity holonomy in its finite setting | Support sections versus probabilistic global extensions"),
        group("Computation and Constructor-Theory Comparisons", "Rewriting and computation on a supplied carrier | Fresh-mark supply as an import | Halting and reachability statements with their exact scope | Constructor tasks and proposed reflection bridges | Quantum-computation viability under explicit thresholds"),
        group("The Continuum Interface", "Selecting a scalar field | Choosing a norm or uniformity | Completion of a finite tower | Strong-continuity and continuous-time assumptions | A conditional lift is not a free emergence claim"),
        group("Implementation, Parity, and Custody", "Independent Python, Rust, and Lean roles | Exact certifiers versus numerical diagnostics | Source-bound records and evidence grades | Sibling-package interfaces | Engine custody and unreplayed claims"),
    ]),
    (APEIRON_TITLE, [
        group("The Context Loom", "Context menus and compatible records | Local-to-global extension questions | Distinct strengths of contextual obstruction | A proposed Apeironic formal specification"),
        group("The Hilbert Window", "Explicit source and target models | Candidate realization maps | Preserved probabilities and observables | Countermodels to an overstrong representation claim"),
        group("The Boundary Ledger", "A named obstruction and its domain | Exact reconstruction and certificate requirements | Finite tests versus general proofs | Recording open and refuted bridges"),
        group("Hyperuranius", "Relations without preferred coordinates | Descriptions without a chosen embedding arena | The language and metatheory still in use | Consistency and comparison obligations"),
        group("Omnium", "A library of model contracts | Interoperable representations | Declared translations between models | What does not survive a translation?"),
        group("Plenitudo", "Cross-domain correspondences | Shared structure versus shared vocabulary | A bridge with explicit maps and hypotheses | What synthesis leaves unresolved"),
        group("To Pan", "Whole-and-part descriptions | Composition of local models | Failure of a common global account | Extending the atlas without a final-totality claim"),
        group("The Observer Relay", "Accessible questions and records | Bounded memory and action policies | Transport between observer models | Observer changes without cosmic observer primacy"),
        group("The Meaning Bridge", "Formal symbols and intended interpretations | Measurement and calibration procedures | Empirical reference versus metadata | Tests that could reject the proposed correspondence"),
        group("The Experience Question", "A proposed model of experience | Reports, mechanisms, and formal encodings | Rival consciousness explanations | The separate evidence needed for a mind–physics bridge"),
        group("The Anomalon Workshop", "A component-level architecture | Interfaces with stated preservation conditions | Implemented, tested, and proposed components | Integration failures that remain visible"),
        group("The Open Horizon", "New structures outside the current catalogue | Questions that change the model class | A falsifiable next research target | A curriculum that can acquire new stable headings"),
    ]),
]

# Navigation describes research topics. It does not independently verify the
# research corpus or certify that a heading has a completed paper behind it.
RESEARCH_INTROS = {
    "Pre-Genesis": "Study the declared starting objects, operations, and assumptions before any derivation is claimed.",
    "S(n), MSS-N": "Study level-indexed structure, obligations, realizations, and the maps needed to justify passage between descriptions.",
    "Genesis & Genesis Ongoing": "Keep the sealed derivation, separate readings, continuation histories, and later bridge obligations distinct.",
    "Finite Obstruction Calculus": "Study exact finite obstruction, admissible repair, transport, and the certificates needed to support an exactness claim.",
    "Projection Obstruction": "Ask which distinctions and answers survive a supplied projection, and what is required to recover them.",
    "Adaptive Reasoning": "Study support, revision, bounded agency, host verification, and the interfaces of the proposed reasoning systems.",
    "Mind, Body, Consciousness": "Separate physical mechanisms, behavioral records, formal representations, and interpretations of experience.",
    "Cognitive Warfare: Actors, Institutions, and the Limits of Superintelligence": "Study actor-specific information, institutional decisions, defensive information integrity, and the exact scope of capability bounds.",
    "Theory of Finite Quantum Mechanics": "Study exact finite constructions and their priced assumptions. Topic coverage does not imply a complete derivation of quantum mechanics or closure of the listed open questions.",
    APEIRON_TITLE: "Apeiron is the proposed umbrella for investigating relations, context, and representation. An overarching account of what exists, a Hilbert-space realization, or consciousness bridge requires its own definitions and evidence.",
}

PROGRAMME_INFO = {
    name: (subcategory, question, units)
    for name, subcategory, question, units in APEIRON_PROGRAMMES
}

# Every stage declared in the inspected finite-QM index has a navigation
# destination. This is a scope map, not a proof or completion certificate.
SOURCE_STAGE_COVERAGE = {
    "PREGENESIS": "Pre-Genesis",
    "GENESIS": "Genesis & Genesis Ongoing",
    "MSSN_SN": "S(n), MSS-N",
    "WDP": "Witnessed Difference Programme",
    "L1_EMERGENCE": "The Finite-QM Assumption Ledger",
    "L1_TO_L2": "The Finite-QM Assumption Ledger",
    "FINITE_QM_CORE": "Finite Carriers and State Spaces",
    "FINITE_QM_DYNAMICS": "Finite Dynamics",
    "FINITE_QM_STRUCTURE": "Symmetry and Wigner-Type Questions",
    "IMPLEMENTATION": "Implementation, Parity, and Custody",
    "DRESSING_FIELD": "Dressing Field Method",
    "MUTUALLY_UNBIASED_BASES": "Mutually Unbiased Bases",
    "FERMION_SIGN": "Fermion Sign Problem",
    "TENSOR_COMPOSITION": "Composition and Local Tomography",
    "FINITE_OBSTRUCTION": "Finite Obstruction Calculus",
    "AUTHORIZATION": "Authorization and Evidence",
    "FINITE_HILBERT": "Finite Carriers and State Spaces",
    "FINITE_QM_INFORMATION": "Preparation, Effects, and Probabilities",
    "FINITE_GAUGE": "Finite Gauge and Electroweak Programmes",
    "FINITE_QED": "Finite Gauge and Electroweak Programmes",
    "FINITE_ELECTROWEAK": "Finite Gauge and Electroweak Programmes",
    "FINITE_QCD": "Finite QCD and Strong Interactions",
    "FINITE_TOPOLOGICAL": "Finite Topological Models",
    "FINITE_QG": "Finite Quantum-Gravity Questions",
    "CONTINUUM_INTERFACE": "The Continuum Interface",
    "IMPLEMENTATION_CORE": "Implementation, Parity, and Custody",
    "IMPLEMENTATION_SIBLING": "Implementation, Parity, and Custody",
    "ENGINE_CUSTODY": "Implementation, Parity, and Custody",
    "MAJORANA": "Majorana and Stabilizer Structures",
    "COMPUTATION": "Computation and Constructor-Theory Comparisons",
    "CONSTRUCTOR_THEORY": "Computation and Constructor-Theory Comparisons",
    "CAUSAL_QFT": "Causal Quantum Field Theory",
    "ADS_CFT": "AdS/CFT and Holographic Comparisons",
    "LOOP_QUANTUM_GRAVITY": "Loop Quantum Gravity Comparisons",
    "GENESIS_TO_HIGHER": "Genesis to Higher Structure",
    "OBSERVER_PRESHEAF": "Observer Presheaves",
}


def research_nodes(items, parents=()):
    for title, children in items:
        node_id = "--".join(slug(part) for part in (*parents, title))
        yield node_id, title, children, parents
        yield from research_nodes(children, (*parents, title))


RESEARCH_NODES = list(research_nodes(RESEARCH))
RESEARCH_IDS = {node_id for node_id, _, _, _ in RESEARCH_NODES}
if len(RESEARCH_IDS) != len(RESEARCH_NODES):
    raise ValueError("Research headings produce duplicate hierarchical IDs")

TITLE_COUNTS = Counter(title for _, title, _, _ in RESEARCH_NODES)
SLUG_COUNTS = Counter(slug(title) for _, title, _, _ in RESEARCH_NODES)
RESEARCH_BY_TITLE = {
    title: node_id
    for node_id, title, _, _ in RESEARCH_NODES
    if TITLE_COUNTS[title] == 1
}
if len(SOURCE_STAGE_COVERAGE) != 36:
    raise ValueError("The research stage map must cover all 36 declared stages")
if not set(SOURCE_STAGE_COVERAGE.values()) <= set(RESEARCH_BY_TITLE):
    raise ValueError("A declared research stage has no unique navigation destination")


def research_href(title: str) -> str:
    return "/research/#" + RESEARCH_BY_TITLE[title]


PROGRAMME_DESCRIPTIONS = {
    "Local Green Global Red (LGGR)": "Study why local checks can pass while shared constraints remain incompatible.",
    "Proposal Fidelity Protocol (PFP)": "Separate proposals, independent host checks, bounded repair, and replayable records.",
    "Anomalon Topological Processing Unit & AutoP Compiler": "Explore proposed processing primitives, compiler contracts, and realization obligations.",
    "Project Codename Woland: Omega Engine": "Study bounded execution, typed transitions, continuation, and runtime custody.",
}
PROGRAMS = [
    (name, PROGRAMME_DESCRIPTIONS.get(name, description), href or research_href(name))
    for name, description, href in PROGRAMS
]


EXTRA_CSS = """
<style>
.an-curriculum [hidden]{display:none!important}
.an-curriculum .an-search{display:grid;gap:.4rem;max-width:42rem;margin:1.5rem 0}
.an-curriculum .an-search label{font-weight:650}
.an-curriculum .an-search input{box-sizing:border-box;width:100%;padding:.75rem;
 border:1px solid var(--an-line-strong,#c9cdc8);border-radius:6px;background:var(--an-surface,#fff);color:inherit;font:inherit}
.an-curriculum .an-search-status{font-size:.9rem;min-height:1.5em}
.an-curriculum .an-unit{margin:1rem 0;border:1px solid var(--an-line,#e2e4e1);border-radius:6px;background:var(--an-surface,#fff)}
.an-curriculum .an-unit>summary{padding:.8rem;cursor:pointer}
.an-curriculum .an-unit-heading{display:inline;font-size:1rem;margin:0;line-height:1.6}
.an-curriculum .an-unit-heading small{display:block;margin:.3rem 0 0 1rem;font-size:.85rem;font-weight:400}
.an-curriculum .an-unit-body{padding:0 .85rem .85rem}
.an-curriculum .an-table-wrap{overflow-x:auto}
.an-curriculum table{width:100%;border-collapse:collapse;margin:.6rem 0}
.an-curriculum th,.an-curriculum td{text-align:left;vertical-align:top;padding:.65rem .4rem;
 border-bottom:1px solid var(--an-line,#e2e4e1);overflow-wrap:anywhere}
.an-curriculum thead th,.an-curriculum th[scope=row],.an-curriculum td:last-child{white-space:nowrap;overflow-wrap:normal}
.an-curriculum th[scope=row]{width:5ch;font-variant-numeric:tabular-nums}
.an-curriculum td:last-child{width:4ch}
.an-curriculum abbr[title]{text-decoration:underline dotted;cursor:help}
.an-curriculum caption{text-align:left;font-weight:600;padding:.4rem 0}
.an-curriculum .an-scope{border-left:3px solid var(--an-accent,#12706c);padding:.2rem 1rem;margin:1rem 0}
.an-curriculum .an-start{background:var(--an-accent-soft,#e2f0ee);border-radius:6px;padding:16px 20px;margin:1.5rem 0}
.an-curriculum .an-start h3{margin:0 0 .5rem;font-size:1.05rem}
.an-curriculum .an-start p{margin:.5rem 0}
.an-curriculum .an-answer{margin:.5rem 0}
.an-curriculum .an-answer summary{cursor:pointer;color:var(--an-accent,#12706c);font-weight:500}
.an-curriculum .an-legend{display:flex;flex-wrap:wrap;gap:.5rem 1rem;padding:0;list-style:none}
.an-curriculum [id],.an-topic[id]{scroll-margin-top:6rem}
.an-curriculum a:focus-visible,.an-curriculum summary:focus-visible,.an-curriculum input:focus-visible{
 outline:3px solid var(--an-accent,#12706c);outline-offset:3px}
@media(max-width:600px){.an-curriculum .an-unit-body{padding:0 .45rem .6rem}
 .an-curriculum th,.an-curriculum td{padding:.55rem .25rem}}
</style>
"""

ENHANCEMENT = r"""
<script>
document.addEventListener("DOMContentLoaded", function () {
  const input = document.getElementById("lesson-search");
  const rows = Array.from(document.querySelectorAll(".an-lesson-row"));
  const units = Array.from(document.querySelectorAll(".an-unit"));
  const volumes = Array.from(document.querySelectorAll(".an-volume"));
  const status = document.getElementById("lesson-search-status");
  let savedOpen = null;
  function normalize(value) {
    return value.normalize("NFKD").replace(/[\u0300-\u036f]/g, "").toLowerCase();
  }
  function filterLessons() {
    if (!input) return;
    const terms = normalize(input.value).trim().split(/\s+/).filter(Boolean);
    if (terms.length && savedOpen === null) {
      savedOpen = new Set(units.filter(unit => unit.open).map(unit => unit.id));
    }
    let visible = 0;
    rows.forEach(row => {
      const text = normalize(row.dataset.search);
      row.hidden = !terms.every(term => text.includes(term));
      if (!row.hidden) visible++;
    });
    units.forEach(unit => {
      unit.hidden = !Array.from(unit.querySelectorAll(".an-lesson-row")).some(row => !row.hidden);
      if (terms.length) unit.open = !unit.hidden;
      else if (savedOpen !== null) unit.open = savedOpen.has(unit.id);
    });
    if (!terms.length) savedOpen = null;
    volumes.forEach(volume => {
      volume.hidden = !Array.from(volume.querySelectorAll(".an-unit")).some(unit => !unit.hidden);
    });
    status.textContent = visible.toLocaleString() + " of " + rows.length.toLocaleString() +
      " lessons" + (terms.length ? " match." : ".");
  }
  function revealHash() {
    if (!location.hash) return;
    let id;
    try { id = decodeURIComponent(location.hash.slice(1)); } catch (_) { return; }
    const target = document.getElementById(id);
    if (!target) return;
    if (input && target.closest("[hidden]")) {
      input.value = "";
      filterLessons();
    }
    let element = target;
    while (element) {
      if (element.tagName === "DETAILS") element.open = true;
      element = element.parentElement;
    }
    target.scrollIntoView({block: "start"});
    if (!target.hasAttribute("tabindex")) target.setAttribute("tabindex", "-1");
    target.focus({preventScroll: true});
  }
  if (input) {
    input.addEventListener("input", filterLessons);
    input.addEventListener("keydown", function (event) {
      if (event.key === "Escape") { input.value = ""; filterLessons(); }
    });
    filterLessons();
  }
  window.addEventListener("hashchange", revealHash);
  revealHash();
});
</script>
"""


def page(title: str, current: str, body: str, description: str) -> str:
    nav = []
    for label, href, key in NAV:
        active = ' aria-current="page"' if key == current else ""
        nav.append(f'<a href="{e(href)}"{active}>{e(label)}</a>')
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<link rel="icon" type="image/svg+xml" href="/ds/v1/favicon.svg">
<link rel="stylesheet" href="/ds/v1/anomalon.css">
{THEME_INIT}
<title>{e(title)}</title>
<meta name="description" content="{e(description)}">
{EXTRA_CSS}
</head>
<body class="an">
<header class="an-header"><div class="an-header__in">
  <a class="an-brand" href="/">{MARK} Anomalon</a>
  <button class="an-btn an-btn--ghost an-nav__toggle" aria-expanded="false" aria-controls="an-nav">Menu</button>
  <nav class="an-nav" id="an-nav" aria-label="Main">{''.join(nav)}</nav>
  {THEME_BUTTON}
</div></header>
{body}
<footer class="an-footer"><div class="an-footer__in"><span>© {YEAR} Anomalon</span><a href="/about/">About</a><a href="/contact/">Contact</a></div></footer>
<script src="/ds/v1/anomalon.js" defer></script>
{ENHANCEMENT}
</body>
</html>
"""


PLACEHOLDER_CHIP = '<span class="an-chip an-chip--mute">Placeholder</span>'
PLANNED_CHIP = '<span class="an-chip an-chip--mute">Headings planned</span>'
PROGRAMME_CHIP = '<span class="an-chip an-chip--mute">Research programme</span>'


def recorded_receipt() -> str:
    """The receipt on the home page, read from the recorded Workbench bundle (no hand-typed numbers)."""
    b = json.loads(RECORDED_BUNDLE.read_text(encoding="utf-8"))
    run, rec = b["prepare"], b["recorded"]
    check = b["checks"][b["default_fixture"]]
    counts = check["counts"]
    passed = f"{counts['accepted']} of {counts['total']} passed"
    outcome = {"VerifiedWithResiduals": ("warn", "Accepted with residuals"),
               "Verified": ("ok", "Host checks accepted")}.get(check["terminal"], ("mute", check["terminal"]))
    rows = [
        ("Your text", f"{run['seed']['bytes']} bytes · sha256 {run['seed']['sha256'][:8]}…", ""),
        ("Task the host found", run["family"]["id"], ""),
        ("Facts read, each with its bytes", str(len(run["family"]["facts"])), ""),
        ("Questions your text leaves open", str(len(run["unresolved"])), "warn"),
        ("Host checks", passed, "ok" if counts["accepted"] == counts["total"] else "warn"),
        ("Model calls", "0", ""),
    ]
    dl = "".join(f'<div class="an-receipt__row{" an-receipt__row--" + tone if tone else ""}"><dt>{e(k)}</dt><dd>{e(v)}</dd></div>'
                 for k, v, tone in rows)
    return (f'<figure class="an-receipt" aria-label="Receipt from the recorded Prompt Workbench example" style="margin:0">'
            f'<div class="an-receipt__head"><span class="an-receipt__title">Recorded example: compare two suppliers</span>'
            f'<span class="an-receipt__meta">{e(rec["recorded_at"][:10])} · engine {e(rec["engine_commit"][:7])}</span></div>'
            f'<dl>{dl}</dl>'
            f'<div class="an-receipt__foot"><span class="an-chip an-chip--{outcome[0]}">{e(outcome[1])}</span>'
            f'<a href="/workbench">Open this example →</a></div></figure>')


def home() -> str:
    def card(name, description, href, host, extra=""):
        feature = " an-tool--feature" if href == "/workbench" else ""
        return (f'<a class="an-tool{feature}" href="{e(href)}"><span class="an-tool__name">{e(name)}</span>'
                f'<span class="an-tool__desc">{e(description)}</span><span class="an-tool__host">{e(host)}</span></a>')
    tools = "".join(card(*t) for t in TOOLS)
    programmes = []
    for name, description, href in PROGRAMS:
        if href:
            programmes.append(f'<a class="an-tool" href="{e(href)}"><span class="an-tool__name">{e(name)}</span>'
                              f'<span class="an-tool__desc">{e(description)}</span><span class="an-tool__host">anomalon.com{e(href.split("#")[0])}</span></a>')
        else:
            programmes.append(f'<div class="an-tool an-tool--placeholder" id="{slug(name)}"><span class="an-tool__name">{e(name)} {PLACEHOLDER_CHIP}</span>'
                              f'<span class="an-tool__desc">{e(description)}</span></div>')
    body = f"""<main class="an-home">
<section class="an-hero"><div class="an-wrap an-hero__in">
<div class="an-hero__text">
<span class="an-eyebrow">Tools that show their evidence</span>
<h1>Every answer comes with its receipt.</h1>
<p class="an-hero__lede">Each Anomalon tool checks a claim (a prompt, a schema, a cache, an AI answer) and returns what it read, what it checked, and what is still open. A model&rsquo;s answer stays a proposal until the host&rsquo;s checks have run.</p>
<div class="an-hero__actions"><a class="an-btn an-btn--primary an-btn--lg" href="/workbench">Try the Prompt Workbench</a><a class="an-btn an-btn--lg" href="/research/">Browse the research</a></div>
<p class="an-hero__note">The example runs without signing in. No model is called.</p>
</div>
{recorded_receipt()}
</div></section>
<div class="an-wrap">
<section class="an-band" aria-labelledby="how"><div class="an-band__head"><h2 id="how">How a result is made</h2></div>
<ol class="an-steps">
<li><span class="an-steps__n">01</span><b>Proposal</b><p>A model, a person or a script proposes an answer. On its own it carries no authority.</p></li>
<li><span class="an-steps__n">02</span><b>Host checks</b><p>Checks written as data test the proposal against your input. Each fact points back to the bytes it came from.</p></li>
<li><span class="an-steps__n">03</span><b>Receipt</b><p>You get the result, the questions still open, and a record you can replay. A spent budget is reported as spent, never as a proof.</p></li>
</ol></section>
<section class="an-band" aria-labelledby="tools"><div class="an-band__head"><h2 id="tools">Tools</h2><p>Open a tool, or start from its recorded example.</p></div>
<div class="an-tools">{tools}</div></section>
<section class="an-band" aria-labelledby="programs"><div class="an-band__head"><h2 id="programs">Research and programmes</h2><p>The mathematics and protocols the tools are built on.</p></div>
<div class="an-tools an-tools--3">{''.join(programmes)}</div></section>
</div></main>"""
    return page("Anomalon", "tools", body,
                "Anomalon builds tools that check what software and models claim, and show the evidence behind each answer.")


def research_nav(items, parents=()) -> str:
    out = []
    for title, children in items:
        node_id = "--".join(slug(part) for part in (*parents, title))
        nested = ""
        if children:
            nested = (f'<details class="an-research-toc"><summary>Subtopics ({len(children)})</summary>'
                      f'{research_nav(children, (*parents, title))}</details>')
        out.append(f'<li><a href="#{node_id}">{e(title)}</a>{nested}</li>')
    return "<ol>" + "".join(out) + "</ol>"


def research_topics(items, level: int = 2, parents=()) -> str:
    out = []
    for title, children in items:
        node_id = "--".join(slug(part) for part in (*parents, title))
        heading = f"h{min(level, 6)}"
        alias = slug(title)
        alias_attr = ""
        if (alias != node_id and SLUG_COUNTS[alias] == 1
                and alias not in RESEARCH_IDS and alias != "research-evidence"):
            alias_attr = f' id="{alias}"'
        chip = PROGRAMME_CHIP if not parents else ""
        note = ""
        if not parents:
            note = f'<p>{e(RESEARCH_INTROS[title])}</p>'
        elif title in PROGRAMME_INFO:
            subcategory, question, numbers = PROGRAMME_INFO[title]
            links = ", ".join(f'<a href="/education/#unit-{n:02d}">Unit {n}</a>' for n in numbers)
            note = (f'<p class="an-label">{e(subcategory)}</p><p>{e(question)}</p>'
                    f'<p>Education connections: {links}.</p>')
        nested = research_topics(children, level + 1, (*parents, title)) if children else ""
        leaf = " an-topic--leaf" if parents and not children else ""
        out.append(f'<section class="an-topic{leaf}" id="{node_id}"><{heading}{alias_attr}>'
                   f'{e(title)} {chip}</{heading}>{note}{nested}</section>')
    return "".join(out)


def research_data() -> dict:
    def pack(items, parents=()):
        result = []
        for title, children in items:
            node_id = "--".join(slug(part) for part in (*parents, title))
            result.append({"id": node_id, "title": title,
                           "url": "/research/#" + node_id,
                           "status": "Research programme" if not parents else "Research topic heading",
                           "children": pack(children, (*parents, title))})
        return result
    return {"name": "Anomalon Research", "updated": UPDATED,
            "scope": "Complete named navigation hierarchy for the selected programmes; not a certification of research completion or every source declaration.",
            "counts": {"programmes": len(RESEARCH), "headings": len(RESEARCH_NODES),
                       "subcategories": sum(bool(c) and bool(p) for _, _, c, p in RESEARCH_NODES),
                       "leaf_headings": sum(not c for _, _, c, _ in RESEARCH_NODES)},
            "source_stage_navigation": {stage: research_href(title) for stage, title in SOURCE_STAGE_COVERAGE.items()},
            "topics": pack(RESEARCH)}


def docs(title: str, lede: str, nav_html: str, topics_html: str,
         current: str, description: str) -> str:
    body = f"""<div class="an-docs">
<details class="an-lhnav" open><summary>Contents</summary>
<div class="an-lhnav__body"><div class="an-label an-lhnav__title">{e(title)}</div>
<nav aria-label="Page contents">{nav_html}</nav></div></details>
<main class="an-docs__main"><header><h1>{e(title)}</h1><p>{e(lede)}</p></header>{topics_html}</main>
</div>"""
    return page(title, current, body, description)



def research() -> str:
    info = research_data()["counts"]
    scope = (
        '<section class="an-topic" id="research-evidence"><h2>Evidence and research boundaries</h2>'
        '<p>This page completes the named topic hierarchy. A heading is not a claim that its paper, proof, experiment, '
        'or implementation is complete. Read source-level evidence for the actual result and its hypotheses.</p>'
        '<p>Keep supplied definitions, proved statements, bounded computations, imported assumptions, empirical records, '
        'interpretations, refutations, and open conjectures separate. A local check does not automatically settle a global claim.</p>'
        '<p>Source orientation: <a href="https://github.com/dbccpage/19L57G1">the sealed Genesis record</a> and '
        '<a href="https://github.com/dbccpage/theory_of_finite_quantum_mechanics">the finite-QM evidence index</a>. '
        'The source-stage navigation map covers its 36 declared stages, including stages without developed node records.</p>'
        '<p>Contextuality references: <a href="https://quantum.cloud.ibm.com/learning/en/courses/basics-of-quantum-information/entanglement-in-action/chsh-game">the IBM CHSH example</a> and '
        '<a href="https://arxiv.org/abs/1102.0264">the Abramsky–Brandenburger framework</a>. '
        'These do not establish the proposed Apeiron structure or a consciousness bridge.</p>'
        '<p><a href="/research/topics.json">Download the research hierarchy and stage-navigation map</a>.</p></section>'
    )
    lede = (f'{info["programmes"]} programmes, {info["subcategories"]} subcategories, and '
            f'{info["leaf_headings"]} individually named topic headings, from Pre-Genesis through finite quantum mechanics and Apeiron. '
            'These are research directions with source-specific evidence, not a blanket claim of completed results.')
    return docs("Anomalon Research", lede, research_nav(RESEARCH), research_topics(RESEARCH) + scope,
                "research", "The Anomalon research hierarchy: Pre-Genesis, S(n), Genesis, obstruction, reasoning, observers, finite quantum mechanics, and Apeiron.")


def quantum_bridge() -> str:
    headings = ["The measurement menu", "The correlation record", "The Bell assumption ledger",
                "The CHSH boundary", "The Hilbert realization", "The context-cover question"]
    items = "".join(f"<li>{e(title)}</li>" for title in headings)
    return ('<aside class="an-scope"><h4>Planned bridge: Bell scenarios and contextual models</h4>'
            f'<ol>{items}</ol>'
            '<p>State the local-model assumptions, including setting independence, before comparing the specified quantum prediction. '
            'Bell-type results do not by themselves establish a containerless cosmos or a theory of consciousness.</p>'
            '<p>Continue to Units 22–25 and 69. References: '
            '<a href="https://quantum.cloud.ibm.com/docs/en/tutorials/chsh-inequality">CHSH bounds</a> and '
            '<a href="https://arxiv.org/abs/1102.0264">local-to-global contextuality</a>.</p></aside>')


def status_chip(lesson: dict) -> str:
    label = STATUS_LABELS.get(lesson.get("status", "planned"))
    return f' <span class="an-chip an-chip--{"ok" if label == "Available" else "mute"}">{label}</span>' if label else ""


def unit_progress(unit: dict) -> str:
    written = sum(lesson.get("status", "planned") != "planned" for lesson in unit["lessons"])
    return f"{written} of {len(unit['lessons'])} written" if written else "Headings planned"


def written_sentence() -> str:
    written = n_written()
    if not written:
        return "Lesson texts are still to be written; each title is a planned heading."
    return (f"{written:,} of {n_lessons():,} have text so far; the rest are planned headings. "
            "Only lessons marked Available have been checked.")


def education() -> str:
    contents, sections = [], []
    for roman, volume_title in VOLUMES:
        selected = [unit for unit in UNITS if unit["volume"] == roman]
        unit_nav = "".join(f'<li><a href="#{unit["id"]}">Unit {unit["number"]}: {e(unit["title"])}</a></li>' for unit in selected)
        contents.append(f'<li><a href="#volume-{roman.lower()}">{roman}. {e(volume_title)}</a><ol>{unit_nav}</ol></li>')
        unit_html = []
        for unit in selected:
            rows = []
            for lesson in unit["lessons"]:
                search_text = f'Lesson {lesson["number"]} {lesson["title"]} {unit["title"]} {volume_title} {LANES[lesson["lane"]]}'
                rows.append(f'<tr class="an-lesson-row" id="{lesson["id"]}" tabindex="-1" data-search="{e(search_text)}">'
                            f'<th scope="row">{lesson["number"]}</th><td><a href="#{lesson["id"]}">{e(lesson["title"])}</a>{status_chip(lesson)}</td>'
                            f'<td><abbr title="{e(LANES[lesson["lane"]])}">{lesson["lane"]}</abbr></td></tr>')
            prerequisites = ", ".join(f'<a href="#unit-{number:02d}">Unit {number}</a>' for number in unit["prerequisites"])
            prerequisite_html = f'<p>Proposed prerequisites: {prerequisites}.</p>' if prerequisites else '<p>Begin here. No formal prerequisites are assumed.</p>'
            extra = quantum_bridge() if unit["number"] == 9 else ""
            if unit["number"] == 57:
                extra = ('<aside class="an-scope"><h4>Keep the consciousness bridge explicit</h4>'
                         '<p>Encoding an observer as a vertex is a representation choice. A nonzero cohomology group '
                         'does not by itself demonstrate experience or consciousness.</p></aside>')
            opened = " open" if unit["number"] == 1 else ""
            unit_html.append(f'<details class="an-unit" id="{unit["id"]}"{opened}><summary>'
                             f'<h3 class="an-unit-heading">Unit {unit["number"]}: {e(unit["title"])}'
                             f'<small>Lessons {unit["first"]}–{unit["last"]} · {unit_progress(unit)}</small></h3></summary>'
                             f'<div class="an-unit-body">{prerequisite_html}<div class="an-table-wrap"><table>'
                             f'<caption>Unit {unit["number"]}: lessons</caption>'
                             '<thead><tr><th scope="col">Lesson</th><th scope="col">Heading</th><th scope="col">Lane</th></tr></thead>'
                             f'<tbody>{"".join(rows)}</tbody></table></div>{extra}</div></details>')
        sections.append(f'<section class="an-topic an-volume" id="volume-{roman.lower()}">'
                        f'<h2>Volume {roman}: {e(volume_title)}</h2><p class="an-label">Lessons {selected[0]["first"]}–{selected[-1]["last"]}</p>'
                        f'{"".join(unit_html)}</section>')
    legend = "".join(f'<li><strong>{key}</strong> — {e(label)}</li>' for key, label in LANES.items())
    introduction = (f'<div class="an-curriculum"><section aria-labelledby="education-atlas"><h2 id="education-atlas">Apeiron: The Open Atlas of Relations</h2>'
                    '<p>Start with a distinction, then follow relations into mathematics, science, living systems, intelligence, and the limits of our models. '
                    'Triangles and simplices are recurring teaching tools; they do not alone derive every later subject.</p>'
                    f'<p>Every lesson is named below. {written_sentence()}</p>'
                    '<aside class="an-start" aria-labelledby="start-here"><h3 id="start-here">New here? Start with three dots</h3>'
                    '<p>No algebra or past coursework is needed. Put three dots on paper and join every pair with a line. '
                    'You have drawn a triangle: three things and the three relations between them.</p>'
                    '<p>Now name the dots <em>a</em>, <em>b</em> and <em>c</em>. The lines become <em>ab</em>, <em>bc</em> and <em>ca</em>. '
                    'That is all notation is at first: a short name for something you already drew.</p>'
                    '<p><strong>Predict before you read on:</strong> with four dots, every pair joined, how many lines are there?</p>'
                    '<details class="an-answer"><summary>Show the answer</summary><p>Six: four dots give six pairs. '
                    'Lesson 1 starts from exactly this kind of counting.</p></details>'
                    '<p><a href="#unit-01">Go to Unit 1</a>. Each unit lists its lessons in order; take them one at a time.</p></aside>'
                    f'<ul class="an-legend" aria-label="Evidence lanes">{legend}</ul>'
                    '<p>Lane labels describe subjects, not proof certificates. Prerequisites are a proposed route, not a completed beginner-comprehension audit.</p>'
                    '<p><a href="/education/curriculum.json">Download the curriculum data</a> · '
                    '<a href="/research/#apeiron-the-open-atlas-of-relations">Explore the research programmes</a></p>'
                    '<div class="an-search"><label for="lesson-search">Find a lesson or subject</label>'
                    '<input id="lesson-search" type="search" placeholder="Try Bell, calculus, memory, or Lesson {n_lessons()}" '
                    'aria-describedby="lesson-search-status" autocomplete="off">'
                    '<p id="lesson-search-status" class="an-search-status" role="status" aria-live="polite">{n_lessons():,} lessons.</p></div>'
                    '<noscript><p>Use the contents links and open the unit sections to browse all headings.</p></noscript></section>')
    ending = (f'<section class="an-topic" id="beyond-1024"><h2>Beyond Lesson {n_lessons():,}: the open horizon</h2>'
              '<p>The final lesson opens a research question rather than claiming to classify every possible thing. '
              'Continue with <a href="/research/#hyperuranius">Hyperuranius</a>, '
              '<a href="/research/#omnium">Omnium</a>, <a href="/research/#plenitudo">Plenitudo</a>, '
              'and <a href="/research/#to-pan">To Pan</a>.</p></section></div>')
    return docs("Anomalon Education",
                f"{counts_phrase()}. Begin at Lesson 1, browse a subject, or follow the proposed prerequisites.",
                "<ol>" + "".join(contents) + f'<li><a href="#beyond-1024">Beyond Lesson {n_lessons():,}</a></li></ol>',
                introduction + "".join(sections) + ending, "education",
                "Apeiron: the Anomalon education hierarchy, from first distinctions to open research questions.")


def about() -> str:
    body = """<main class="an-page an-page--prose"><h1>About</h1>
<p>Anomalon builds small tools that check what software and models claim, and show the evidence behind each answer.</p>
<p>Every result can be replayed. If a tool can't decide, it says so instead of guessing.</p>
<p>Anomalon is run by Jeremy H. Carroll.</p></main>"""
    return page("About · Anomalon", "about", body, "About Anomalon.")


def contact() -> str:
    body = """<main class="an-page an-page--prose"><h1>Contact</h1>
<p>Questions, bugs or collaboration: write directly.</p>
<dl class="an-dl"><dt>Email</dt><dd><a href="mailto:ooutwire@pm.me">ooutwire@pm.me</a></dd>
<dt>Code</dt><dd><a href="https://github.com/dbccpage">github.com/dbccpage</a></dd>
<dt>Bugs</dt><dd>Open an issue on the tool's repository.</dd></dl></main>"""
    return page("Contact · Anomalon", "contact", body, "Contact Anomalon.")


def curriculum_data() -> dict:
    return {"name": APEIRON_TITLE, "updated": UPDATED,
            "status": "Complete heading hierarchy; lesson bodies in progress",
            "counts": {"volumes": len(VOLUMES), "units": len(UNITS), "lessons": n_lessons(), "written": n_written()},
            "evidence_lanes": LANES,
            "volumes": [{"roman": roman, "title": title, "url": f"/education/#volume-{roman.lower()}"}
                        for roman, title in VOLUMES],
            "units": [{**unit, "url": f'/education/#{unit["id"]}',
                       "lessons": [{**lesson, "url": f'/education/#{lesson["id"]}',
                                    **({} if FROM_EXPORT else {"legacy_grid_id": lesson["number"] - 1})}
                                   for lesson in unit["lessons"]]} for unit in UNITS],
            "research_programmes": [{"name": name, "subcategory": subcategory, "question": question,
                                     "education_units": unit_numbers, "url": f"/research/#{slug(name)}"}
                                    for name, subcategory, question, unit_numbers in APEIRON_PROGRAMMES]}


def write(output: Path, relative: str, text: str) -> None:
    path = output / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")
    print("wrote", path)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT.parent / "public", help="Website output directory (default: ../public)")
    parser.add_argument("--curriculum", type=Path, help="dist/curriculum.json from the curriculum repository "
                        "(default: the headings embedded in this file)")
    args = parser.parse_args()
    if args.curriculum:
        use_export(args.curriculum)
    output = args.output.resolve()
    for relative, render in (("index.html", home), ("about/index.html", about),
                             ("contact/index.html", contact), ("research/index.html", research),
                             ("education/index.html", education)):
        write(output, relative, render())
    write(output, "education/curriculum.json", json.dumps(curriculum_data(), ensure_ascii=False, indent=2) + "\n")
    write(output, "research/topics.json", json.dumps(research_data(), ensure_ascii=False, indent=2) + "\n")
    print(f"Built five pages, the curriculum export, and the research export: {counts_phrase()}, {n_written():,} with text.")


if __name__ == "__main__":
    main()
