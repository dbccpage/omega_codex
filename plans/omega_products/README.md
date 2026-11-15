# What Omega Codex can support

**Status: planning reference only; development stopped on 2026-11-14.**

The user's purpose is to understand what Omega Codex can support and what a
possible language or hardware realization would look like. The priority is
improving Omega Engine. A separate compiler, processor product, physical build
or new swarm benchmark is not the current objective. S5 is parked and has not
been implemented. The January 1, 2027 hardware reminder has been disabled;
there is no scheduled restart.

This folder is the planning home. Existing committed designs, code, proofs,
receipts and source manifests remain at their original paths as evidence.
The previously uncommitted [S5 proposal](S5_PROPOSAL.md) is retained here as an
unapproved historical proposal, not a work queue. Its effort estimates and
performance targets are not commitments.

## Useful support for Omega Engine

| Codex support | Potential use in the Engine | Evidence boundary |
|---|---|---|
| Observation-relative distinction and behavioral equivalence | State which distinctions a solver must retain before merging states or reusing results. | DER-39 concerns supplied observations and admitted continuations. Equality of one output does not establish interchangeable future behavior or equivalent prompts. |
| Information obstruction and priced observation | Explain why available information cannot choose a repair, and which additional observation resolves that ambiguity. | DER-338/339 and the C5 model supply a finite example with truthful, non-mutating instruments and declared prices. General tool choice still needs a faithful task model. |
| Feasibility, repair and certificates | Return a candidate with checkable evidence, or an explicit residual, rather than treating search failure as impossibility. | DER-342's minimum compares permitted edits on the supplied five-edge F2 board by Hamming cost. It is not a general minimum-repair theorem for prose or arbitrary programs. |
| Finite object/function/relation semantics | Specify how typed data transformations and queries compose, even when the Engine continues to use its existing implementation language. | The selected S3 core has typing and semantic theorems; the entire Rust parser/compiler/runtime is not thereby proved correct. |
| Bound evidence and resource accounting | Distinguish a proposed answer, a checked answer, a replay, and an actual observation; make budgets and outstanding obligations visible. | Existing S1–S4 contracts illustrate these distinctions. Applying them to the Engine requires a separate, agreed integration and an appropriate trust model. |

These are foundations and candidate applications. They do not establish that
Omega Engine already implements them, that a new language is necessary, or
that a broad performance advantage has been demonstrated.

## What a hardware idea should provide

An appropriate design artifact is a finite specification, a circuit diagram
or netlist, a mapping between logical inputs and outputs, and explicit
assumptions about realization. The existing C5 XOR
[schematic](../../dag/derivations/integration/omega_products_2026-11-13/atpu_c5_schematic.svg)
and [netlist](../../dag/derivations/integration/omega_products_2026-11-13/atpu_c5_netlist.tsv)
already illustrate what such a device could look like. They can be explained
and reasoned about without assembling a breadboard.

Lean can establish statements about the admitted model; independent finite
Rust checks can exercise a declared scope. If a later Engine question calls
for it, a separately agreed HDL/RTL model could be simulated or checked for
equivalence on a laptop. An FPGA is one possible realization target; a board
purchase is not a prerequisite for a circuit model. No HDL implementation,
new toolchain installation or online simulation job is requested now.

Logical correctness, synthesis estimates and measured device behavior are
different evidence. A simulation cannot establish physical timing, power,
signal integrity or an advantage over NVIDIA hardware. Those claims are
unnecessary for the present theoretical support question.

## Retained designs and results

| Material | Reference and present role |
|---|---|
| Mathematical map, symbols and DAG connections | [Original product map](../../dag/derivations/integration/omega_products_2026-11-13/README.md) and [provenance](../../dag/derivations/integration/omega_products_2026-11-13/PROVENANCE.md); research possibilities with explicit admissions and gaps. |
| Language design | [LANGUAGE.md](../../dag/derivations/integration/omega_products_2026-11-13/LANGUAGE.md), [S2 proposal](../../dag/derivations/integration/omega_products_2026-11-13/S2_PROPOSAL.md), [S3 proposal](../../dag/derivations/integration/omega_products_2026-11-13/S3_PROPOSAL.md); retained designs, not a compiler development schedule. |
| Hardware design and physical plan | [HARDWARE.md](../../dag/derivations/integration/omega_products_2026-11-13/HARDWARE.md), [S4 proposal](../../dag/derivations/integration/omega_products_2026-11-13/S4_PROPOSAL.md), [physical plan](../../dag/derivations/integration/omega_products_2026-11-13/s4/PHYSICAL_TEST_PLAN.md); reference material, with no buying, assembly or testing scheduled. |
| Agent and performance experiments | [EXPERIMENTS.md](../../dag/derivations/integration/omega_products_2026-11-13/EXPERIMENTS.md) and [parked S5](S5_PROPOSAL.md); hypotheses and possible tests, not an active programme. |
| Existing finite implementations and checks | [S1 review](../../dag/derivations/integration/omega_products_2026-11-13/s1/review/REPORT.md), [S2 profile](../../code/rust/autop_s2/README.md), [S3 proof boundary](../../dag/derivations/integration/omega_products_2026-11-13/s3/README.md), [S4 review](../../dag/derivations/integration/omega_products_2026-11-13/s4/review/REVIEW.md); retain their exact scopes and historical results. |

Any future work starts from a concrete Omega Engine need and an agreed small
model or theorem that could help address it. This record starts no new slice.
No additional code, proof, benchmark, hardware work, commit or PR is authorized
by storing these plans.
