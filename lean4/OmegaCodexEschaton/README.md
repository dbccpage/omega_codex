# OmegaCodexEschaton (`lean4/OmegaCodexEschaton/`)

File-by-file Lean `v4.33.0` (core only, zero Mathlib, zero `sorry`) reconstruction of the Genesis-to-Cosmos derivation chain.

## Working Discipline

1. **One Lean file at a time:** Each module enters only after minimal/compressed review across Codex, Gemini, Astra, Sol, and Nemotron, with explicit terms (`holds_on` / supplied premises) and finite counterexamples testing each hypothesis.
2. **Paired two-column pedagogy:** Every module is paired with a two-column plain-English + strict-math visual guide in [`../../education/4_genesis_primitives/omega_codex_eschaton/`](../../education/4_genesis_primitives/omega_codex_eschaton/README.md) (child-level intuition on the left column; exact definitions, commutative diagrams, executable Python checks, and Lean theorem pointers on the right column).
3. **Refutability:** Every lower bound, descent condition, or closure obligation states its comparison class and carries a concrete finite countermodel showing what fails when a term is dropped.
