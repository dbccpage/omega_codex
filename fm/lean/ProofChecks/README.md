# ProofChecks

Standalone negative controls for the Aleph research modules. One file:
[`Mutants.lean`](Mutants.lean) — false "mutant" statements, one group per
source module, each refuted in Lean. The file's header explains what a
mutant is, why refuting it matters, and how the groups map to the modules
they guard. Nothing imports it and no lake target builds it; compile it
with the Aleph library on `LEAN_PATH` (Lean 4.35.0, core only):

```sh
cd fm/lean && lake env lean ProofChecks/Mutants.lean
```
