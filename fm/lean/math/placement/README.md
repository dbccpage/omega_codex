# Math source placement

Each imported statement or implementation has one physical home. A subject describes what the mathematics concerns and can be shared by many files. A comparator configuration, an owning Lake library, or an upstream package path provides evidence for a particular file's home. Cross-disciplinary uses go in the topic index and can point to the same source.

## Finding a home

Run these commands from the repository root. The first checks the working tree, including unstaged edits and new Lean files. The second shows current paths, required paths, subject directories and supporting evidence. The third prints the full index as TSV.

```sh
python fm/audit_math_placements.py
python fm/audit_math_placements.py --find mub
python fm/audit_math_placements.py --list
```

| Source role | What determines its placement | What to check |
| --- | --- | --- |
| Imported comparator challenge | The published `challenge_module` determines the physical path. The paired `solution_module` determines the subject home through the existing directory map. | Check the pinned configuration, the challenge content, and the local solution path. Keep the challenge out of the default proof aggregate. |
| Existing library entry point | The public module or default Lake target determines the root filename. | Inspect the library declaration and the imports or declarations that the entry point supplies. |
| Source of uncertain provenance | Imports, namespaces and statements can suggest a discipline. The review row records a candidate and a source anchor. Its required path stays empty until the owning project and callers are identified. | Locate an upstream module, build registration or source-bound receipt. Record the evidence, examine importers and run the owning package's relevant checks before moving it. |

The first pass covers the 453 Lean sources originally at the math root, excluding `lakefile.lean`. Five comparator inputs now occupy their required paths. The other 420 comparator inputs have known destinations and remain queued. Six files are library entry points. The remaining 22 have candidate disciplines and source evidence. The nested implementation trees retain their existing module ownership. This index does not assign a mathematical classification to every nested file.

The ownership audit for the original `lean4` tree binds its decisions to the reviewed source digests. Its move comparison verifies the 103 relocated blobs and records which subject reviews are still open. The MUB consolidation plan proposes `fm/lean/math/mub` for native MUB work. That physical move requires a checked Lake route for `DitaTorus` and the six active `MUB.*` modules. The `mub` search topic already reaches the relevant challenge and native entry point. [Native ownership checkpoint and MUB plan](../../../../governance/lean/math_ownership/README.md#compare-the-checkpoint-with-file-moves)

## Worked examples

| Source | Physical home | Owning implementation or reason |
| --- | --- | --- |
| `MUBSix.lean` | `ComparatorChallenges/` | The comparator asks for `OAI.MUB6.fourier_and_family_bound`. Its solution module is [analysis/mutually_unbiased/Main.lean](../analysis/mutually_unbiased/Main.lean). Search topic `mub`. |
| `HadamardCubeFiber.lean` | `ComparatorChallenges/` | Its solution module is [linear_algebra/hadamard/Main.lean](../linear_algebra/hadamard/Main.lean), which imports the cube-fiber result. The MUB source guide records the connection to the dimension-six work. [Source guide](../../../../lean4/MUB/source_guide.md) |
| `CirculantHadamard.lean` | `ComparatorChallenges/` | The statement concerns real circulant sign matrices. The configured proof lives in [linear_algebra/circulant_hadamard/Main.lean](../linear_algebra/circulant_hadamard/Main.lean). |
| `AmplitudeDamping.lean` | `ComparatorChallenges/` | The channel is also of interest in quantum information. Its configured proof lives in [information_theory/amplitude_damping/Main.lean](../information_theory/amplitude_damping/Main.lean). |
| `AbhyankarSathaye.lean` | `ComparatorChallenges/` | The counterexample lives in [algebraic_geometry/abhyankar_sathaye/Counterexample.lean](../algebraic_geometry/abhyankar_sathaye/Counterexample.lean). |
| `DitaTorus.lean` | Math root | This published Omega module imports the [Diţă library](../DitaTorus) and declares the six-seed result. The `mub` topic also finds it. |
| `Computation.lean` | Pending review at math root | The source imports `Quantumlib.Basic` and proves Pauli matrix identities. The candidate subject is `quantum_info`. The native `Computation/` library has a different module contract. |

## Evidence and verification

The catalog snapshot contains the exact comparator JSON text and the Git tree entries needed to check it offline. The checker reconstructs the published tree object `8e9a9d7f21bd11f470f7f97f9cc5ba04330db163`. Each of the 425 root challenges matches its upstream Git blob after line-ending normalization. For the two inputs with translated imports, the checker reverses the documented directory mapping before comparing the blob. The snapshot stores configuration and object IDs only. [Upstream directory at the pinned revision](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges) · [Local directory map](../directory_moves.tsv)

The 425 configurations assign 561 distinct named theorems to solution modules. Looking up a theorem shows its challenge and solution together. Conflicting solution assignments fail the check.

The checker rejects a missing or misplaced catalogued source, an unexpected root or comparator file, a missing solution module, changed challenge content, or a second copy of a catalogued source. It checks root and challenge copies across LF and CRLF line endings, and checks duplicate solution files by Git content ID. The subject suggestions for unplaced sources remain review judgments. A placement check verifies source custody and module ownership. Verification of a theorem uses its owning Lean build and proof receipt.

To move another queued challenge, inspect its index row and its local callers, move the file to the required path, and add a `place` decision. Then rerun the audit and query Lake for the moved module. A new topic can point to a reviewed file without creating another source or forwarding import. [Placement decisions](decisions.tsv)
